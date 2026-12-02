import Packing.Density

namespace Packing

/-- A phase block consists of its short run. A long gap joins adjacent blocks. -/
inductive Phase where
  | A
  | C
  deriving DecidableEq, Repr

namespace Phase

def span (h : Nat) : Phase → Nat
  | A => h
  | C => 2*h+2

def shortGap (h : Nat) : Phase → Nat
  | A => h
  | C => h+1

def inside (h : Nat) : Phase → Nat → Prop
  | A, u => u = 0 ∨ u = h
  | C, u => u = 0 ∨ u = h+1 ∨ u = 2*h+2

def seam (h : Nat) : Phase → Phase → Nat
  | A, A => 2*h+2
  | C, C => 2*h+3
  | _, _ => 2*h+4

theorem inside_zero (h : Nat) (a : Phase) : inside h a 0 := by
  cases a <;> exact Or.inl rfl

theorem inside_short (h : Nat) (a : Phase) : inside h a (shortGap h a) := by
  cases a <;> simp [inside, shortGap]

theorem inside_bound {h u : Nat} {a : Phase} (hu : inside h a u) : u ≤ span h a := by
  cases a <;> simp only [inside,span] at * <;> omega

theorem inside_reflect {h u : Nat} {a : Phase} (hu : inside h a u) :
    inside h a (span h a - u) := by
  cases a <;> simp only [inside,span] at * <;> omega

theorem internal_step {h u v : Nat} {a : Phase} (hh : 2 ≤ h)
    (hu : inside h a u) (hv : inside h a v) (huv : u < v) : Step h u v := by
  cases a <;> simp only [inside,Step] at * <;> omega

/-- Here u measures backwards from the last center of the left block, while v
measures forwards from the first center of the right block. -/
def Compatible (h : Nat) (a b : Phase) (d : Nat) : Prop :=
  ∀ u v, inside h a u → inside h b v → Allowed h (u+d+v)

theorem seam_fits {h : Nat} (hh : 2 ≤ h) (a b : Phase) :
    Compatible h a b (seam h a b) := by
  intro u v hu hv
  cases a <;> cases b <;> simp only [seam,inside,Allowed] at * <;> omega

theorem seam_lower {h d : Nat} {a b : Phase} (hl : 2*h+2 ≤ d)
    (hc : Compatible h a b d) : seam h a b ≤ d := by
  have hleft := hc _ _ (inside_short h a) (inside_zero h b)
  have hright := hc _ _ (inside_zero h a) (inside_short h b)
  cases a <;> cases b <;> simp only [shortGap,seam,Allowed] at * <;> omega

end Phase
open Phase

/-- Start of the i-th block of a prescribed semi-infinite word. -/
def origin (h : Nat) (s : Nat → Phase) (d : Nat → Nat) : Nat → Nat :=
  centers (fun i => span h (s i) + d i)

theorem origin_succ (h : Nat) (s : Nat → Phase) (d : Nat → Nat) (i : Nat) :
    origin h s d (i+1) = origin h s d i + (span h (s i) + d i) := rfl

def BlockLegal (h : Nat) (s : Nat → Phase) (d : Nat → Nat) : Prop :=
  ∀ i j u v, inside h (s i) u → inside h (s j) v → (i<j ∨ (i=j ∧ u<v)) →
    Step h (origin h s d i + u) (origin h s d j + v)

theorem block_iff {h : Nat} (hh : 2 ≤ h) {s : Nat → Phase} {d : Nat → Nat}
    (hl : ∀ i, 2*h+2 ≤ d i) :
    BlockLegal h s d ↔ ∀ i, Compatible h (s i) (s (i+1)) (d i) := by
  constructor
  · intro hc i u v hu hv
    have hbound := inside_bound hu
    have ht := hc i (i+1) _ v (inside_reflect hu) hv (Or.inl (by omega))
    rw [origin_succ] at ht
    unfold Step at ht
    unfold Allowed
    omega
  · intro hc i j u v hu hv hij
    obtain hij | ⟨he,huv⟩ := hij
    · by_cases he : j = i+1
      · subst j
        have ht := hc i _ v (inside_reflect hu) hv
        have hbound := inside_bound hu
        rw [origin_succ]
        unfold Step
        unfold Allowed at ht
        omega
      · have hbound := inside_bound hu
        have hb : origin h s d (i+2) ≤ origin h s d j :=
          centers_mono _ (by omega)
        rw [show i+2=i+1+1 by omega, origin_succ, origin_succ] at hb
        have hd1 := hl i
        have hd2 := hl (i+1)
        unfold Step
        omega
    · subst j
      have ht := internal_step hh hu hv huv
      unfold Step at *
      omega

def optimalSeams (h : Nat) (s : Nat → Phase) (i : Nat) : Nat :=
  seam h (s i) (s (i+1))

theorem seams_long (h : Nat) (s : Nat → Phase) (i : Nat) :
    2*h+2 ≤ optimalSeams h s i := by
  unfold optimalSeams
  cases s i <;> cases s (i+1) <;> simp [seam]

theorem optimal_blocks_legal {h : Nat} (hh : 2 ≤ h) (s : Nat → Phase) :
    BlockLegal h s (optimalSeams h s) :=
  (block_iff hh (seams_long h s)).mpr (fun i => seam_fits hh (s i) (s (i+1)))

theorem origin_minimal {h : Nat} (hh : 2 ≤ h) {s : Nat → Phase} {d : Nat → Nat}
    (hl : ∀ i, 2*h+2 ≤ d i) (hc : BlockLegal h s d) (n : Nat) :
    origin h s (optimalSeams h s) n ≤ origin h s d n := by
  have hlocal := (block_iff hh hl).mp hc
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have hs : optimalSeams h s n ≤ d n := seam_lower (hl n) (hlocal n)
    simp only [origin_succ]
    omega

/-- Counts over the first n blocks and over their n outgoing junctions. -/
def tally (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + (if f n then 1 else 0)

def nA (s : Nat → Phase) : Nat → Nat := tally (fun i => s i == A)
def nC (s : Nat → Phase) : Nat → Nat := tally (fun i => s i == C)
def nAC (s : Nat → Phase) : Nat → Nat := tally (fun i => s i == A && s (i+1) == C)
def nCA (s : Nat → Phase) : Nat → Nat := tally (fun i => s i == C && s (i+1) == A)

theorem origin_formula (h : Nat) (s : Nat → Phase) (n : Nat) :
    origin h s (optimalSeams h s) n =
      (3*h+2)*nA s n + (4*h+5)*nC s n + 2*nAC s n + nCA s n := by
  induction n with
  | zero => simp [origin,centers,nA,nC,nAC,nCA,tally]
  | succ n ih =>
    rw [origin_succ,ih]
    cases e : s n <;> cases e' : s (n+1) <;>
      simp [optimalSeams, e, e', seam, span, nA,nC,nAC,nCA,tally,Nat.mul_add] <;> omega

theorem transition_balance (s : Nat → Phase) (n : Nat) :
    nAC s n + (if s 0 = C then 1 else 0) =
      nCA s n + (if s n = C then 1 else 0) := by
  induction n with
  | zero => simp [nAC,nCA,tally]
  | succ n ih =>
    cases e : s n <;> cases e' : s (n+1) <;>
      simp [e,e',nAC,nCA,tally] at ih ⊢ <;> omega

/-- In a cyclic word each pair of opposite phase changes costs three lattice sites.
All the shortest separators work simultaneously, including the closing one. -/
theorem cyclic_interface {h n : Nat} (hh : 2 ≤ h) (s : Nat → Phase)
    (close : s n = s 0) :
    let L := (3*h+2)*nA s n + (4*h+5)*nC s n + 3*nAC s n
    BlockLegal h s (optimalSeams h s) ∧ origin h s (optimalSeams h s) n = L ∧
      ∀ d, (∀ i, 2*h+2 ≤ d i) → BlockLegal h s d → L ≤ origin h s d n := by
  dsimp only
  have hb := transition_balance s n
  rw [close] at hb
  have he := origin_formula h s n
  have he' : origin h s (optimalSeams h s) n =
      (3*h+2)*nA s n + (4*h+5)*nC s n + 3*nAC s n := by omega
  refine ⟨optimal_blocks_legal hh s, he', ?_⟩
  intro d hl hc
  rw [← he']
  exact origin_minimal hh hl hc n

theorem periodic_interface {h n : Nat} (hh : 2 ≤ h) (s : Nat → Phase)
    (hp : ∀ i, s (i+n) = s i) :
    let L := (3*h+2)*nA s n + (4*h+5)*nC s n + 3*nAC s n
    BlockLegal h s (optimalSeams h s) ∧
      (∀ i, origin h s (optimalSeams h s) (i+n) = origin h s (optimalSeams h s) i + L) ∧
      ∀ d, (∀ i, 2*h+2 ≤ d i) → BlockLegal h s d → L ≤ origin h s d n := by
  obtain ⟨hlegal,hlen,hmin⟩ := cyclic_interface hh s (by simpa using hp 0)
  refine ⟨hlegal,?_,hmin⟩
  intro i
  induction i with
  | zero => simpa [origin,centers] using hlen
  | succ i ih =>
    rw [show i+1+n=(i+n)+1 by omega, origin_succ, origin_succ, ih]
    simp only [optimalSeams, show i+n+1=(i+1)+n by omega, hp]
    omega

end Packing

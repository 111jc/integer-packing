import Packing.Geometry

namespace Packing

def centers (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => centers g n + g n

theorem centers_mono (g : Nat → Nat) {i j : Nat} (hij : i ≤ j) :
    centers g i ≤ centers g j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    simp [he]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    · have ht := ih (show i ≤ j by omega)
      simp only [centers]
      omega

def Allowed (h d : Nat) : Prop :=
  d = h ∨ d = h+1 ∨ (2*h+2 ≤ d ∧ d ≠ 3*h+3)

/-- Checking one, two, and three consecutive gaps suffices for an infinite word. -/
theorem gap_test {h : Nat} {g : Nat → Nat} (hh : 2 ≤ h) :
    (∀ n, Legal h (centers g) n) ↔
    ∀ i, Allowed h (g i) ∧ Allowed h (g i + g (i+1)) ∧
      3*h+3 < g i + g (i+1) + g (i+2) := by
  constructor
  · intro hx i
    have h01 := hx (i+3) i (i+1) (by omega) (by omega)
    have h12 := hx (i+3) (i+1) (i+2) (by omega) (by omega)
    have h23 := hx (i+3) (i+2) (i+3) (by omega) (by omega)
    have h02 := hx (i+3) i (i+2) (by omega) (by omega)
    have h13 := hx (i+3) (i+1) (i+3) (by omega) (by omega)
    have h03 := hx (i+3) i (i+3) (by omega) (by omega)
    simp only [Step, centers] at h01 h12 h23 h02 h13 h03
    unfold Allowed
    omega
  · intro hg n i j hij _
    obtain ⟨h1,h2,h3⟩ := hg i
    unfold Allowed at h1 h2
    unfold Step
    by_cases he : j = i+1
    · subst j
      simp only [centers]
      omega
    by_cases he : j = i+2
    · subst j
      simp only [centers]
      omega
    have hmon := centers_mono g (show i+3 ≤ j by omega)
    simp only [centers] at hmon
    omega

def gapA (h i : Nat) : Nat := if i % 2 = 0 then h else 2*h+2
def gapC (h i : Nat) : Nat := if i % 3 = 2 then 2*h+3 else h+1

theorem phaseA_legal {h : Nat} (hh : 2 ≤ h) : ∀ n, Legal h (centers (gapA h)) n := by
  apply (gap_test hh).mpr
  intro i
  unfold gapA Allowed
  split <;> split <;> split <;> omega

theorem phaseC_legal {h : Nat} (hh : 2 ≤ h) : ∀ n, Legal h (centers (gapC h)) n := by
  apply (gap_test hh).mpr
  intro i
  unfold gapC Allowed
  split <;> split <;> split <;> omega

theorem phaseA_period (h i : Nat) :
    centers (gapA h) (i+2) = centers (gapA h) i + (3*h+2) := by
  simp only [centers, gapA]
  split <;> split <;> omega

theorem phaseC_period (h i : Nat) :
    centers (gapC h) (i+3) = centers (gapC h) i + (4*h+5) := by
  simp only [centers, gapC]
  split <;> split <;> split <;> omega

/-- A periodic witness has u new centers per v lattice sites. -/
def Witness (h u v : Nat) : Prop :=
  ∃ x : Nat → Nat, x 0 = 0 ∧ (∀ n, Legal h x n) ∧ ∀ i, x (i+u) = x i + v

theorem optimal_witness {h : Nat} (hh : 2 ≤ h) :
    Witness h (numerator h) (denominator h) := by
  by_cases h4 : h ≤ 4
  · simpa [numerator, denominator, h4] using
      (show Witness h 2 (3*h+2) from ⟨centers (gapA h), rfl, phaseA_legal hh, phaseA_period h⟩)
  · simpa [numerator, denominator, h4] using
      (show Witness h 3 (4*h+5) from ⟨centers (gapC h), rfl, phaseC_legal hh, phaseC_period h⟩)

theorem witness_lower {h u v : Nat} (hh : 2 ≤ h) (hv : 0 < v)
    (hw : Witness h u v) (w : Nat) :
    ∃ k, Fits h w k ∧ u*w ≤ v*k + u*v := by
  obtain ⟨x,h0,hlegal,hper⟩ := hw
  have hrep (n : Nat) : x (n*u) = n*v := by
    induction n with
    | zero => simpa using h0
    | succ n ih => simp only [Nat.succ_mul, hper, ih]
  let n := w / v
  have hd : v*n + w%v = w := Nat.div_add_mod w v
  have hr := Nat.mod_lt w hv
  refine ⟨n*u, ?_, ?_⟩
  · cases he : n*u with
    | zero => exact Or.inl rfl
    | succ j =>
      refine Or.inr ⟨j,x,rfl,(legal_iff_disjoint hh).mp (hlegal j),?_⟩
      have hnext := ((step_iff hh).mp (hlegal (j+1) j (j+1) (by omega) (by omega))).1
      have hbound := hrep n
      rw [he] at hbound
      rw [Nat.mul_comm n v] at hbound
      omega
  · have hmult := Nat.mul_le_mul_left u (show w ≤ v*n+v by omega)
    rw [Nat.mul_add] at hmult
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmult

/-- The finite extremal count differs from u*w/v by a uniform additive error
on both sides. Fits is stated using the original disjoint translates. -/
theorem bounded_error {h : Nat} (hh : 2 ≤ h) :
    ∃ K : Nat, ∀ w : Nat,
      (∀ k, Fits h w k → denominator h*k ≤ numerator h*w + K) ∧
      (∃ k, Fits h w k ∧ numerator h*w ≤ denominator h*k + K) := by
  let u := numerator h
  let v := denominator h
  have hv : 0 < v := by dsimp [v, denominator]; split <;> omega
  refine ⟨3*v + u*v, ?_⟩
  intro w
  constructor
  · intro k hfits
    change v*k ≤ u*w + (3*v + u*v)
    rcases hfits with hk | ⟨n,x,hk,hphysical,hw⟩
    · simp [hk]
    · have hlegal := (legal_iff_disjoint hh).mpr hphysical
      have hs := finite_span hh (optimal_support hh) 0 n (by simpa using hlegal)
      change n*v + u*x 0 ≤ u*x (0+n) + 2*v at hs
      simp only [Nat.zero_add] at hs
      have hbound := Nat.mul_le_mul_left u (show x n ≤ w by omega)
      subst k
      rw [Nat.mul_succ, Nat.mul_comm v n]
      omega
  · obtain ⟨k,hf,hb⟩ := witness_lower hh hv (optimal_witness hh) w
    exact ⟨k,hf,by change u*w ≤ v*k+(3*v+u*v); change u*w ≤ v*k+u*v at hb; omega⟩

/-- An epsilon definition of lim M_h(w)/w = u/v, using integer arithmetic.
The first conjunct bounds every family and the second supplies a family. -/
def DensityLimit (h u v : Nat) : Prop :=
  ∀ e : Nat, 0 < e → ∃ N : Nat, ∀ w, N ≤ w →
    (∀ k, Fits h w k → e*(v*k) ≤ (e*u+1)*w) ∧
    (∃ k, Fits h w k ∧ e*(u*w) ≤ e*(v*k)+w)

theorem density_limit {h : Nat} (hh : 2 ≤ h) :
    DensityLimit h (numerator h) (denominator h) := by
  obtain ⟨K,hK⟩ := bounded_error hh
  intro e _he
  refine ⟨e*K+1, ?_⟩
  intro w hw
  obtain ⟨hupper,hlower⟩ := hK w
  constructor
  · intro k hk
    have hb := Nat.mul_le_mul_left e (hupper k hk)
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hb ⊢
    omega
  · obtain ⟨k,hf,hb⟩ := hlower
    have hm := Nat.mul_le_mul_left e hb
    rw [Nat.mul_add] at hm
    exact ⟨k,hf,by omega⟩

end Packing

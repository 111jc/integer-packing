import Std

/-! Translation packings, expressed in coordinates relative to the left endpoint
of an integer interval. An interval of width w has coordinates 0, ..., w-1. -/
namespace Packing

def Tile (h u : Nat) : Prop :=
  u = 0 ∨ (h + 2 ≤ u ∧ u ≤ 2*h + 1) ∨ u = 3*h + 3

def Forbidden (h d : Nat) : Prop :=
  (1 ≤ d ∧ d < h) ∨ (h + 2 ≤ d ∧ d ≤ 2*h + 1) ∨ d = 3*h + 3

theorem difference_iff {h d : Nat} (hh : 2 ≤ h) (hd : 0 < d) :
    (∃ a b, Tile h a ∧ Tile h b ∧ a = b + d) ↔ Forbidden h d := by
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    unfold Tile at ha hb
    unfold Forbidden
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> omega
  · intro hd'
    rcases hd' with hsmall | hmid | hlast
    · exact ⟨h + 2 + d, h + 2, Or.inr (Or.inl (by omega)),
        Or.inr (Or.inl (by omega)), rfl⟩
    · exact ⟨d, 0, Or.inr (Or.inl hmid), Or.inl rfl, by omega⟩
    · exact ⟨d, 0, Or.inr (Or.inr hlast), Or.inl rfl, by omega⟩

/-- An increasing pair of centers with an admissible distance. -/
def Step (h a b : Nat) : Prop :=
  b = a + h ∨ b = a + h + 1 ∨ (a + 2*h + 2 ≤ b ∧ b ≠ a + 3*h + 3)

theorem step_iff {h a b : Nat} (hh : 2 ≤ h) :
    Step h a b ↔ a < b ∧ ∀ u v, Tile h u → Tile h v → a + u ≠ b + v := by
  constructor
  · intro hs
    have hab : a < b := by unfold Step at hs; omega
    refine ⟨hab, ?_⟩
    intro u v hu hv he
    have hd := (difference_iff hh (d := b-a) (by omega)).mp
      ⟨u,v,hu,hv,by omega⟩
    unfold Step at hs
    unfold Forbidden at hd
    omega
  · rintro ⟨hab, hdis⟩
    by_cases hf : Forbidden h (b-a)
    · obtain ⟨u,v,hu,hv,he⟩ := (difference_iff hh (by omega)).mpr hf
      exact False.elim (hdis u v hu hv (by omega))
    · unfold Step
      unfold Forbidden at hf
      omega

/-- The n+1 centers x(0), ..., x(n) are legal. -/
def Legal (h : Nat) (x : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j, i < j → j ≤ n → Step h (x i) (x j)

def DisjointFamily (h : Nat) (x : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j, i < j → j ≤ n →
    x i < x j ∧ ∀ u v, Tile h u → Tile h v → x i + u ≠ x j + v

theorem legal_iff_disjoint {h n : Nat} {x : Nat → Nat} (hh : 2 ≤ h) :
    Legal h x n ↔ DisjointFamily h x n := by
  constructor
  · intro hx i j hij hj
    exact (step_iff hh).mp (hx i j hij hj)
  · intro hx i j hij hj
    exact (step_iff hh).mpr (hx i j hij hj)

/-- k centers in a width-w window. The translates themselves may cross its ends. -/
def Fits (h w k : Nat) : Prop :=
  k = 0 ∨ ∃ (n : Nat) (x : Nat → Nat), k = n+1 ∧ DisjointFamily h x n ∧ x n < w

/-- A short run followed by its first long gap contains one, two, or three gaps. -/
theorem first_block {h n i : Nat} {x : Nat → Nat}
    (hh : 2 ≤ h) (hx : Legal h x n) (hi : i+3 ≤ n) :
    x i + (2*h+2) ≤ x (i+1) ∨
    x i + (3*h+2) ≤ x (i+2) ∨
    x i + (4*h+5) ≤ x (i+3) := by
  have h01 := hx i (i+1) (by omega) (by omega)
  have h12 := hx (i+1) (i+2) (by omega) (by omega)
  have h23 := hx (i+2) (i+3) (by omega) (by omega)
  have h02 := hx i (i+2) (by omega) (by omega)
  have h13 := hx (i+1) (i+3) (by omega) (by omega)
  have h03 := hx i (i+3) (by omega) (by omega)
  unfold Step at *
  omega

def Supports (h u v : Nat) : Prop :=
  v ≤ u*(2*h+2) ∧ 2*v ≤ u*(3*h+2) ∧ 3*v ≤ u*(4*h+5)

/-- A uniform finite inequality with a two-gap boundary allowance. -/
theorem finite_span {h u v : Nat} {x : Nat → Nat} (hh : 2 ≤ h)
    (hs : Supports h u v) (i n : Nat) (hx : Legal h x (i+n)) :
    n*v + u*x i ≤ u*x (i+n) + 2*v := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases hn : n < 3
    · have hmon : x i ≤ x (i+n) := by
        by_cases hz : n = 0
        · simp [hz]
        · have ht := (step_iff hh).mp (hx i (i+n) (by omega) (by omega))
          omega
      have h1 := Nat.mul_le_mul_left u hmon
      have h2 := Nat.mul_le_mul_right v (show n ≤ 2 by omega)
      omega
    · have advance (d t : Nat) (hd : 0 < d) (hdn : d ≤ n)
          (hprice : d*v ≤ u*t) (hgap : x i+t ≤ x (i+d)) :
          n*v + u*x i ≤ u*x (i+n) + 2*v := by
        have he : i+d+(n-d) = i+n := by omega
        have htail := ih (n-d) (by omega) (i+d) (by simpa only [he] using hx)
        rw [he] at htail
        have hmul := Nat.mul_le_mul_left u hgap
        rw [Nat.mul_add] at hmul
        have hadd : d*v + (n-d)*v = n*v := by
          rw [← Nat.add_mul]
          congr 1
          omega
        omega
      obtain h1 | h2 | h3 := first_block hh hx (show i+3 ≤ i+n by omega)
      · exact advance 1 _ (by decide) (by omega) (by simpa using hs.1) h1
      · exact advance 2 _ (by decide) (by omega) hs.2.1 h2
      · exact advance 3 _ (by decide) (by omega) hs.2.2 h3

def numerator (h : Nat) : Nat := if h ≤ 4 then 2 else 3
def denominator (h : Nat) : Nat := if h ≤ 4 then 3*h+2 else 4*h+5

theorem optimal_support {h : Nat} (hh : 2 ≤ h) :
    Supports h (numerator h) (denominator h) := by
  unfold Supports numerator denominator
  split <;> omega

/-- The comparison problem obtained by deleting only the isolated forbidden
distance. Every two successive gaps span 2(h+1) or more, and the lattice
with spacing h+1 attains this bound. -/
def TwoIntervalStep (h a b : Nat) : Prop :=
  a+h ≤ b ∧ (b < a+h+2 ∨ a+2*h+2 ≤ b)

theorem two_interval_comparison {h : Nat} (hh : 2 ≤ h) :
    (∀ a b c, TwoIntervalStep h a b → TwoIntervalStep h b c →
      TwoIntervalStep h a c → a+2*(h+1) ≤ c) ∧
    (∀ i j : Nat, i<j → TwoIntervalStep h (i*(h+1)) (j*(h+1))) ∧
    Forbidden h (3*(h+1)) := by
  refine ⟨?_,?_,by unfold Forbidden; omega⟩
  · intro a b c hab hbc hac
    unfold TwoIntervalStep at *
    omega
  · intro i j hij
    by_cases he : j=i+1
    · subst j; simp only [Nat.succ_mul,TwoIntervalStep]; omega
    · have hm := Nat.mul_le_mul_right (h+1) (show i+2≤j by omega)
      rw [Nat.add_mul] at hm
      unfold TwoIntervalStep
      omega

end Packing

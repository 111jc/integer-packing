import Packing.Critical

namespace Packing

/-- Literal disjointness of two ordered translates on the integer line. -/
def IntPair (h : Nat) (a b : Int) : Prop :=
  a < b ∧ ∀ u v : Nat, Tile h u → Tile h v → a + (u : Int) ≠ b + (v : Int)

def IntegerFits (h : Nat) (z : Int) (w k : Nat) : Prop :=
  k = 0 ∨ ∃ (n : Nat) (y : Nat → Int), k = n+1 ∧ z ≤ y 0 ∧ y n < z + (w : Int) ∧
    ∀ i j, i<j → j≤n → IntPair h (y i) (y j)

theorem integer_fits_iff {h w k : Nat} (z : Int) :
    IntegerFits h z w k ↔ Fits h w k := by
  constructor
  · rintro (hk | ⟨n,y,hk,h0,hw,hpair⟩)
    · exact Or.inl hk
    · let x (i : Nat) := (y i-z).toNat
      have lifted (i : Nat) (hi : i≤n) : (x i : Int) = y i-z := by
        by_cases he : i=0
        · subst i; dsimp [x]; omega
        · have hy := (hpair 0 i (by omega) hi).1
          dsimp [x]; omega
      refine Or.inr ⟨n,x,hk,?_,?_⟩
      · intro i j hij hj
        have hxi := lifted i (by omega)
        have hxj := lifted j hj
        obtain ⟨hy,hd⟩ := hpair i j hij hj
        exact ⟨by omega, fun u v hu hv he => hd u v hu hv (by omega)⟩
      · have hx := lifted n (Nat.le_refl _); omega
  · rintro (hk | ⟨n,x,hk,hd,hw⟩)
    · exact Or.inl hk
    · refine Or.inr ⟨n,fun i => z+(x i : Int),hk,by dsimp; omega,by dsimp; omega,?_⟩
      intro i j hij hj
      obtain ⟨hxy,hdis⟩ := hd i j hij hj
      change IntPair h (z+(x i : Int)) (z+(x j : Int))
      exact ⟨by omega, fun u v hu hv he => hdis u v hu hv (by omega)⟩

/-- The extremal limit holds uniformly for all integer window origins. -/
theorem integer_density {h : Nat} (hh : 2 ≤ h) : ∀ e : Nat, 0<e →
    ∃ N : Nat, ∀ (w : Nat) (z : Int), N≤w →
      (∀ k, IntegerFits h z w k → e*(denominator h*k) ≤ (e*numerator h+1)*w) ∧
      (∃ k, IntegerFits h z w k ∧ e*(numerator h*w) ≤ e*(denominator h*k)+w) := by
  intro e he
  obtain ⟨N,hN⟩ := density_limit hh e he
  refine ⟨N,fun w z hw => ?_⟩
  simpa only [integer_fits_iff] using hN w hw

/-- The centers are indexed by all integers, increase strictly, and shifting
their index by n shifts their position by L. -/
def SpatialPeriod (h n L : Nat) : Prop :=
  0<n ∧ ∃ X : Int → Int, (∀ i j, i<j → IntPair h (X i) (X j)) ∧
    ∀ i, X (i+(n : Int)) = X i+(L : Int)

private theorem repeat_centers {g : Nat → Nat} {n L : Nat}
    (hp : ∀ i, g (i+n) = g i) (hL : centers g n = L) (i k : Nat) :
    centers g (i+k*n) = centers g i+k*L := by
  have one (a : Nat) : centers g (a+n)=centers g a+L := by
    induction a with
    | zero => simpa [centers] using hL
    | succ a ih =>
      rw [show a+1+n=(a+n)+1 by omega]
      simp only [centers,ih,hp]
      omega
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.succ_mul, ← Nat.add_assoc,one,ih]

private def Rep (n L : Nat) (x : Nat → Nat) (i y : Int) : Prop :=
  ∃ a k : Nat, i = (a : Int) - ((k*n : Nat) : Int) ∧
    y = (x a : Int) - ((k*L : Nat) : Int)

/-- The gap-word definition and a genuine two-sided spatial packing are equivalent. -/
theorem spatial_iff {h n L : Nat} (hh : 2 ≤ h) :
    HasPeriod h n L ↔ SpatialPeriod h n L := by
  constructor
  · rintro ⟨hn,g,hper,hleg,hL⟩
    let x := centers g
    have rep_shift (a k : Nat) : x (a+k*n)=x a+k*L := repeat_centers hper hL a k
    have exists_rep (i : Int) : ∃ y : Int, Rep n L x i y := by
      let k := (-i).toNat
      have hkn := Nat.mul_le_mul_left k (show 1 ≤ n by omega)
      simp only [Nat.mul_one] at hkn
      let a := (i+((k*n : Nat) : Int)).toNat
      refine ⟨(x a : Int)-((k*L : Nat) : Int),a,k,?_,rfl⟩
      dsimp [a,k] at *; omega
    have unique {i y z : Int} (hy : Rep n L x i y) (hz : Rep n L x i z) : y=z := by
      obtain ⟨a,k,ha,hy⟩ := hy
      obtain ⟨b,l,hb,hz⟩ := hz
      have he : a+l*n=b+k*n := by omega
      have hr := congrArg x he
      rw [rep_shift,rep_shift] at hr
      omega
    let X (i : Int) := (exists_rep i).choose
    have hX (i : Int) : Rep n L x i (X i) := (exists_rep i).choose_spec
    refine ⟨hn,X,?_,?_⟩
    · intro i j hij
      obtain ⟨a,k,ha,hy⟩ := hX i
      obtain ⟨b,l,hb,hz⟩ := hX j
      have he : a+l*n < b+k*n := by omega
      obtain ⟨hm,hd⟩ := ((legal_iff_disjoint hh).mp (hleg (b+k*n)))
        (a+l*n) (b+k*n) he (Nat.le_refl _)
      change x (a+l*n) < x (b+k*n) at hm
      change ∀ u v, Tile h u → Tile h v → x (a+l*n)+u ≠ x (b+k*n)+v at hd
      rw [rep_shift,rep_shift] at hm hd
      exact ⟨by omega,fun u v hu hv heq => hd u v hu hv (by omega)⟩
    · intro i
      obtain ⟨a,k,ha,hy⟩ := hX i
      apply unique (hX (i+(n : Int)))
      have hx := rep_shift a 1
      simp only [Nat.one_mul] at hx
      exact ⟨a+n,k,by omega,by omega⟩
  · rintro ⟨hn,X,hpair,hp⟩
    let x (i : Nat) := (X (i : Int)-X 0).toNat
    have castx (i : Nat) : (x i : Int)=X (i : Int)-X 0 := by
      by_cases he : i=0
      · simp [he,x]
      · have hm := (hpair 0 (i : Int) (by omega)).1
        dsimp [x]; omega
    have legal (m : Nat) : Legal h x m := by
      apply (legal_iff_disjoint hh).mpr
      intro i j hij _
      obtain ⟨hm,hd⟩ := hpair (i : Int) (j : Int) (by omega)
      have hi := castx i
      have hj := castx j
      exact ⟨by omega,fun u v hu hv he => hd u v hu hv (by omega)⟩
    have per (i : Nat) : x (i+n) = x i+L := by
      have h1 := castx (i+n)
      have h2 := castx i
      simp only [Int.natCast_add] at h1
      rw [hp] at h1
      omega
    let g (i : Nat) := x (i+1)-x i
    have he (i : Nat) : centers g i=x i := by
      induction i with
      | zero => simp [centers,x]
      | succ i ih =>
        have hm := ((step_iff hh).mp (legal (i+1) i (i+1) (by omega) (by omega))).1
        simp only [centers,ih,g]
        omega
    refine ⟨hn,g,?_,?_,?_⟩
    · intro i
      dsimp [g]
      rw [show i+n+1=(i+1)+n by omega,per,per]
      omega
    · intro m i j hij hj
      simpa only [he] using legal m i j hij hj
    · have hz := per 0
      have hx0 : x 0=0 := by simp [x]
      rw [Nat.zero_add,hx0,Nat.zero_add] at hz
      rw [he,hz]

theorem integer_critical {n : Nat} (hn : 0<n) :
    SpatialPeriod 4 n (7*n + Critical.extra n) ∧
      ∀ L, SpatialPeriod 4 n L → 7*n + Critical.extra n ≤ L := by
  simpa only [← spatial_iff (h := 4) (by decide)] using critical_circumference hn

theorem integer_attainment {h : Nat} (hh : 2 ≤ h) :
    SpatialPeriod h (numerator h) (denominator h) := by
  apply (spatial_iff hh).mp
  by_cases he : h ≤ 4
  · simp only [numerator, denominator, if_pos he]
    exact ⟨by decide, gapA h, fun i => by simp [gapA],
      phaseA_legal hh, by simpa only [Nat.zero_add,centers] using phaseA_period h 0⟩
  · simp only [numerator, denominator, if_neg he]
    exact ⟨by decide, gapC h, fun i => by simp [gapC],
      phaseC_legal hh, by simpa only [Nat.zero_add,centers] using phaseC_period h 0⟩

end Packing

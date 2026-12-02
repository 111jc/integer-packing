import Packing

/-! Audit statements written from the printed formulas. Run from the unpacked
project with lake env lean -t 0 path/to/PaperClaims.lean. -/
namespace PaperAudit

theorem printed_maximum (h : Nat) (hh : 2 ≤ h) :
    let u := Packing.numerator h
    let v := Packing.denominator h
    0 < v ∧ 2*v ≤ u*(3*h+2) ∧ 3*v ≤ u*(4*h+5) ∧
      ((u=2 ∧ v=3*h+2) ∨ (u=3 ∧ v=4*h+5)) := by
  dsimp only
  by_cases hc : h ≤ 4
  · simp [Packing.numerator,Packing.denominator,hc] <;> omega
  · simp [Packing.numerator,Packing.denominator,hc] <;> omega

theorem exact_four_tile (u : Nat) : Packing.Tile 4 u ↔
    u=0 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=15 := by
  unfold Packing.Tile
  omega

theorem least_five_period :
    Packing.SpatialPeriod 4 5 37 ∧ ∀ L, Packing.SpatialPeriod 4 5 L → 37 ≤ L := by
  exact Packing.integer_critical (n:=5) (by decide)

def center (i : Fin 5) : Nat := #[0,11,16,21,32][i.val]!
def offset (j : Fin 6) : Nat := #[0,6,7,8,9,15][j.val]!

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem printed_witness : ∀ i j : Fin 5, ∀ x y : Fin 6,
    (center i + offset x)%37 = (center j + offset y)%37 → i=j ∧ x=y := by
  decide

#print axioms printed_maximum
#print axioms exact_four_tile
#print axioms least_five_period
#print axioms printed_witness

end PaperAudit

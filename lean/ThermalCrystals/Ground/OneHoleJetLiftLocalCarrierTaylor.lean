import ThermalCrystals.Ground.OneHoleJetLiftLocalPolyMode
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailOrder

/-! # Descending through coordinate products on the shifted form space

For the s-th source order take r=s+1, k=s. Starting from a word of
length n<s-1, take j=s-2-n. The varying coefficient hits only the
full terminal word of length s-1. All shorter words are charged only
after projection, and every word charged is strictly longer than n.
This uses at most 2s derivatives of the coefficient. It applies on the
form carrier even when the ambient multiplication norm grows with the cell.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private ColumnEngine.coeff_tail ColumnEngine.class_eq_of_coeff from
  ThermalCrystals.Ground.GenericAngularGradientProjection
open private poly_line from ThermalCrystals.Ground.OneHoleJetLiftLocalPolyMode
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace F]

/-- A constant real-linear map, in particular the adjoint of the
realified form inclusion, commutes with removal of the low harmonics. -/
theorem oneHole_tail_real_map (k : ℕ) (B : H →L[ℝ] F) (u : Column 3 H) :
    angularTail k (B.compLpL 2 volume u) = B.compLpL 2 volume (angularTail k u) := by
  apply ColumnEngine.class_eq_of_coeff
  intro e
  filter_upwards [ColumnEngine.coeff_tail e k (B.compLpL 2 volume u),
    ColumnEngine.coeff_tail e k u,realModeCoefficient_map B e u,
    realModeCoefficient_map B e (angularTail k u)] with r h g a b
  change angCoeff e (B.compLpL 2 volume u) r = B (angCoeff e u r) at a
  change angCoeff e (B.compLpL 2 volume (angularTail k u)) r =
    B (angCoeff e (angularTail k u) r) at b
  rw [h,a,b,g,map_smul]

def oneHoleCarrierCost (r : ℕ) (D T : ℝ) : ℕ → ℝ
  | 0 => oneHoleTailOrderCost r (2^r * (D*T))
  | j+1 => D*T + 3 * oneHoleCarrierCost r D T j

local notation "Table" => List (Fin 3) → Phys → F →L[ℝ] F

private theorem carrier_product (k r j : ℕ) {D T : ℝ} (hD : 0 ≤ D)
    (hT : 0 ≤ T) (G : Table) (table : OneHoleMatrixRows (r+j) D G)
    (v : Column 3 F) (rows : OneHolePolyRows k r T j v) :
    OneHoleModeOrder r (angularTail k (oneHoleMatrixColumn (G []) v))
      (oneHoleCarrierCost r D T j) := by
  induction j generalizing G v with
  | zero => exact oneHole_local_tail_order k r _ (oneHole_order_matrix table hD hT v rows)
  | succ j ih =>
    rw [OneHolePolyRows] at rows
    choose X rep sub using rows.2
    let Y := fun i => oneHoleMatrixColumn (oneHoleLineAverage G i []) (X i)
    have axis (i) : OneHoleModeOrder r (angularTail k (Y i)) (oneHoleCarrierCost r D T j) :=
      ih _ (oneHole_line_average_rows (k := r+j) table hD i) _ (sub i)
    rw [poly_line (k := r+j) table hD v X rep,map_add,oneHole_tail_real_map,map_sum]
    exact oneHole_order_plus (oneHole_order_fibre rows.1 (G [] 0)
      ((table [] (by simp)).2.2.1 0) hD) (oneHole_order_sum_three _ axis)

/-- The vanishing term never requires the current unprojected column
in Hʳ. There is no commutation of a variable multiplier with the tail. -/
theorem oneHole_carrier_taylor (k r j : ℕ) {D T : ℝ} (hD : 0 ≤ D)
    (hT : 0 ≤ T) (G : Table) (table : OneHoleMatrixRows (r+j+1) D G)
    (zero : G [] 0 = 0) (v : Column 3 F)
    (rows : ∀ i : Fin 3, ∃ X : Column 3 F, (∀ᵐ x ∂volume, X x = x i • v x) ∧
      OneHolePolyRows k r T j X) :
    OneHoleModeOrder r (angularTail k (oneHoleMatrixColumn (G []) v))
      (3 * oneHoleCarrierCost r D T j) := by
  choose X rep sub using rows
  let Y := fun i => oneHoleMatrixColumn (oneHoleLineAverage G i []) (X i)
  have axis (i) : OneHoleModeOrder r (angularTail k (Y i)) (oneHoleCarrierCost r D T j) :=
    carrier_product k r j hD hT _ (oneHole_line_average_rows table hD i) _ (sub i)
  have z : (G [] 0).compLpL 2 volume v = 0 := by
    apply Lp.ext
    filter_upwards [(G [] 0).coeFn_compLpL v,Lp.coeFn_zero F 2 (volume : Measure Phys)] with x e f
    rw [e,zero,ContinuousLinearMap.zero_apply]
    exact f.symm
  rw [poly_line table hD v X rep,z,zero_add,map_sum]
  exact oneHole_order_sum_three _ axis

end ThermalCrystals.Ground.LiftRegularity

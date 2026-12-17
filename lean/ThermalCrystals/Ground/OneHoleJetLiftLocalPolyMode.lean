import ThermalCrystals.Ground.OneHoleJetLiftModeOrderFive
import ThermalCrystals.Ground.OneHoleJetLiftModeGeometry
import ThermalCrystals.Ground.OneHoleJetLiftModeTop
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailLinear
import ThermalCrystals.Ground.OneHoleJetLiftLocalTaylorLine
import ThermalCrystals.Ground.LiftPhysicalModeEnergy

/-! # Normalized modes of a vanishing operator times a column

At each positive polynomial degree extract only the constant part of
the current operator. Project the corresponding coordinate product
after multiplication by its coordinates. The last, varying coefficient
acts on the full product. No spectator form is moved past a multiplier.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private kept_modes from ThermalCrystals.Ground.OneHoleJetLiftLocalTailLinear
open private raw_sub from ThermalCrystals.Ground.OneHoleJetLiftModeTop
open private row_sum_read from ThermalCrystals.Ground.OneHoleJetLiftModeGeometry
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def oneHolePolyProjectionCost (d : ℕ) : ℕ → ℝ → ℝ
  | 0, B => Real.sqrt ((partialWaveArea d).toReal * B^2)
  | 1, B => max (Real.sqrt ((partialWaveArea d).toReal * B^2)) (oneHoleRadialGradientCost d B)
  | s+2, B => 4 * oneHolePolyProjectionCost d s (oneHoleTraceCost B)

private theorem projection_pos (d s : ℕ) (B : ℝ) : 0 ≤ oneHolePolyProjectionCost d s B := by
  induction s using Nat.strongRecOn generalizing B with
  | ind s ih =>
    match s with
    | 0 => exact Real.sqrt_nonneg _
    | 1 => exact (Real.sqrt_nonneg _).trans (le_max_left _ _)
    | r+2 => exact mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (ih r (by omega) _)

theorem oneHole_poly_projection [TopologicalSpace.SeparableSpace H]
    (d s : ℕ) (a : Fin (2*d+1)) (u : Column 3 H) {B : ℝ}
    (h : OneHoleModeOrder s u B) :
    OneHoleModeOrder s (oneHoleRawMode d a u) (oneHolePolyProjectionCost d s B) := by
  induction s using Nat.strongRecOn generalizing u B with
  | ind s ih =>
    match s with
    | 0 => exact oneHole_raw_mode_norm d a u h
    | 1 =>
      rw [OneHoleModeOrder] at h
      obtain ⟨mass,g,w,bd⟩ := h
      have grad : OneHoleGradient u B := ⟨g,w,bd⟩
      exact oneHole_mode_order_radial d a u mass (oneHole_mode_radial_gradient d a u grad)
    | r+2 =>
      obtain ⟨g,p,w,grad,paid⟩ := oneHole_order_trace r u h
      exact oneHole_mode_order_step d a r u g p w grad (ih r (by omega) _ paid)

private theorem poly_raw_add (d : ℕ) (a : Fin (2*d+1)) (u v : Column 3 H) :
    oneHoleRawMode d a (u+v) = oneHoleRawMode d a u + oneHoleRawMode d a v := by
  have h := raw_sub d a (u+v) v
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

private theorem poly_raw_map (d : ℕ) (a : Fin (2*d+1)) (u : Column 3 H) (B : H →L[ℝ] H) :
    oneHoleRawMode d a (B.compLpL 2 volume u) = B.compLpL 2 volume (oneHoleRawMode d a u) := by
  apply Lp.ext
  filter_upwards [jetColumn_ae (realMode_form_mass d a (B.compLpL 2 volume u)).1,
    jetColumn_ae (realMode_form_mass d a u).1,B.coeFn_compLpL (oneHoleRawMode d a u),
    ae_lifted_radius d (realModeCoefficient_map B ⟨d,a⟩ u)] with X e f g h
  rw [g]
  unfold oneHoleRawMode
  rw [e,f,h,map_smul]

private theorem poly_raw_tail (d : ℕ) (a : Fin (2*d+1)) (u : Column 3 H) :
    oneHoleRawMode d a (angularTail d u) = oneHoleRawMode d a u := by
  apply Lp.ext
  filter_upwards [jetColumn_ae (realMode_form_mass d a (angularTail d u)).1,
    jetColumn_ae (realMode_form_mass d a u).1,ae_lifted_radius d (kept_modes d d le_rfl u)]
    with X e f keep
  unfold oneHoleRawMode
  rw [e,f]
  exact keep a

local notation "Table" => List (Fin 3) → Phys → H →L[ℝ] H

private theorem poly_line {k : ℕ} {D : ℝ} {G : Table}
    (table : OneHoleMatrixRows (k+1) D G) (hD : 0 ≤ D)
    (v : Column 3 H) (X : Fin 3 → Column 3 H)
    (rep : ∀ i, ∀ᵐ x ∂volume, X i x = x i • v x) :
    oneHoleMatrixColumn (G []) v = (G [] 0).compLpL 2 volume v +
      ∑ i, oneHoleMatrixColumn (oneHoleLineAverage G i []) (X i) := by
  let F := fun i => oneHoleMatrixColumn (oneHoleLineAverage G i []) (X i)
  let f := fun i (x : Phys) => oneHoleLineAverage G i [] x (x i • v x)
  have read (i) : ⇑(F i) =ᵐ[volume] f i := by
    filter_upwards [oneHole_matrix_column_read (oneHole_line_average_rows table hD i) (X i),
      rep i] with x e r
    exact e.trans (congrArg (oneHoleLineAverage G i [] x) r)
  apply Lp.ext
  filter_upwards [oneHole_matrix_column_read table v,
    Lp.coeFn_add ((G [] 0).compLpL 2 volume v) (∑ i, F i),
    (G [] 0).coeFn_compLpL v,row_sum_read F f read] with x e b c g
  change oneHoleMatrixColumn (G []) v x = ((G [] 0).compLpL 2 volume v + ∑ i, F i) x
  rw [e,b,Pi.add_apply,c,g,oneHole_line_average_split table x,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
  simp only [f,ContinuousLinearMap.smul_apply,map_smul]

/-- At a constant coefficient only the high tail is charged. At the
last level the coefficient still depends on position. -/
def OneHolePolyRows (d s : ℕ) (T : ℝ) : ℕ → Column 3 H → Prop
  | 0, v => OneHoleModeOrder s v T
  | j+1, v => OneHoleModeOrder s (angularTail d v) T ∧
      ∀ i : Fin 3, ∃ X : Column 3 H, (∀ᵐ x ∂volume, X x = x i • v x) ∧
        OneHolePolyRows d s T j X

def oneHolePolyCost (d s : ℕ) (D T : ℝ) : ℕ → ℝ
  | 0 => oneHolePolyProjectionCost d s (2^s * (D*T))
  | j+1 => D * oneHolePolyProjectionCost d s T + 3 * oneHolePolyCost d s D T j

theorem oneHole_poly_cost_nonneg (d s j : ℕ) {D : ℝ} (T : ℝ) (hD : 0 ≤ D) :
    0 ≤ oneHolePolyCost d s D T j := by
  induction j with
  | zero => exact projection_pos _ _ _
  | succ j ih =>
    change 0 ≤ D * oneHolePolyProjectionCost d s T + 3 * oneHolePolyCost d s D T j
    refine add_nonneg (mul_nonneg hD (projection_pos d s T)) ?_
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 3) ih

variable [TopologicalSpace.SeparableSpace H]

private theorem poly_mode (d s j : ℕ) (a : Fin (2*d+1)) {D T : ℝ} (hD : 0 ≤ D)
    (hT : 0 ≤ T) (G : Table) (table : OneHoleMatrixRows (s+j) D G)
    (v : Column 3 H) (rows : OneHolePolyRows d s T j v) :
    OneHoleModeOrder s (oneHoleRawMode d a (oneHoleMatrixColumn (G []) v))
      (oneHolePolyCost d s D T j) := by
  induction j generalizing G v with
  | zero => exact oneHole_poly_projection d s a _ (oneHole_order_matrix table hD hT v rows)
  | succ j ih =>
    rw [OneHolePolyRows] at rows
    choose X rep sub using rows.2
    let F := fun i => oneHoleMatrixColumn (oneHoleLineAverage G i []) (X i)
    have axis (i) : OneHoleModeOrder s (oneHoleRawMode d a (F i)) (oneHolePolyCost d s D T j) :=
      ih _ (oneHole_line_average_rows (k := s+j) table hD i) _ (sub i)
    have sum : oneHoleRawMode d a (∑ i, F i) = ∑ i, oneHoleRawMode d a (F i) := by
      simp only [Fin.sum_univ_three,poly_raw_add]
    rw [poly_line (k := s+j) table hD v X rep,poly_raw_add,poly_raw_map,sum,← poly_raw_tail d a v]
    exact oneHole_order_plus (oneHole_order_fibre (oneHole_poly_projection d s a _ rows.1)
      (G [] 0) ((table [] (by simp)).2.2.1 0) hD) (oneHole_order_sum_three _ axis)

/-- An increment has no zeroth Taylor term. No bound on the unweighted
column at the requested order occurs in this input. -/
theorem oneHole_poly_mode (d s j : ℕ) (a : Fin (2*d+1)) {D T : ℝ} (hD : 0 ≤ D)
    (hT : 0 ≤ T) (G : Table) (table : OneHoleMatrixRows (s+j+1) D G)
    (zero : G [] 0 = 0) (v : Column 3 H)
    (rows : ∀ i : Fin 3, ∃ X : Column 3 H, (∀ᵐ x ∂volume, X x = x i • v x) ∧
      OneHolePolyRows d s T j X) :
    OneHoleModeOrder s (oneHoleRawMode d a (oneHoleMatrixColumn (G []) v))
      (3 * oneHolePolyCost d s D T j) := by
  choose X rep sub using rows
  let F := fun i => oneHoleMatrixColumn (oneHoleLineAverage G i []) (X i)
  have axis (i) : OneHoleModeOrder s (oneHoleRawMode d a (F i)) (oneHolePolyCost d s D T j) :=
    poly_mode d s j a hD hT _ (oneHole_line_average_rows table hD i) _ (sub i)
  have sum : oneHoleRawMode d a (∑ i, F i) = ∑ i, oneHoleRawMode d a (F i) := by
    simp only [Fin.sum_univ_three,poly_raw_add]
  have z : (G [] 0).compLpL 2 volume v = 0 := by
    apply Lp.ext
    filter_upwards [(G [] 0).coeFn_compLpL v,Lp.coeFn_zero H 2 (volume : Measure Phys)] with x e f
    rw [e,zero,ContinuousLinearMap.zero_apply]
    exact f.symm
  rw [poly_line table hD v X rep,z,zero_add,sum]
  exact oneHole_order_sum_three _ axis

end ThermalCrystals.Ground.LiftRegularity

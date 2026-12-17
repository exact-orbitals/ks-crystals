import ThermalCrystals.Ground.OneHoleJetLiftLocalCorrectedDrift
import ThermalCrystals.Ground.PhysicalVaryingTagCut

/-! # Physical radial drift on the coordinate column

Keep the tag coordinate through projection. With θ = xᵢτ and τ one
on the given support, xᵢ∂ᵣV = ∂ᵣ(θV) − θV/r there. Both terms on
the right commute with the high projection.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private ColumnEngine.class_eq_of_coeff ColumnEngine.coeff_congr ColumnEngine.coeff_tail
  from ThermalCrystals.Ground.GenericAngularGradientProjection
open private tail_radial_cut axis_sum_cut from ThermalCrystals.Ground.OneHoleJetLiftLocalTailRadial
open private plateau_deriv from ThermalCrystals.Ground.OneHoleJetLiftLocalPlateau
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem pole_mode (e : SphIdx) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), angCoeff e (parentPrimaryPole 1 u) r =
      r⁻¹ • angCoeff e u r := by
  filter_upwards [ColumnEngine.coeff_congr e (parentPrimaryPole_ae 1 u g weak),
    ae_restrict_mem measurableSet_Ioi] with r h (hr : 0 < r)
  rw [h,angCoeff,angCoeff,← integral_smul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [one_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_eq_of_mem_sphere ω,
    mul_one,smul_comm]

private theorem pole_project (k : ℕ) (u : Column 3 H) (g v : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j))
    (high : HasHilbertWeakGradientN (angularTail k u) (fun j => v j)) :
    angularTail k (parentPrimaryPole 1 u) = parentPrimaryPole 1 (angularTail k u) := by
  apply ColumnEngine.class_eq_of_coeff
  intro e
  filter_upwards [ColumnEngine.coeff_tail e k (parentPrimaryPole 1 u),
    ColumnEngine.coeff_tail e k u,pole_mode e u g weak,pole_mode e _ v high] with r h a b c
  rw [h,c,b,a,smul_comm]

/-- A product rule gives an identity for the radial derivative on the
cutoff. Apply the angular projection only after summing the three axes.
The cutoff on the left need not be radial. -/
theorem CoordinateDrift.axis_order (k s : ℕ) (Z : ℝ) (φ : Cutoff 3)
    (g : Fin 3 → Column 3 H) {W : Column 3 H} {B : ℝ}
    (split : cutColumn φ (radialGradLp g) = W)
    (paid : OneHoleModeOrder s (angularTail k W) B) :
    OneHoleModeOrder s (angularTail k (∑ j, oneHoleAxisDir Z j (cutColumn φ (g j))))
      (|Z| * B) := by
  rw [axis_sum_cut,split,ContinuousLinearMap.map_smul_of_tower]
  exact oneHole_order_scale paid Z

/-- Project the radial derivative and its pole together. The order bound
on the high column supplies the projected gradient used for both terms. -/
theorem CoordinateDrift.corrected (s k : ℕ) (le : s ≤ k+1) (χ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖)
    (U : Column 3 H) (d : Fin 3 → Column 3 H)
    (du : HasHilbertWeakGradientN U (fun j => d j))
    {D B : ℝ} (cap : OneHoleLocalCap s χ D)
    (top : OneHoleModeOrder (s+1) (angularTail (k+1) U) B) :
    OneHoleModeOrder s (angularTail (k+1) (cutColumn χ (radialGradLp d - parentPrimaryPole 1 U)))
      (2^s * (D * oneHoleCorrectedDriftCost s B)) := by
  have data := top
  rw [OneHoleModeOrder] at data
  obtain ⟨_,v,hv,_⟩ := data
  have h := (gradient_angularTail (k+1) U d v (hasHilbertWeakGradientN_three_iff.mp du)
    (hasHilbertWeakGradientN_three_iff.mp hv)).1
  have corr := oneHole_corrected_high_drift s k le _ v hv (oneHole_tail_fixed (k+1) U) top
  rw [tail_radial_cut (k+1) χ rad,map_sub,← h,pole_project (k+1) U d v du hv]
  exact oneHole_local_order_cut cap corr

def oneHolePlainDriftCost (s : ℕ) (Z D B : ℝ) :=
  |Z| * (2^s*(D*(3*oneHoleDirectionOrderCost s 1 B)))

/-- The same direction table pays the plain high column one order
earlier. This uses the physical gradient only on the localized pad. -/
theorem oneHole_plain_radial_order (s k : ℕ) (le : s ≤ k+1) (Z : ℝ)
    (χ : Cutoff 3) (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖)
    (V : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN V (fun j => g j)) {D B : ℝ} (cap : OneHoleLocalCap s χ D)
    (top : OneHoleModeOrder (s+1) (angularTail (k+1) V) B) :
    OneHoleModeOrder s (angularTail (k+1) (∑ j, oneHoleAxisDir Z j (cutColumn χ (g j))))
      (oneHolePlainDriftCost s Z D B) := by
  rw [OneHoleModeOrder] at top
  obtain ⟨_,v,hv,bd⟩ := top
  have h := (gradient_angularTail (k+1) V g v (hasHilbertWeakGradientN_three_iff.mp weak)
    (hasHilbertWeakGradientN_three_iff.mp hv)).1
  let d := fun j => oneHoleAxisDir 1 j (v j)
  have eq : radialGradLp v = ∑ j, d j := by
    have read : ⇑(radialGradLp v) =ᵐ[volume] radialGradientField (fun j => v j) :=
      (radialGradientField_memLp (fun j => Lp.memLp (v j))).coeFn_toLp
    apply Lp.ext
    filter_upwards [read,Lp.coeFn_fun_finsetSum Finset.univ d,
      ae_all_iff.mpr (fun j => oneHole_axis_dir_ae 1 j (v j))] with x e f r
    rw [e,f]
    refine Finset.sum_congr rfl fun j _ => ?_
    change cuspDirection j x • v j x = oneHoleAxisDir 1 j (v j) x
    rw [r j,one_mul]
  have each (j : Fin 3) : OneHoleModeOrder s (d j) (oneHoleDirectionOrderCost s 1 B) :=
    oneHole_high_direction s k le 1 j (v j)
      (oneHole_tail_derivative k _ v hv (oneHole_tail_fixed (k+1) V) j) (bd j)
  rw [axis_sum_cut,ContinuousLinearMap.map_smul_of_tower,tail_radial_cut (k+1) χ rad,← h,eq]
  exact oneHole_order_scale (oneHole_local_order_cut cap (oneHole_order_sum_three d each)) Z

/-- A homogeneous multiplier of degree t contributes t copies of the pole.
Combine the two L² estimates before applying the physical charge. -/
theorem CoordinateDrift.homogeneous (s k : ℕ) (le : s ≤ k+1) (t : ℝ) (χ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, χ x = p ‖x‖)
    (V : Column 3 H) (d : Fin 3 → Column 3 H)
    (du : HasHilbertWeakGradientN V (fun j => d j))
    {D X : ℝ} (cap : OneHoleLocalCap s χ D)
    (top : OneHoleModeOrder (s+1) (angularTail (k+1) V) X) :
    OneHoleModeOrder s (angularTail (k+1)
      (cutColumn χ (radialGradLp d - t • parentPrimaryPole 1 V)))
      (|1-t| * oneHolePlainDriftCost s 1 D X +
        |t| * (2^s * (D * oneHoleCorrectedDriftCost s X))) := by
  have plain := oneHole_plain_radial_order s k le 1 χ rad V d du cap top
  rw [axis_sum_cut,one_smul] at plain
  have corr := CoordinateDrift.corrected s k le χ rad V d du cap top
  have split (A P : Column 3 H) : cutColumn χ (A - t • P) =
      (1-t) • cutColumn χ A + t • cutColumn χ (A-P) := by
    change tagCutMap χ (A - t • P) = (1-t) • tagCutMap χ A + t • tagCutMap χ (A-P)
    simp only [map_sub,map_smul,sub_smul,one_smul,smul_sub]
    abel
  rw [split,map_add,ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower]
  exact oneHole_order_plus (oneHole_order_scale plain (1-t)) (oneHole_order_scale corr t)

end ThermalCrystals.Ground.LiftRegularity

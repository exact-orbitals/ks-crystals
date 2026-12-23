module

public import ThermalCrystals.Ground.ProductChartMultiplier
public import ThermalCrystals.Ground.AngularBoundedWeight
public import ThermalCrystals.Ground.AngularProjectionsH1

/-! # The finite-regularization angular test in the fixed chart form domain -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A bounded map between different Hilbert fibres transports the angular tail.
In particular this holds for the map from the form fibre to the kinetic fibre. -/
theorem angularTail_compLp_between (k : ℕ) (E : Q →L[ℂ] K) (u : Lp Q 2 (volume : Measure Phys)) :
    angularTail k (E.compLp u) = E.compLp (angularTail k u) := by
  have degree (d : ℕ) : angularProj d (E.compLp u) = E.compLp (angularProj d u) := by
    apply Lp.ext
    have hi := ae_memLp_sphereSlice (Lp.stronglyMeasurable u)
      ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))
    have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))), ∀ i : Fin (2*d+1),
        angCoeff ⟨d,i⟩ (fun x => E (u x)) r = E (angCoeff ⟨d,i⟩ u r) := by
      filter_upwards [hi] with r hs i
      unfold angCoeff
      rw [←E.integral_comp_comm (integrable_Yk_smul _ (integrable_of_memLp_sphere hs))]
      exact integral_congr_ae (.of_forall fun _ => (E.map_smul_of_tower _ _).symm)
    have h := (coeFn_angularProj d (E.compLp u)).trans (partialWave_congr_ae d (E.coeFn_compLp u))
    filter_upwards [h,E.coeFn_compLp (angularProj d u),coeFn_angularProj d u,ae_of_ae_radius hr] with x hx hE hd hc
    simp only [hx,hE,hd,partialWave,hc,map_sum,ContinuousLinearMap.map_smul_of_tower]
  change angularTail k ((E.compLpL 2 (volume : Measure Phys)) u) =
    (E.compLpL 2 (volume : Measure Phys)) (angularTail k u)
  simp only [angularTail,sub_apply,one_apply_eq_self,sum_apply,map_sub,map_sum]
  exact congrArg (_-·) (Finset.sum_congr rfl fun d _ => degree d)

end ThermalCrystals.Ground.ColumnRegularity

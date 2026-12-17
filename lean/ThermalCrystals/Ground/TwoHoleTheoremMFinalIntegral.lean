import ThermalCrystals.Ground.TwoHoleTheoremMReceiverTests

/-! # Resolve the three receiver functionals in the tested axis identity -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

variable {K Q : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]

private theorem scalar_pair_integrable (a : Phys → ℝ) (ha : MemLp a 2 volume)
    (θ : K →L[ℂ] ℂ) (v : Lp K 2 (volume : Measure Phys)) :
    Integrable (fun y => a y • θ (v y)) := by
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight θ
  have hb : MemLp (fun y => a y • θ) 2 volume := T.comp_memLp' ha
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.id ℂ (K →L[ℂ] ℂ)).memLp_of_bilin 1 hb (Lp.memLp v))

set_option maxHeartbeats 1000000 in
/-- Only the values on the support of φ enter the identity. The Laplacian
of the compact test also vanishes on its complement. -/
theorem theoremM_receiver_integral (ζ c : ℝ) (φ : Phys → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (θ : K →L[ℂ] ℂ) (b : Phys → Q →L[ℂ] ℂ)
    (hb : MemLp (fun y => twoHoleReceiverSourceTest ζ φ y • b y) 2 volume)
    (u h : Lp K 2 (volume : Measure Phys)) (v : Lp Q 2 (volume : Measure Phys))
    (p q : Phys → ℂ)
    (read : ∀ᵐ y ∂(volume : Measure Phys), y ∈ tsupport φ →
      p y = Real.exp (-ζ * ‖y‖) • θ (u y) ∧ q y = Real.exp (-ζ * ‖y‖) • b y (v y)) :
    let F := (twoHoleReceiverScalarTest (twoHoleReceiverSourceTest ζ φ)
      (twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hc) θ).restrictScalars ℝ
    let A := (twoHoleReceiverScalarTest (twoHoleReceiverKineticTest ζ φ)
      (twoHoleReceiverKineticTest_memLp ζ φ hφ hc) θ).restrictScalars ℝ
    let B := (twoHoleReceiverDualTest (fun y => twoHoleReceiverSourceTest ζ φ y • b y) hb).restrictScalars ℝ
    (A - c • F) u + B v = F h →
    (∫ y : Phys, (-(1 / 2 : ℝ) * (∑ i : Fin 3,
      iteratedFDeriv ℝ 2 φ y (fun _ => EuclideanSpace.single i (1:ℝ))) -
      (ζ / ‖y‖) * φ y) • p y) =
    ∫ y : Phys, φ y • (θ (Real.exp (-ζ * ‖y‖) • h y) - (q y - (c : ℂ) * p y)) := by
  intro F A B eq
  let a := twoHoleReceiverSourceTest ζ φ
  have ha := twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hc
  have eF (z : Lp K 2 (volume : Measure Phys)) :
      F z = ∫ y, a y • θ (z y) := twoHoleReceiverScalarTest_apply a ha θ z
  have eB : B v = ∫ y, a y • b y (v y) :=
    twoHoleReceiverDualTest_apply (fun y => a y • b y) hb v
  have ib : Integrable (fun y => a y • b y (v y)) :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.id ℂ (Q →L[ℂ] ℂ)).memLp_of_bilin 1 hb (Lp.memLp v))
  have iu := scalar_pair_integrable a ha θ u
  have ih := scalar_pair_integrable a ha θ h
  have lhs : A u = ∫ y, twoHoleReceiverKineticTest ζ φ y • θ (u y) :=
    twoHoleReceiverScalarTest_apply _ (twoHoleReceiverKineticTest_memLp ζ φ hφ hc) θ u
  have mid : A u = F h - (B v - c • F u) := by
    change A u - c • F u + B v = F h at eq
    rw [← eq]
    abel
  refine Eq.trans (b := A u) ?_ (mid.trans ?_)
  · rw [lhs]
    apply integral_congr_ae
    filter_upwards [read] with y hy
    by_cases mem : y ∈ tsupport φ
    · rw [(hy mem).1, twoHoleReceiverKineticTest, smul_smul, mul_comm _ (Real.exp _)]
    · have hv : iteratedFDeriv ℝ 2 φ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => mem (tsupport_iteratedFDeriv_subset 2 h))
      simp [twoHoleReceiverKineticTest, hv, image_eq_zero_of_notMem_tsupport mem]
  · have iuc : Integrable (fun y => c • (a y • θ (u y))) volume := iu.smul c
    have ibu : Integrable (fun y => a y • b y (v y) - c • (a y • θ (u y))) volume := ib.sub iuc
    rw [eF h, eB, eF u, ← integral_smul, ← integral_sub ib iuc, ← integral_sub ih ibu]
    apply integral_congr_ae
    filter_upwards [read] with y hy
    by_cases mem : y ∈ tsupport φ
    · rw [(hy mem).1, (hy mem).2, θ.map_smul_of_tower]
      simp only [a, twoHoleReceiverSourceTest, Complex.real_smul, Complex.ofReal_mul]
      ring
    · simp [a, twoHoleReceiverSourceTest, image_eq_zero_of_notMem_tsupport mem]

end ThermalCrystals.Ground

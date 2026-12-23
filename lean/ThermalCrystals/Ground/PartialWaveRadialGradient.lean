module

public import ThermalCrystals.Ground.PartialWaveRadialGradientTests
public import ThermalCrystals.Ground.PartialWaveSphereFlux
public import ThermalCrystals.Ground.PartialWavePuncture
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The Cartesian weak gradient of a lifted radial profile -/

@[expose] public noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private theorem radialFlux_positive_test (d : ℕ) {φ : MixedSobolev.PartialWaveSpace d → ℝ}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : 0 ∉ tsupport φ)
    (v : MixedSobolev.PartialWaveSpace d) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioi 0 ∧ ∀ r, 0 < r → ψ r = radialFluxTest d φ v r ∧
        deriv ψ r = deriv (radialFluxTest d φ v) r := by
  obtain ⟨ε,he,he'⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds h0)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:MixedSobolev.PartialWaveSpace d)).mp hc.isBounded
  apply partialWave_positive_test (contDiff_radialFluxTest d hd v) he (R := R)
  intro r hr hout
  have hz (u : sphere (0:MixedSobolev.PartialWaveSpace d) 1) : φ (r • (u:MixedSobolev.PartialWaveSpace d)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hn : ‖r • (u:MixedSobolev.PartialWaveSpace d)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]
    apply hout
    constructor
    · by_contra! hl
      exact (he' (by simpa only [mem_ball,dist_zero_right,hn] using hl)) hx
    · simpa only [mem_closedBall, dist_zero_right, hn] using hR hx
  simp [radialFluxTest, hz]

omit [CompleteSpace H] in
private theorem radialGradient_sum (d : ℕ) {B : ℝ → H} (v : MixedSobolev.PartialWaveSpace d)
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : MixedSobolev.PartialWaveSpace d) 1) :
    (∑ j, v j • (((r • (u : MixedSobolev.PartialWaveSpace d)) j / ‖r • (u : MixedSobolev.PartialWaveSpace d)‖) •
      B ‖r • (u : MixedSobolev.PartialWaveSpace d)‖)) = inner ℝ v (u : MixedSobolev.PartialWaveSpace d) • B r := by
  have hn : ‖r • (u:MixedSobolev.PartialWaveSpace d)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]
  rw [hn]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hr.ne', smul_smul,
    ← Finset.sum_smul]
  congr 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- A one-dimensional radial weak derivative gives every Cartesian distributional derivative
in the lifted Euclidean space, for all smooth compact tests including tests through the centre. -/
theorem partialWave_hasHilbertWeakGradient (d : ℕ) {V B : ℝ → H}
    (hf : MemLp (fun z : MixedSobolev.PartialWaveSpace d => V ‖z‖) 2)
    (hg : MemLp (fun z : MixedSobolev.PartialWaveSpace d => B ‖z‖) 2)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
      (∫ r, deriv ψ r • V r) = -∫ r, ψ r • B r) :
    HasHilbertWeakGradientN (fun z : MixedSobolev.PartialWaveSpace d => V ‖z‖)
      (fun j z => (z j / ‖z‖) • B ‖z‖) := by
  apply hasHilbertWeakGradientN_of_offZero (by omega) hf (partialWave_radialGradient_memLp hg)
  intro φ hd hc h0 v
  obtain ⟨ψ,hψ,hψc,hψs,heq⟩ := radialFlux_positive_test d hd hc h0 v
  have hL : Integrable (fun z : MixedSobolev.PartialWaveSpace d => fderiv ℝ φ z v • V ‖z‖) :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hd.continuous_fderiv (by simp))) (hc.fderiv_apply ℝ v)
  have hsum : MemLp (fun z : MixedSobolev.PartialWaveSpace d => ∑ j, v j • ((z j / ‖z‖) • B ‖z‖)) 2 :=
    memLp_finsetSum _ fun j _ => (partialWave_radialGradient_memLp hg j).const_smul (v j)
  have hR := (hsum.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd.continuous hc
  have h1 : (∫ z : MixedSobolev.PartialWaveSpace d, fderiv ℝ φ z v • V ‖z‖) = ∫ r in Ioi (0:ℝ), deriv ψ r • V r := by
    rw [partialWave_integral_polar d hL]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_deriv_radialFluxTest d hd hc v] with r hr hD
    rw [(heq r hr).2,hD, mul_smul, ← integral_smul_const]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < r from hr), norm_eq_of_mem_sphere u, mul_one]
  have h2 : (∫ z : MixedSobolev.PartialWaveSpace d, φ z • ∑ j, v j • ((z j / ‖z‖) • B ‖z‖)) =
      ∫ r in Ioi (0:ℝ), ψ r • B r := by
    rw [partialWave_integral_polar d hR]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [(heq r hr).1, radialFluxTest, mul_smul, ← integral_smul_const]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    rw [radialGradient_sum d v hr u, smul_smul, mul_comm]
  rw [h1,h2,setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hψs (tsupport_deriv_subset h))),zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hψs h)),zero_smul])]
  exact hweak ψ hψ hψc hψs

end ThermalCrystals.Ground

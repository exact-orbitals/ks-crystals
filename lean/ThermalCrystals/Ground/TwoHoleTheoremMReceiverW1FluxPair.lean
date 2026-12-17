import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeSource

/-! # The distributional receiver test on the once-gated graph -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity
open private weak_on_open from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal
open private outer_product from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
open private source_test_pair source_probe_second from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeSource

variable {n p : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One measured column determines both the value and derivative of the
cut test. In particular no estimate for a lift of P on Q is needed here. -/
theorem m1_flux_test (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (A : E →L[ℝ] E) (P : H →L[ℝ] H) (η : Cutoff 3)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let z := R.symm (yGraphTest I ψ hs hc θ)
    let v := R (A z)
    let Id := ContinuousLinearMap.id ℝ H
    J.comp A = (P.compLpL 2 volume).comp J →
      (⇑(energyValue I v) =ᵐ[volume] fun y => ψ y • P (I θ)) ∧
      ∀ j, energyGradient I j (cutEnergy I η v) =
        energyGradient Id j (yGraphTest Id (⇑η * ψ) (η.contDiff.mul hs) hc.mul_left (P (I θ))) := by
  intro J z v Id cmp
  have raw : ⇑(J z) =ᵐ[volume] fun y => ψ y • I θ := by
    change ⇑(energyValue I (R (R.symm (yGraphTest I ψ hs hc θ)))) =ᵐ[volume] _
    rw [R.apply_symm_apply]
    exact yGraphTest_value I ψ hs hc θ
  have rep : ⇑(energyValue I v) =ᵐ[volume] fun y => ψ y • P (I θ) := by
    have hit : energyValue I v = P.compLpL 2 volume (J z) := DFunLike.congr_fun cmp z
    rw [hit]
    filter_upwards [P.coeFn_compLpL (J z),raw] with y e h
    exact e.trans ((congrArg P h).trans (map_smul P _ _))
  refine ⟨rep,?_⟩
  intro j
  let t := yGraphTest Id (⇑η * ψ) (η.contDiff.mul hs) hc.mul_left (P (I θ))
  have same : ⇑(energyValue I (cutEnergy I η v)) =ᵐ[volume.restrict univ]
      ⇑(energyValue Id t) := by
    rw [Measure.restrict_univ,cutEnergy_value]
    refine EventuallyEq.trans ?_ (yGraphTest_value Id _ (η.contDiff.mul hs) hc.mul_left (P (I θ))).symm
    filter_upwards [cutColumn_ae η (energyValue I v),rep] with y e h
    change cutColumn η (energyValue I v) y = (η y * ψ y) • P (I θ)
    rw [e,h,smul_smul]
  apply Lp.ext
  simpa only [Measure.restrict_univ] using weak_on_open isOpen_univ
    (energyValue_gradient I (cutEnergy I η v)) (energyValue_gradient Id t) same j

private theorem flux_product_integral {f : Space n × Phys → H} (mf : MemLp f 2 volume)
    {φ : Space n → ℝ} (hφ : Continuous φ) (cφ : HasCompactSupport φ)
    {D : Phys → ℝ} (hd : Continuous D) (cd : HasCompactSupport D) :
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    yProbe D ⇑(probe b (topZeroSlices f)) = ∫ z : Space n × Phys, (φ z.1 * D z.2) • f z := by
  intro b
  have a : MemLp D 2 volume := hd.memLp_of_hasCompactSupport cd
  have e : probe a
      (probe b (topZeroSlices f)) = ∫ z : Space n × Phys, (φ z.1 * D z.2) • f z := outer_product mf hφ cφ hd cd
  rw [probe_apply] at e
  exact e

/-- Test the actual, already weighted source on its chart. The integral
sees only the source on the product of the two supports. No source
extension, wide G1 jet or pointwise trace is part of the pairing. -/
theorem m1_flux_source (I : Q →L[ℝ] H) (η : Cutoff 3) (j k : Fin 3)
    {Y : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 Y)
    {O : Set (Space n × Phys)} (ho : MeasurableSet O)
    {src : Space n × Phys → H} (base : Y [] [] =ᵐ[volume.restrict O] src)
    {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (sub : tsupport φ ×ˢ tsupport (⇑η) ⊆ O)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (v : energyGraph 3 I) (a : H) (rep : ⇑(energyValue I v) =ᵐ[volume] fun y => ψ y • a) :
    let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
    let D := yTestDerivative k (yTestDerivative j (⇑η * ψ))
    inner ℝ (probe b (topZeroSlices (Y [] [j,k]))) (cutColumn η (energyValue I v)) =
      inner ℝ (∫ z : Space n × Phys, (φ z.1 * D z.2) • src z) a := by
  intro b D
  have hd : ContDiff ℝ ∞ D := yTestDerivative_smooth k (yTestDerivative_smooth j (η.contDiff.mul hs))
  have cm : HasCompactSupport (⇑η * ψ) := hc.mul_left
  have cd : HasCompactSupport D := (cm.fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k)
  have tj : tsupport (yTestDerivative j (⇑η * ψ)) ⊆ tsupport (⇑η) :=
    (tsupport_fderiv_apply_subset ℝ (yAxis j)).trans tsupport_mul_subset_left
  have td : tsupport D ⊆ tsupport (⇑η) := (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans tj
  rw [← cutColumn_symmetric,source_test_pair η _ _ hs hc _ rep,
    source_probe_second (ψ := ⇑η * ψ) jet hφ cφ b (η.contDiff.mul hs) cm j k]
  apply congrArg (fun z => inner ℝ z a)
  refine (flux_product_integral (jet.memLp [] [] (by simp) (by simp)) hφ.continuous cφ
    hd.continuous cd).trans ?_
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' ho).mp base] with z e
  by_cases x : z.1 ∈ tsupport φ
  · by_cases y : z.2 ∈ tsupport D
    · rw [e (sub ⟨x,td y⟩)]
    · rw [image_eq_zero_of_notMem_tsupport y,mul_zero,zero_smul,zero_smul]
  · rw [image_eq_zero_of_notMem_tsupport x,zero_mul,zero_smul,zero_smul]

end ThermalCrystals.Ground.LiftRegularity

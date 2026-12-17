import ThermalCrystals.Ground.TwoHoleTheoremMReceiverTests
import ThermalCrystals.Ground.SobolevTraceMixed

/-! # Theorem M: passing the physical tensor test to the receiver slice

Both the scalar kinetic probe and the varying exterior-form probe are read
from the same square-integrable bases as M2 and G2. The tensor integral is
just the corresponding first-tag integral of the bounded receiver test.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-- A tensor receiver test is integrable by Hölder on the product. -/
theorem twoHoleTheoremM_receiver_tensor_integrable {n : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (a : Euc n → ℝ) (ha : MemLp a 2 volume)
    (b : Phys → K →L[ℂ] ℂ) (hb : MemLp b 2 volume)
    (u : Euc n × Phys → K) (hu : MemLp u 2 volume) :
    Integrable (fun z : Euc n × Phys => a z.1 • b z.2 (u z)) := by
  let μ := (volume : Measure (Euc n))
  let ν := (volume : Measure Phys)
  have hup : MemLp u 2 (μ.prod ν) := hu
  have ha2 := ha.integrable_norm_pow (by norm_num)
  have hb2 := hb.integrable_norm_pow (by norm_num)
  have hw0 : AEStronglyMeasurable (fun z : Euc n × Phys => ‖a z.1‖ * ‖b z.2‖) (μ.prod ν) :=
    ha.aestronglyMeasurable.norm.comp_fst.mul hb.aestronglyMeasurable.norm.comp_snd
  have hw : MemLp (fun z : Euc n × Phys => ‖a z.1‖ * ‖b z.2‖) 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq_norm hw0).2
    simpa only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
      ENNReal.toReal_ofNat] using ha2.mul_prod hb2
  change Integrable _ (μ.prod ν)
  have h := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hw hup.norm
  apply (memLp_one_iff_integrable.mp h).mono'
  · exact ha.aestronglyMeasurable.comp_fst.smul
      ((ContinuousLinearMap.id ℂ (K →L[ℂ] ℂ)).aestronglyMeasurable_comp₂
        hb.aestronglyMeasurable.comp_snd hup.aestronglyMeasurable)
  · filter_upwards with z
    change ‖a z.1 • b z.2 (u z)‖ ≤ ‖a z.1‖ * ‖b z.2‖ * ‖u z‖
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((b z.2).le_opNorm (u z)) (norm_nonneg _)

/-- Fubini for the tensor test with a varying bounded complex-linear
receiver probe. -/
theorem twoHoleTheoremM_receiver_fubini {n : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (a : Euc n → ℝ) (ha : MemLp a 2 volume)
    (b : Phys → K →L[ℂ] ℂ) (hb : MemLp b 2 volume)
    (u : Euc n × Phys → K) (hu : MemLp u 2 volume) :
    (∫ z : Euc n × Phys, a z.1 • b z.2 (u z)) =
      ∫ X : Euc n, a X • twoHoleReceiverDualTest b hb (mixedSlice u X) := by
  let μ := (volume : Measure (Euc n))
  let ν := (volume : Measure Phys)
  have hI : Integrable _ (μ.prod ν) := twoHoleTheoremM_receiver_tensor_integrable a ha b hb u hu
  change (∫ z : Euc n × Phys, a z.1 • b z.2 (u z) ∂μ.prod ν) = _
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [ae_memLp_mixedSlice hu] with X hx
  rw [integral_smul, twoHoleReceiverDualTest_apply]
  congr 1
  exact integral_congr_ae ((coeFn_mixedSlice hx).mono fun y hy => congrArg (b y) hy.symm)

/-- The same tensor identity for a fixed spectator functional and a scalar
receiver weight. In particular the weight may contain the receiver Coulomb
coefficient; it need not be smooth itself. -/
theorem twoHoleTheoremM_receiver_scalar_fubini {n : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (a : Euc n → ℝ) (ha : MemLp a 2 volume)
    (b : Phys → ℝ) (hb : MemLp b 2 volume)
    (Θ : K →L[ℂ] ℂ) (u : Euc n × Phys → K) (hu : MemLp u 2 volume) :
    (∫ z : Euc n × Phys, (a z.1 * b z.2) • Θ (u z)) =
      ∫ X : Euc n, a X • twoHoleReceiverScalarTest b hb Θ (mixedSlice u X) := by
  let T : ℝ →L[ℝ] (K →L[ℂ] ℂ) := (ContinuousLinearMap.id ℝ ℝ).smulRight Θ
  simpa only [twoHoleReceiverScalarTest, smul_apply, smul_smul] using
    twoHoleTheoremM_receiver_fubini a ha (fun y => b y • Θ) (T.comp_memLp' hb) u hu

theorem twoHoleTheoremM_receiver_scalar_tensor_integrable {n : ℕ} {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (a : Euc n → ℝ) (ha : MemLp a 2 volume)
    (b : Phys → ℝ) (hb : MemLp b 2 volume)
    (Θ : K →L[ℂ] ℂ) (u : Euc n × Phys → K) (hu : MemLp u 2 volume) :
    Integrable (fun z : Euc n × Phys => (a z.1 * b z.2) • Θ (u z)) := by
  let T : ℝ →L[ℝ] (K →L[ℂ] ℂ) := (ContinuousLinearMap.id ℝ ℝ).smulRight Θ
  simpa only [smul_apply, smul_smul] using twoHoleTheoremM_receiver_tensor_integrable
    a ha (fun y => b y • Θ) (T.comp_memLp' hb) u hu

private theorem receiver_slice_test_integrable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [InnerProductSpace ℝ H]
    (a : Euc n → ℝ) (ha : MemLp a 2 volume)
    (L : Lp H 2 (volume : Measure Phys) →L[ℂ] ℂ) (W : Euc n × Phys → H)
    (hW : MemLp W 2 volume) : Integrable (fun X => a X • L (mixedSlice W X)) := by
  have h := (L.restrictScalars ℝ).comp_memLp' (memLp_mixedSlice hW)
  let sm : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  exact memLp_one_iff_integrable.mp (sm.memLp_of_bilin 1 ha h)

/-- Express the bare projected tensor test, after writing its fields in
gauged coordinates, as a scalar first-tag distributional row. The receiver
kinetic weight includes the genuine Coulomb term. `a₀` is the first-tag
test times its inverse gauge, while `a₂` is the first-tag kinetic test
(including the first pole) times that same inverse gauge. The three
product fields are precisely the kinetic, source and form bases used
by the M3 residual, not independently chosen scalar representatives. -/
theorem twoHoleTheoremM_projected_receiver_row {n : ℕ} {K Q : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [InnerProductSpace ℝ Q]
    (ζ : ℝ) (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (Θ : K →L[ℂ] ℂ) (b : Phys → Q →L[ℂ] ℂ)
    (hb : MemLp (fun y => twoHoleReceiverSourceTest ζ φ y • b y) 2 volume)
    (U G : Euc n × Phys → K) (V : Euc n × Phys → Q)
    (hU : MemLp U 2 volume) (hG : MemLp G 2 volume) (hV : MemLp V 2 volume)
    (a₀ a₂ : Euc n → ℝ) (ha₀ : MemLp a₀ 2 volume) (ha₂ : MemLp a₂ 2 volume)
    (row : (∫ z, (a₂ z.1 * twoHoleReceiverSourceTest ζ φ z.2) • Θ (U z)) =
      (∫ z, (a₀ z.1 * twoHoleReceiverSourceTest ζ φ z.2) • Θ (G z)) -
      (∫ z, (a₀ z.1 * twoHoleReceiverKineticTest ζ φ z.2) • Θ (U z)) -
      (∫ z, a₀ z.1 • (twoHoleReceiverSourceTest ζ φ z.2 • b z.2) (V z))) :
    let F := twoHoleReceiverScalarTest (twoHoleReceiverSourceTest ζ φ)
      (twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hφc) Θ
    let A := twoHoleReceiverScalarTest (twoHoleReceiverKineticTest ζ φ)
      (twoHoleReceiverKineticTest_memLp ζ φ hφ hφc) Θ
    let B := twoHoleReceiverDualTest (fun y => twoHoleReceiverSourceTest ζ φ y • b y) hb
    (∫ X : Euc n, a₂ X • F (mixedSlice U X)) =
      ∫ X : Euc n, a₀ X • (F (mixedSlice G X) - A (mixedSlice U X) - B (mixedSlice V X)) := by
  intro F A B
  have hs := twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hφc
  have ht := twoHoleReceiverKineticTest_memLp ζ φ hφ hφc
  have eU := twoHoleTheoremM_receiver_scalar_fubini a₂ ha₂ _ hs Θ U hU
  have eG := twoHoleTheoremM_receiver_scalar_fubini a₀ ha₀ _ hs Θ G hG
  have eA := twoHoleTheoremM_receiver_scalar_fubini a₀ ha₀ _ ht Θ U hU
  have eB := twoHoleTheoremM_receiver_fubini a₀ ha₀ _ hb V hV
  have h1 := receiver_slice_test_integrable a₀ ha₀ F G hG
  have h2 := receiver_slice_test_integrable a₀ ha₀ A U hU
  have h3 := receiver_slice_test_integrable a₀ ha₀ B V hV
  simp_rw [smul_sub]
  have e := integral_sub (h1.sub h2) h3
  simp only [Pi.sub_apply] at e
  rw [e, integral_sub h1 h2]
  exact eU.symm.trans (row.trans (congrArg₂ (· - ·)
    (congrArg₂ (· - ·) eG eA) eB))

end ThermalCrystals.Ground

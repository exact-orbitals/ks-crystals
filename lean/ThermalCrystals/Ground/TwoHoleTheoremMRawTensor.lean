import ThermalCrystals.Ground.TwoHoleTheoremMBareTests
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverFubini
import ThermalCrystals.Ground.TwoHoleTheoremMTensorTest

/-! # Theorem M: identify the raw tensor residual on the actual chart -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

private theorem delta_eq_iterated {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin n)) :
    twoHoleTheoremM_delta φ x =
      ∑ i, iteratedFDeriv ℝ 2 φ x (fun _ => EuclideanSpace.single i 1) := by
  unfold twoHoleTheoremM_delta
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  unfold twoHoleTheoremM_part
  rw [fderiv_clm_apply
    (((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt)
    (differentiableAt_const _)]
  simp

/-- Split the pure Cartesian trace of the actual two-variable test.
The receiver Laplacian is the iterated derivative in frozen M3. -/
theorem twoHoleTheoremM_tensor_laplacian {d : ℕ} {χ : PartialWaveSpace d → ℝ}
    {φ : Phys → ℝ} (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ)
    (z : PartialWaveSpace d × Phys) :
    (∑ i : Fin (2 * d + 3), fderiv ℝ
      (fun p => fderiv ℝ (twoHoleTheoremMTensor χ φ) p (EuclideanSpace.single i 1, 0))
      z (EuclideanSpace.single i 1, 0)) +
    (∑ j : Fin 3, fderiv ℝ
      (fun p => fderiv ℝ (twoHoleTheoremMTensor χ φ) p (0, EuclideanSpace.single j 1))
      z (0, EuclideanSpace.single j 1)) =
    twoHoleTheoremM_delta χ z.1 * φ z.2 +
      χ z.1 * (∑ j : Fin 3, iteratedFDeriv ℝ 2 φ z.2 (fun _ => EuclideanSpace.single j 1)) := by
  simp only [twoHoleTheoremMTensor_second_fst hχ hφ, twoHoleTheoremMTensor_second_snd hχ hφ,
    ← Finset.sum_mul, ← Finset.mul_sum]
  change _ + χ z.1 * twoHoleTheoremM_delta φ z.2 = _
  rw [delta_eq_iterated hφ]
  rfl

/-- The bare projected equation on the chart, tested against the
separated `χφ` test. Its sign convention is
`[-Δ/2 − Z/r − ζ/s] u + form − source = 0`. -/
def twoHoleTheoremM_raw_tensor_residual {d : ℕ} (Z ζ : ℝ)
    (χ : PartialWaveSpace d → ℝ) (φ : Phys → ℝ)
    (u g q : PartialWaveSpace d × Phys → ℂ) (z : PartialWaveSpace d × Phys) : ℂ :=
  ((-(1 / 2 : ℝ)) * (twoHoleTheoremM_delta χ z.1 * φ z.2 + χ z.1 *
    (∑ j : Fin 3, iteratedFDeriv ℝ 2 φ z.2 (fun _ => EuclideanSpace.single j 1))) -
    (Z / ‖z.1‖ + ζ / ‖z.2‖) * (χ z.1 * φ z.2)) • u z +
    (χ z.1 * φ z.2) • (q z - g z)

universe u v

/-- Normalize the bare residual using only the a.e. identities of the three
physical bases on the test chart. Product-chart equality is enough. Outside
the chart the tensor test and all of its needed derivatives vanish. -/
theorem twoHoleTheoremM_raw_tensor_normalize {d : ℕ} {K : Type u} {Q : Type v}
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (κ Z ζ : ℝ) (χ : PartialWaveSpace d → ℝ) (φ : Phys → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (away : (0 : PartialWaveSpace d) ∉ tsupport χ)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (O : Set (PartialWaveSpace d × Phys))
    (inside : tsupport χ ×ˢ tsupport φ ⊆ O)
    (Θ : K →L[ℂ] ℂ) (b : Phys → Q →L[ℂ] ℂ)
    (hb : MemLp (fun y => twoHoleReceiverSourceTest ζ φ y • b y) 2 volume)
    (U G : PartialWaveSpace d × Phys → K) (V : PartialWaveSpace d × Phys → Q)
    (hU : MemLp U 2 volume) (hG : MemLp G 2 volume) (hV : MemLp V 2 volume)
    (u g q : PartialWaveSpace d × Phys → ℂ) :
    let inv := fun z : PartialWaveSpace d × Phys =>
      Real.exp (-κ * ‖z.1‖) * Real.exp (-ζ * ‖z.2‖)
    u =ᵐ[volume.restrict O] (fun z => inv z • Θ (U z)) →
    g =ᵐ[volume.restrict O] (fun z => inv z • Θ (G z)) →
    q =ᵐ[volume.restrict O] (fun z => inv z • b z.2 (V z)) →
    (∫ z in O, twoHoleTheoremM_raw_tensor_residual Z ζ χ φ u g q z) = 0 →
    let a₀ := twoHoleTheoremM_bare_mass_test κ χ
    let a₂ := twoHoleTheoremM_bare_kinetic_test κ Z χ
    (∫ z, (a₂ z.1 * twoHoleReceiverSourceTest ζ φ z.2) • Θ (U z)) =
      (∫ z, (a₀ z.1 * twoHoleReceiverSourceTest ζ φ z.2) • Θ (G z)) -
      (∫ z, (a₀ z.1 * twoHoleReceiverKineticTest ζ φ z.2) • Θ (U z)) -
      (∫ z, a₀ z.1 • (twoHoleReceiverSourceTest ζ φ z.2 • b z.2) (V z)) := by
  intro inv hu hg hq h a₀ a₂
  let L := fun z => (a₂ z.1 * twoHoleReceiverSourceTest ζ φ z.2) • Θ (U z)
  let S := fun z => (a₀ z.1 * twoHoleReceiverSourceTest ζ φ z.2) • Θ (G z)
  let R := fun z => (a₀ z.1 * twoHoleReceiverKineticTest ζ φ z.2) • Θ (U z)
  let Qx := fun z => a₀ z.1 • (twoHoleReceiverSourceTest ζ φ z.2 • b z.2) (V z)
  have support₀ {z : PartialWaveSpace d × Phys} (hz : z ∉ O) :
      L z = 0 ∧ S z = 0 ∧ R z = 0 ∧ Qx z = 0 := by
    by_cases hx : z.1 ∈ tsupport χ
    · have hy : z.2 ∉ tsupport φ := fun hp => hz (inside ⟨hx, hp⟩)
      have hzφ := image_eq_zero_of_notMem_tsupport hy
      have hzΔ := twoHoleTheoremM_delta_zero_off φ hy
      rw [delta_eq_iterated hφ] at hzΔ
      have hzT : twoHoleReceiverKineticTest ζ φ z.2 = 0 := by
        rw [twoHoleReceiverKineticTest, hzφ, hzΔ]
        ring
      simp [L, S, R, Qx, twoHoleReceiverSourceTest, hzφ, hzT]
    · have hxχ := image_eq_zero_of_notMem_tsupport hx
      have hxΔ := twoHoleTheoremM_delta_zero_off χ hx
      simp [L, S, R, Qx, a₀, a₂, twoHoleTheoremM_bare_mass_test,
        twoHoleTheoremM_bare_kinetic_test, hxχ, hxΔ]
  have e : (fun z => L z + R z + Qx z - S z) =ᵐ[volume.restrict O]
      twoHoleTheoremM_raw_tensor_residual Z ζ χ φ u g q := by
    filter_upwards [hu, hg, hq] with z ezu ezg ezq
    rw [twoHoleTheoremM_raw_tensor_residual, ezu, ezg, ezq]
    simp only [L, R, Qx, S, a₀, a₂, inv, twoHoleTheoremM_bare_mass_test,
      twoHoleTheoremM_bare_kinetic_test, twoHoleReceiverSourceTest, twoHoleReceiverKineticTest,
      smul_apply, smul_sub, smul_smul]
    simp only [mul_add, add_mul, mul_sub, sub_mul, add_smul, sub_smul]
    match_scalars <;> ring
  have ei : (∫ z, L z + R z + Qx z - S z) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) (by
      intro z hz
      obtain ⟨eL, eS, eR, eQ⟩ := support₀ hz
      simp [eL, eS, eR, eQ])]
    exact (integral_congr_ae e).trans h
  have hs := twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hcφ
  have hk := twoHoleReceiverKineticTest_memLp ζ φ hφ hcφ
  have ha₀ := twoHoleTheoremM_bare_mass_test_memLp κ χ hχ.continuous hcχ
  have ha₂ := twoHoleTheoremM_bare_kinetic_test_memLp κ Z χ hχ hcχ away
  have iL : Integrable L := twoHoleTheoremM_receiver_scalar_tensor_integrable a₂ ha₂ _ hs Θ U hU
  have iS : Integrable S := twoHoleTheoremM_receiver_scalar_tensor_integrable a₀ ha₀ _ hs Θ G hG
  have iR : Integrable R := twoHoleTheoremM_receiver_scalar_tensor_integrable a₀ ha₀ _ hk Θ U hU
  have iQ : Integrable Qx := twoHoleTheoremM_receiver_tensor_integrable a₀ ha₀ _ hb V hV
  have esub := integral_sub ((iL.add iR).add iQ) iS
  have eadd := integral_add (iL.add iR) iQ
  simp only [Pi.add_apply] at esub
  simp only [Pi.add_apply] at eadd
  rw [esub, eadd, integral_add iL iR] at ei
  change (∫ z, L z) = (∫ z, S z) - (∫ z, R z) - ∫ z, Qx z
  linear_combination (norm := abel) ei

end ThermalCrystals.Ground

import ThermalCrystals.Ground.AxisBootstrapWeakPoisson
import ThermalCrystals.Ground.TwoHoleTheoremMRawTensor

/-! # Theorem M: the literal bare weak Poisson input of the M3 adapter -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open AxisBootstrap

/-- Ground's bare `WeakPoissonOn` law gives the sign and coefficients of
the projected receiver equation on the actual tensor test. There is no
additive cell energy in this statement. The two integrability hypotheses
are for the compactly tested densities, not separate global densities. -/
theorem twoHoleTheoremM_raw_tensor_of_weakPoisson {d : ℕ} (Z ζ : ℝ)
    {O : Set (Chart d)} {u g q : Chart d → ℂ}
    (h : WeakPoissonOn O u
      (fun z => (Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + g z - q z))
    (χ : PartialWaveSpace d → ℝ) (φ : Phys → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (inside : tsupport χ ×ˢ tsupport φ ⊆ O)
    (hi₁ : IntegrableOn (fun z => laplacian (twoHoleTheoremMTensor χ φ) z • u z) O)
    (hi₂ : IntegrableOn (fun z => twoHoleTheoremMTensor χ φ z •
      ((Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + g z - q z)) O) :
    (∫ z in O, twoHoleTheoremM_raw_tensor_residual Z ζ χ φ u g q z) = 0 := by
  let ψ := twoHoleTheoremMTensor χ φ
  let L : Chart d → ℂ := fun z => laplacian ψ z • u z
  let R : Chart d → ℂ :=
    fun z => ψ z • ((Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + g z - q z)
  have law : (∫ z in O, L z) = (-2 : ℝ) • ∫ z in O, R z :=
    h ψ (twoHoleTheoremMTensor_smooth hχ hφ) (twoHoleTheoremMTensor_compact hcχ hcφ)
      ((twoHoleTheoremMTensor_tsupport χ φ).trans inside)
  have lap (z : Chart d) : laplacian ψ z =
      twoHoleTheoremM_delta χ z.1 * φ z.2 +
        χ z.1 * (∑ j : Fin 3, iteratedFDeriv ℝ 2 φ z.2 (fun _ => EuclideanSpace.single j 1)) := by
    simpa only [ψ, laplacian, Fintype.sum_sum_type, axis, EuclideanSpace.basisFun_apply]
      using twoHoleTheoremM_tensor_laplacian hχ hφ z
  have point (z : Chart d) : twoHoleTheoremM_raw_tensor_residual Z ζ χ φ u g q z =
      (-(1 / 2 : ℝ)) • L z - R z := by
    change _ = (-(1 / 2 : ℝ)) • (laplacian ψ z • u z) -
      ψ z • ((Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + g z - q z)
    rw [twoHoleTheoremM_raw_tensor_residual, lap]
    simp only [ψ, twoHoleTheoremMTensor, smul_smul, smul_add, smul_sub, sub_smul]
    rw [mul_comm (Z / ‖z.1‖ + ζ / ‖z.2‖)]
    abel
  calc
    (∫ z in O, twoHoleTheoremM_raw_tensor_residual Z ζ χ φ u g q z) =
        ∫ z in O, (-(1 / 2 : ℝ)) • L z - R z :=
      integral_congr_ae (ae_of_all _ point)
    _ = (-(1 / 2 : ℝ)) • (∫ z in O, L z) - ∫ z in O, R z := by
      have hL : IntegrableOn L O := hi₁
      have hR : IntegrableOn R O := hi₂
      have ed := integral_sub (hL.smul (-(1 / 2 : ℝ))) hR
      simp only [Pi.smul_apply] at ed
      rw [ed, integral_smul]
    _ = 0 := by rw [law, smul_smul]; norm_num

end ThermalCrystals.Ground
end

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open AxisBootstrap
open private delta_eq_iterated from ThermalCrystals.Ground.TwoHoleTheoremMRawTensor
open private receiver_test_inv_memLp from ThermalCrystals.Ground.TwoHoleTheoremMReceiverTests

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

private theorem m3_delta_weight_memLp {n : ℕ} (κ : ℝ) (f : Euc n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (fun x => Real.exp (-κ * ‖x‖) * twoHoleTheoremM_delta f x) 2 volume := by
  have hd : Continuous (twoHoleTheoremM_delta f) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (twoHoleTheoremM_part_smooth i (twoHoleTheoremM_part_smooth i hf)).continuous
  have hdc : HasCompactSupport (twoHoleTheoremM_delta f) :=
    hc.mono' fun _ h => by
      by_contra hn
      exact h (twoHoleTheoremM_delta_zero_off _ hn)
  have he : Continuous (fun x : Euc n => Real.exp (-κ * ‖x‖)) := by fun_prop
  exact (he.mul hd).memLp_of_hasCompactSupport hdc.mul_left

private theorem m3_first_pole_weight_memLp {d : ℕ} (κ Z : ℝ)
    (χ : PartialWaveSpace d → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (away : (0 : PartialWaveSpace d) ∉ tsupport χ) :
    MemLp (fun x => (Z / ‖x‖) * twoHoleTheoremM_bare_mass_test κ χ x) 2 volume := by
  let a := fun x : PartialWaveSpace d => Real.exp (-κ * ‖x‖) * twoHoleTheoremM_delta χ x
  have ha := m3_delta_weight_memLp κ χ hχ hc
  have hb := twoHoleTheoremM_bare_kinetic_test_memLp κ Z χ hχ hc away
  have h := (ha.const_mul (-(1 / 2 : ℝ))).sub hb
  refine h.ae_eq (ae_of_all _ fun x => ?_)
  change -(1 / 2 : ℝ) * a x - twoHoleTheoremM_bare_kinetic_test κ Z χ x = _
  unfold a twoHoleTheoremM_bare_mass_test twoHoleTheoremM_bare_kinetic_test
  ring

private theorem m3_second_pole_weight_memLp (ζ : ℝ) (φ : Phys → ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    MemLp (fun y => (ζ / ‖y‖) * twoHoleReceiverSourceTest ζ φ y) 2 volume := by
  have he : Continuous (fun y : Phys => Real.exp (-ζ * ‖y‖)) := by fun_prop
  have h := (receiver_test_inv_memLp _ (he.mul hφ) hc.mul_left).const_mul ζ
  refine h.ae_eq (ae_of_all _ fun y => ?_)
  change ζ * ((Real.exp (-ζ * ‖y‖) * φ y) * ‖y‖⁻¹) = _
  unfold twoHoleReceiverSourceTest
  simp only [div_eq_mul_inv]
  ring

universe u v

/-- The two integrability hypotheses of the projected tensor law follow
from the same three a.e. base identifications used to normalize that law.
The compact first-tag test avoids its pole, and the receiver Coulomb
weight is square integrable in physical dimension three. -/
theorem twoHoleTheoremM_bare_tensor_integrableOn {d : ℕ} {K : Type u} {Q : Type v}
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (κ Z ζ : ℝ) (χ : PartialWaveSpace d → ℝ) (φ : Phys → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (away : (0 : PartialWaveSpace d) ∉ tsupport χ)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (O : Set (Chart d)) (Θ : K →L[ℂ] ℂ) (b : Phys → Q →L[ℂ] ℂ)
    (hb : MemLp (fun y => twoHoleReceiverSourceTest ζ φ y • b y) 2 volume)
    (U G : Chart d → K) (V : Chart d → Q)
    (hU : MemLp U 2 volume) (hG : MemLp G 2 volume) (hV : MemLp V 2 volume)
    (u g q : Chart d → ℂ) :
    let inv := fun z : Chart d => Real.exp (-κ * ‖z.1‖) * Real.exp (-ζ * ‖z.2‖)
    u =ᵐ[volume.restrict O] (fun z => inv z • Θ (U z)) →
    g =ᵐ[volume.restrict O] (fun z => inv z • Θ (G z)) →
    q =ᵐ[volume.restrict O] (fun z => inv z • b z.2 (V z)) →
    IntegrableOn (fun z => laplacian (twoHoleTheoremMTensor χ φ) z • u z) O ∧
    IntegrableOn (fun z => twoHoleTheoremMTensor χ φ z •
      ((Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + g z - q z)) O := by
  intro inv hu hg hq
  let a := twoHoleTheoremM_bare_mass_test κ χ
  let f := twoHoleReceiverSourceTest ζ φ
  let dx := fun x : PartialWaveSpace d => Real.exp (-κ * ‖x‖) * twoHoleTheoremM_delta χ x
  let dy := fun y : Phys => Real.exp (-ζ * ‖y‖) * twoHoleTheoremM_delta φ y
  let px := fun x : PartialWaveSpace d => (Z / ‖x‖) * a x
  let py := fun y : Phys => (ζ / ‖y‖) * f y
  have ha : MemLp a 2 volume := twoHoleTheoremM_bare_mass_test_memLp κ χ hχ.continuous hcχ
  have hf : MemLp f 2 volume := twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hcφ
  have hx := twoHoleTheoremM_receiver_scalar_tensor_integrable dx (m3_delta_weight_memLp κ χ hχ hcχ) f hf Θ U hU
  have hy := twoHoleTheoremM_receiver_scalar_tensor_integrable a ha dy (m3_delta_weight_memLp ζ φ hφ hcφ) Θ U hU
  have hpx := twoHoleTheoremM_receiver_scalar_tensor_integrable px
    (m3_first_pole_weight_memLp κ Z χ hχ hcχ away) f hf Θ U hU
  have hpy := twoHoleTheoremM_receiver_scalar_tensor_integrable a ha py
    (m3_second_pole_weight_memLp ζ φ hφ.continuous hcφ) Θ U hU
  have hsrc := twoHoleTheoremM_receiver_scalar_tensor_integrable a ha f hf Θ G hG
  have hform := twoHoleTheoremM_receiver_tensor_integrable a ha
    (fun y => f y • b y) hb V hV
  have L := (hx.add hy).restrict (s := O)
  have R := (((hpx.add hpy).add hsrc).sub hform).restrict (s := O)
  constructor
  · refine L.congr ?_
    filter_upwards [hu] with z hz
    have ht : laplacian (twoHoleTheoremMTensor χ φ) z =
        twoHoleTheoremM_delta χ z.1 * φ z.2 + χ z.1 * twoHoleTheoremM_delta φ z.2 := by
      rw [delta_eq_iterated hφ]
      simpa only [laplacian, Fintype.sum_sum_type, axis, EuclideanSpace.basisFun_apply]
        using twoHoleTheoremM_tensor_laplacian hχ hφ z
    simp only [Pi.add_apply, dx, dy, a, f, twoHoleTheoremM_bare_mass_test,
      twoHoleReceiverSourceTest, hz, ht, inv, smul_smul, add_mul, add_smul]
    match_scalars; ring
  · refine R.congr ?_
    filter_upwards [hu, hg, hq] with z hzu hzg hzq
    simp only [Pi.add_apply, Pi.sub_apply, px, py, a, f, twoHoleTheoremM_bare_mass_test,
      twoHoleReceiverSourceTest, twoHoleTheoremMTensor, hzu, hzg, hzq, inv,
      smul_apply, smul_smul, smul_add, smul_sub, add_mul, add_smul]
    match_scalars <;> ring

/-- A matched bare weak Poisson law supplies the raw M3 tensor row on the
same chart. Its canonical tested integrability need not be assumed in
addition to the M2/G2 base matches. -/
theorem twoHoleTheoremM_raw_tensor_of_matched_weakPoisson {d : ℕ} {K : Type u} {Q : Type v}
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (κ Z ζ : ℝ) (χ : PartialWaveSpace d → ℝ) (φ : Phys → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (away : (0 : PartialWaveSpace d) ∉ tsupport χ)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (O : Set (Chart d)) (inside : tsupport χ ×ˢ tsupport φ ⊆ O)
    (Θ : K →L[ℂ] ℂ) (b : Phys → Q →L[ℂ] ℂ)
    (hb : MemLp (fun y => twoHoleReceiverSourceTest ζ φ y • b y) 2 volume)
    (U G : Chart d → K) (V : Chart d → Q)
    (hU : MemLp U 2 volume) (hG : MemLp G 2 volume) (hV : MemLp V 2 volume)
    (u g q : Chart d → ℂ)
    (h : WeakPoissonOn O u (fun z => (Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + g z - q z)) :
    let inv := fun z : Chart d => Real.exp (-κ * ‖z.1‖) * Real.exp (-ζ * ‖z.2‖)
    u =ᵐ[volume.restrict O] (fun z => inv z • Θ (U z)) →
    g =ᵐ[volume.restrict O] (fun z => inv z • Θ (G z)) →
    q =ᵐ[volume.restrict O] (fun z => inv z • b z.2 (V z)) →
    (∫ z in O, twoHoleTheoremM_raw_tensor_residual Z ζ χ φ u g q z) = 0 := by
  intro inv hu hg hq
  obtain ⟨i₁, i₂⟩ := twoHoleTheoremM_bare_tensor_integrableOn κ Z ζ χ φ hχ hcχ away hφ hcφ O
    Θ b hb U G V hU hG hV u g q hu hg hq
  exact twoHoleTheoremM_raw_tensor_of_weakPoisson Z ζ h χ φ hχ hcχ hφ hcφ inside i₁ i₂

end ThermalCrystals.Ground

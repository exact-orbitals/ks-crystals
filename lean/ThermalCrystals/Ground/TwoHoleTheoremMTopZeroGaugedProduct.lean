import ThermalCrystals.Ground.TwoHoleTheoremMPhysicalSameChart
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroForcing
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroFormTest
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroJointTest

/-! # Both physical cusp conjugations on the compact top-row test -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground
open AxisBootstrap LiftRegularity
open private delta_eq_iterated from ThermalCrystals.Ground.TwoHoleTheoremMRawTensor

namespace TwoHoleTheoremMGaugeModel

variable {d : ℕ} {κ Z : ℝ} {ψ : PartialWaveSpace d → ℝ}

/-- Adjoint action on the scalar test before the single integration
by parts. The divergence term must accompany the drift. -/
def topZeroAdjoint (M : TwoHoleTheoremMGaugeModel d κ Z ψ) (x : PartialWaveSpace d) : ℝ :=
  -(1 / 2 : ℝ) * twoHoleTheoremM_delta ψ x -
    (∑ i, M.drift i x * twoHoleTheoremM_part i ψ x) -
    (κ ^ 2 / 2 + ∑ i, twoHoleTheoremM_part i (M.drift i) x) * ψ x

private theorem cancel_test (M : TwoHoleTheoremMGaugeModel d κ Z ψ)
    (x : PartialWaveSpace d) : Real.exp (-κ * ‖x‖) * (M.forward * ψ) x = ψ x := by
  rw [Pi.mul_apply, ← mul_assoc]
  by_cases hx : x ∈ tsupport ψ
  · rw [← M.inverse_read x hx, M.cancel hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

end TwoHoleTheoremMGaugeModel

/-- Scalarized kinetic and source observations may be different. Conjugate
the bare equation in both variables, using the three-dimensional model
at degree zero for the receiver. All four integrals are paid separately. -/
theorem topZero_gauged_product {d : ℕ} {κ Z ζ : ℝ} {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {ψ : PartialWaveSpace d → ℝ} {φ : Phys → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (ax : 0 ∉ tsupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) (ay : 0 ∉ tsupport φ)
    (X : TwoHoleTheoremMGaugeModel d κ Z ψ) (Y : TwoHoleTheoremMGaugeModel 0 ζ ζ φ)
    (O : Set (Chart d)) (inside : tsupport ψ ×ˢ tsupport φ ⊆ O)
    (b : Phys → Q →L[ℂ] ℂ) (hb : Continuous b)
    (U G : Chart d → ℂ) (V : Chart d → Q)
    (hU : MemLp U 2 volume) (hG : MemLp G 2 volume) (hV : MemLp V 2 volume)
    (u g q : Chart d → ℂ)
    (wp : WeakPoissonOn O u (fun z => (Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + g z - q z))
    (hu : u =ᵐ[volume.restrict O] fun z => twoHoleTheoremM_inverseGauge κ ζ z • U z)
    (hg : g =ᵐ[volume.restrict O] fun z => twoHoleTheoremM_inverseGauge κ ζ z • G z)
    (hq : q =ᵐ[volume.restrict O] fun z => twoHoleTheoremM_inverseGauge κ ζ z • b z.2 (V z)) :
    let f := fun z : Chart d => (X.topZeroAdjoint z.1 * φ z.2) • U z
    let r := fun z : Chart d => (ψ z.1 * φ z.2) • G z
    let t := fun z : Chart d => (ψ z.1 * Y.topZeroAdjoint z.2) • U z
    let a := fun z : Chart d => ψ z.1 • (φ z.2 • b z.2) (V z)
    Integrable f ∧ Integrable r ∧ Integrable t ∧ Integrable a ∧
      (∫ z, f z) = (∫ z, r z) - (∫ z, t z) - ∫ z, a z := by
  intro f r t a
  let χ := X.forward * ψ
  let η := Y.forward * φ
  have sx : ContDiff ℝ ∞ χ := X.smooth_forward.mul hψ
  have sy : ContDiff ℝ ∞ η := Y.smooth_forward.mul hφ
  have cx : HasCompactSupport χ := hcψ.mul_left
  have cy : HasCompactSupport η := hcφ.mul_left
  have subx : tsupport χ ⊆ tsupport ψ := tsupport_mul_subset_right
  have suby : tsupport η ⊆ tsupport φ := tsupport_mul_subset_right
  have cut : tsupport χ ×ˢ tsupport η ⊆ O := fun _ h => inside ⟨subx h.1, suby h.2⟩
  have away : 0 ∉ tsupport χ := fun h => ax (subx h)
  let L := ContinuousLinearMap.id ℂ ℂ
  have test := twoHoleTheoremM_receiver_form_weight_memLp hb ζ sy.continuous cy
  have raw := twoHoleTheoremM_raw_tensor_of_matched_weakPoisson κ Z ζ χ η sx cx away sy cy
    O cut L b test U G V hU hG hV u g q wp hu hg hq
  have eq := twoHoleTheoremM_raw_tensor_normalize κ Z ζ χ η sx cx away sy cy
    O cut L b test U G V hU hG hV u g q hu hg hq raw
  have mx : twoHoleTheoremM_bare_mass_test κ χ = ψ := funext X.cancel_test
  have my : twoHoleReceiverSourceTest ζ η = φ := funext Y.cancel_test
  have kx : twoHoleTheoremM_bare_kinetic_test κ Z χ = X.topZeroAdjoint :=
    funext (X.kinetic_coefficient hψ ax)
  have ky : twoHoleReceiverKineticTest ζ η = Y.topZeroAdjoint := by
    funext y
    rw [twoHoleReceiverKineticTest, ← delta_eq_iterated sy]
    exact Y.kinetic_coefficient hφ ay y
  have i₀ := twoHoleTheoremM_bare_mass_test_memLp κ χ sx.continuous cx
  have i₂ := twoHoleTheoremM_bare_kinetic_test_memLp κ Z χ sx cx away
  have j₀ := twoHoleReceiverSourceTest_memLp ζ η sy.continuous cy
  have j₂ := twoHoleReceiverKineticTest_memLp ζ η sy cy
  simp only [mx, my, kx, ky] at i₀ i₂ j₀ j₂ test eq
  exact ⟨twoHoleTheoremM_receiver_scalar_tensor_integrable _ i₂ _ j₀ L U hU,
    twoHoleTheoremM_receiver_scalar_tensor_integrable _ i₀ _ j₀ L G hG,
    twoHoleTheoremM_receiver_scalar_tensor_integrable _ i₀ _ j₂ L U hU,
    twoHoleTheoremM_receiver_tensor_integrable _ i₀ _ test V hV, eq⟩

namespace GroundCell
open PhysicalBoundary Transport
open private m3_physical_source_zero_shift from ThermalCrystals.Ground.TwoHoleTheoremMPhysicalSameChart

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q * l ^ 3 - 2)
local notation "K" => ColumnSpace' S n

end GroundCell
end ThermalCrystals.Ground

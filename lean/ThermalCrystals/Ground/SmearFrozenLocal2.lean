import ThermalCrystals.Ground.SmearDomainLocal
import ThermalCrystals.Ground.TwoHoleFormPolarization

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private column_diag from ThermalCrystals.Ground.TwoHoleFormPolarization

private theorem smear_cap_on_core {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) {f q m : X → ℝ} {D W : ℝ} (hD : 0 ≤ D)
    (core : ∀ x ∈ s, m x = 1)
    (cmp : ∀ᵐ x ∂μ, m x ≠ 0 → 0 ≤ q x ∧ f x ≤ D * q x)
    (hi : Integrable (fun x => m x ^ 2 * q x) μ)
    (cap : (∫ x, m x ^ 2 * q x ∂μ) ≤ W) :
    (∫⁻ x in s, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (D * W) := by
  have pos : 0 ≤ᵐ[μ] fun x => m x ^ 2 * q x := by
    filter_upwards [cmp] with x hx
    by_cases hz : m x = 0
    · simp [hz]
    exact mul_nonneg (sq_nonneg _) (hx hz).1
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left cap hD))
  rw [ENNReal.ofReal_mul hD, ofReal_integral_eq_lintegral_ofReal hi pos,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral s _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae cmp] with x hx h
  have one := core x hx
  have nz : m x ≠ 0 := by rw [one]; exact one_ne_zero
  simpa only [one, one_pow, one_mul, ENNReal.ofReal_mul hD] using
    (ENNReal.ofReal_le_ofReal (h nz).2)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q * l ^ 3 - 2

/-- The reference shift C' may be selected independently of the moving shift C. -/
theorem smear_frozen_cap (hn : 2 ≤ M.q * l ^ 3) (c R : Phys) {σ b a h C D W : ℝ}
    (hσ : 0 < σ) (hb : b ≤ σ/(l:ℝ)) (ha : 0 < a) (hD : 1 ≤ D)
    (hN : M.q * l ^ 3 = N + 2) (g : GreenLocalRepresentative S E.cell.green)
    (m : Phys × Phys → ℝ)
    (core : ∀ z ∈ ball (0:Phys) h ×ˢ ball (0:Phys) h, m z = 1)
    (supp : ∀ z, m z ≠ 0 → ‖z‖ ≤ a) (C' : ℝ) :
    let X := cellPoint S c
    let Y := cellPoint S R
    let V := fun z => E.twoHolePhysicalSmoothMask c R σ (E.twoHoleChartColumn hn c R z)
    let Q := fun (w : ColumnSpace' S N) (z : Phys × Phys) =>
      E.twoHoleRegularForm hN g X Y (twoHoleSiteCharge M l hl X)
        (twoHoleSiteCharge M l hl Y) z.1 z.2 w + C*‖w‖^2
    (∀ w, TwoHoleFormDomain X Y b w → ∀ z z' : Phys × Phys, ‖z‖ ≤ a → ‖z'‖ ≤ a →
      ‖w‖^2 ≤ Q w z ∧ Q w z ≤ D * Q w z') →
    Integrable (fun z => m z ^ 2 * Q (V z) z) volume →
    (∫ z, m z ^ 2 * Q (V z) z) ≤ W →
    (∫⁻ z in ball (0:Phys) h ×ˢ ball (0:Phys) h,
      ENNReal.ofReal (E.twoHoleShiftedFormPair hN g X Y C' 0 0 (V z) (V z)).re) ≤
      ENNReal.ofReal ((D + max (C'-C) 0) * W) := by
  intro X Y V Q cmp hi cap
  refine smear_cap_on_core (measurableSet_ball.prod measurableSet_ball)
    (show 0 ≤ D + max (C'-C) 0 from add_nonneg (zero_le_one.trans hD) (le_max_right ..))
    core ?_ hi cap
  filter_upwards [E.smear_column_domain hn c R hσ hb] with z dom hz
  have zero : ‖(0:Phys × Phys)‖ ≤ a := by simpa using ha.le
  have lo := (cmp (V z) dom z 0 (supp z hz) zero).1
  have up := (cmp (V z) dom 0 z zero (supp z hz)).2
  refine ⟨(sq_nonneg _).trans lo, ?_⟩
  have shift : (C'-C) * ‖V z‖^2 ≤ max (C'-C) 0 * Q (V z) z :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left lo (le_max_right ..))
  rw [column_diag, add_mul]
  refine le_trans (le_of_eq ?_) (add_le_add up shift)
  let t := E.twoHoleRegularForm hN g X Y (twoHoleSiteCharge M l hl X)
    (twoHoleSiteCharge M l hl Y) 0 0 (V z)
  change t + C' * ‖V z‖^2 = (t + C * ‖V z‖^2) + (C'-C) * ‖V z‖^2
  ring

end GroundCell
end ThermalCrystals.Ground

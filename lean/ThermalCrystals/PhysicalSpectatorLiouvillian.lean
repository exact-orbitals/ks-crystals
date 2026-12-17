import ThermalCrystals.SpectatorAdjointTail
import ThermalCrystals.CanonicalGibbsWeights
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! # The positive energy-transfer cutoff of the canonical Liouvillian

In the complete canonical energy basis a Hilbert–Schmidt column has one index for
the output and one for the input. The commutator multiplies each entry by their
energy difference. The cutoff below keeps only transfers *strictly above* the
specified threshold, leaving equality in the low-transfer detailed-balance sum.
-/

noncomputable section
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals
namespace PhysicalSpectator

variable {ι : Type*}

/-- Hilbert–Schmidt coefficients in the canonical energy basis. -/
abbrev EnergyColumns (ι : Type*) := lp (fun _ : ι × ι => ℂ) 2

/-- The real energy of a matrix entry, in output/input order. -/
def transferEnergy (E : ι → ℝ) (a : ι × ι) : ℝ := E a.1 - E a.2

private def weighted (E : ι → ℝ) (X : EnergyColumns ι) (a : ι × ι) : ℂ :=
  (transferEnergy E a : ℂ) * X a

/-- The maximal domain of the commutator in energy coordinates. -/
def liouvillianDomain (E : ι → ℝ) : Submodule ℂ (EnergyColumns ι) where
  carrier := {X | Memℓp (weighted E X) 2}
  zero_mem' := by
    change Memℓp (weighted E 0) 2
    have h : weighted E 0 = 0 := by funext a; simp [weighted]
    rw [h]
    exact zero_memℓp
  add_mem' := by
    intro X Y hX hY
    change Memℓp (weighted E X) 2 at hX
    change Memℓp (weighted E Y) 2 at hY
    change Memℓp (weighted E (X + Y)) 2
    convert! (show Memℓp ((weighted E X) + (weighted E Y)) 2 from hX.add hY) using 1
    funext a
    simp [weighted, mul_add]
  smul_mem' := by
    intro c X hX
    change Memℓp (weighted E X) 2 at hX
    change Memℓp (weighted E (c • X)) 2
    convert! (show Memℓp (c • weighted E X) 2 from hX.const_smul c) using 1
    funext a
    simp [weighted, smul_eq_mul, mul_left_comm]

/-- The energy-coordinate realization of `H X - X H`. -/
def physicalLiouvillian (E : ι → ℝ) : liouvillianDomain E →ₗ[ℂ] EnergyColumns ι where
  toFun X := ⟨weighted E X.val, X.property⟩
  map_add' X Y := by
    apply lp.ext
    funext a
    change (transferEnergy E a : ℂ) * (X.val a + Y.val a) = _
    exact mul_add _ _ _
  map_smul' c X := by
    apply lp.ext
    funext a
    change (transferEnergy E a : ℂ) * (c * X.val a) = c * ((transferEnergy E a : ℂ) * X.val a)
    ring

@[simp] theorem physicalLiouvillian_entry (E : ι → ℝ) (X : liouvillianDomain E) (a : ι × ι) :
    physicalLiouvillian E X a = (transferEnergy E a : ℂ) * X.val a := rfl

theorem physicalLiouvillian_symmetric (E : ι → ℝ) (X Y : liouvillianDomain E) :
    inner ℂ (physicalLiouvillian E X) Y.val = inner ℂ X.val (physicalLiouvillian E Y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro a
  simp only [physicalLiouvillian_entry, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Cut out the high-transfer part of a thermal column with the sharp threshold. -/
def highTransfer (E : ι → ℝ) (R : ℝ) : EnergyColumns ι →L[ℂ] EnergyColumns ι :=
  let P (a : ι × ι) : ℂ →L[ℂ] ℂ := if R < transferEnergy E a then .id ℂ ℂ else 0
  lp.mapCLM 2 P zero_le_one (by intro a; dsimp [P]; split <;> simp)

@[simp] theorem highTransfer_entry (E : ι → ℝ) (R : ℝ) (X : EnergyColumns ι) (a : ι × ι) :
    highTransfer E R X a = if R < transferEnergy E a then X a else 0 := by
  by_cases h : R < transferEnergy E a <;> simp [highTransfer, h]

theorem highTransfer_mem (E : ι → ℝ) (R : ℝ) (X : liouvillianDomain E) :
    highTransfer E R X.val ∈ liouvillianDomain E := by
  apply (show Memℓp (weighted E X.val) 2 from X.property).mono'
  intro a
  by_cases h : R < transferEnergy E a
  · simp [weighted, h]
  · simp [weighted, h]
    positivity

theorem highTransfer_norm_le (E : ι → ℝ) (R : ℝ) (X : EnergyColumns ι) :
    ‖highTransfer E R X‖ ≤ ‖X‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro a
  by_cases h : R < transferEnergy E a <;> simp [h]

/-- The four cutoff properties in `SpectatorTailCutoff` hold for the actual
energy differences of any canonical spectral resolution, uniformly in dimension. -/
theorem canonical_highTransfer_cutoff [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) {R : ℝ} (hR : 0 < R) :
    SpectatorTailCutoff (liouvillianDomain G.energy) (physicalLiouvillian G.energy)
      (highTransfer G.energy R) R := by
  let E := G.energy
  have comm (X : liouvillianDomain E) :
      physicalLiouvillian E ⟨highTransfer E R X.val, highTransfer_mem E R X⟩ =
        highTransfer E R (physicalLiouvillian E X) := by
    apply lp.ext
    funext a
    by_cases h : R < transferEnergy E a <;> simp [h]
  refine ⟨highTransfer_mem E R, comm, ?_, fun X => ?_⟩
  swap
  · rw [comm]
    exact highTransfer_norm_le _ _ _
  intro X
  apply (le_div_iff₀ hR).2
  have scale : ‖R • highTransfer E R X.val‖ = ‖highTransfer E R X.val‖ * R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
  rw [← scale]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro a
  change ‖R • (highTransfer E R X.val a)‖ ≤ ‖physicalLiouvillian E X a‖
  by_cases h : R < transferEnergy E a
  · simp only [highTransfer_entry, ite_eq_left h, physicalLiouvillian_entry, norm_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, abs_of_pos (hR.trans h)]
    exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
  · simp [h]
    positivity

end PhysicalSpectator
end ThermalCrystals

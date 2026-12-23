module

public import ThermalCrystals.SpectralCutoffSplit
public import ThermalCrystals.CanonicalGibbsWeights
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# The commutator with the Hamiltonian and transitions of high energy

In the eigenbasis of the Hamiltonian a Hilbert–Schmidt operator is a square-summable matrix, and
the commutator multiplies each entry by the energy difference. The transitions that raise the
energy by more than a threshold define a contraction that commutes with the commutator. -/

@[expose] public noncomputable section
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals
namespace Spectator

variable {ι : Type*}

/-- Square-summable matrices in the energy basis. The first index is the final state, the second
the initial state. -/
abbrev EnergyColumns (ι : Type*) := lp (fun _ : ι × ι => ℂ) 2

/-- The energy difference of a matrix entry. -/
def transferEnergy (E : ι → ℝ) (a : ι × ι) : ℝ := E a.1 - E a.2

/-- A matrix with its entries multiplied by the energy differences. -/
def energyWeighted (E : ι → ℝ) (X : EnergyColumns ι) (a : ι × ι) : ℂ :=
  (transferEnergy E a : ℂ) * X a

/-- The domain of the commutator with the Hamiltonian. -/
def liouvillianDomain (E : ι → ℝ) : Submodule ℂ (EnergyColumns ι) where
  carrier := {X | Memℓp (energyWeighted E X) 2}
  zero_mem' := by
    change Memℓp (energyWeighted E 0) 2
    have h : energyWeighted E 0 = 0 := by funext a; simp [energyWeighted]
    rw [h]
    exact zero_memℓp
  add_mem' := by
    intro X Y hX hY
    change Memℓp (energyWeighted E X) 2 at hX
    change Memℓp (energyWeighted E Y) 2 at hY
    change Memℓp (energyWeighted E (X + Y)) 2
    convert! (show Memℓp ((energyWeighted E X) + (energyWeighted E Y)) 2 from hX.add hY) using 1
    funext a
    simp [energyWeighted, mul_add]
  smul_mem' := by
    intro c X hX
    change Memℓp (energyWeighted E X) 2 at hX
    change Memℓp (energyWeighted E (c • X)) 2
    convert! (show Memℓp (c • energyWeighted E X) 2 from hX.const_smul c) using 1
    funext a
    simp [energyWeighted, smul_eq_mul, mul_left_comm]

/-- The commutator `H X - X H` in the energy basis. -/
def liouvillian (E : ι → ℝ) : liouvillianDomain E →ₗ[ℂ] EnergyColumns ι where
  toFun X := ⟨energyWeighted E X.val, X.property⟩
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

@[simp] theorem liouvillian_entry (E : ι → ℝ) (X : liouvillianDomain E) (a : ι × ι) :
    liouvillian E X a = (transferEnergy E a : ℂ) * X.val a := rfl

theorem liouvillian_symmetric (E : ι → ℝ) (X Y : liouvillianDomain E) :
    inner ℂ (liouvillian E X) Y.val = inner ℂ X.val (liouvillian E Y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro a
  simp only [liouvillian_entry, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The part of a matrix with energy difference above `R`. -/
def highTransfer (E : ι → ℝ) (R : ℝ) : EnergyColumns ι →L[ℂ] EnergyColumns ι :=
  let P (a : ι × ι) : ℂ →L[ℂ] ℂ := if R < transferEnergy E a then .id ℂ ℂ else 0
  lp.mapCLM 2 P zero_le_one (by intro a; dsimp [P]; split <;> simp)

@[simp] theorem highTransfer_entry (E : ι → ℝ) (R : ℝ) (X : EnergyColumns ι) (a : ι × ι) :
    highTransfer E R X a = if R < transferEnergy E a then X a else 0 := by
  by_cases h : R < transferEnergy E a <;> simp [highTransfer, h]

theorem highTransfer_mem (E : ι → ℝ) (R : ℝ) (X : liouvillianDomain E) :
    highTransfer E R X.val ∈ liouvillianDomain E := by
  apply (show Memℓp (energyWeighted E X.val) 2 from X.property).mono'
  intro a
  by_cases h : R < transferEnergy E a
  · simp [energyWeighted, h]
  · simp [energyWeighted, h]
    positivity

theorem highTransfer_norm_le (E : ι → ℝ) (R : ℝ) (X : EnergyColumns ι) :
    ‖highTransfer E R X‖ ≤ ‖X‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro a
  by_cases h : R < transferEnergy E a <;> simp [h]

/-- The part above the threshold `R > 0` has the properties in `SpectatorTailCutoff`. -/
theorem canonical_highTransfer_cutoff [Countable ι] [Nonempty ι] (G : CanonicalGibbsData ι) {R : ℝ} (hR : 0 < R) :
    SpectatorTailCutoff (liouvillianDomain G.energy) (liouvillian G.energy)
      (highTransfer G.energy R) R := by
  let E := G.energy
  have comm (X : liouvillianDomain E) :
      liouvillian E ⟨highTransfer E R X.val, highTransfer_mem E R X⟩ =
        highTransfer E R (liouvillian E X) := by
    apply lp.ext
    funext a
    by_cases h : R < transferEnergy E a <;> simp [h]
  refine ⟨highTransfer_mem E R, ?_, fun X => ?_⟩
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
  change ‖R • (highTransfer E R X.val a)‖ ≤ ‖liouvillian E X a‖
  by_cases h : R < transferEnergy E a
  · simp only [highTransfer_entry, ite_eq_left h, liouvillian_entry, norm_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, abs_of_pos (hR.trans h)]
    exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
  · simp [h]
    positivity

end Spectator
end ThermalCrystals

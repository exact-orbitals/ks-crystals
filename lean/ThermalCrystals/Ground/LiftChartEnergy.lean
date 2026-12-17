import ThermalCrystals.Ground.LiftChartCutoff

/-! # Compact cutoff of a mixed-domain vector, including its transverse form -/

noncomputable section
open MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def rowsOf (t : Column n F) (g : Fin n → Column n H) : EnergyRows n F H :=
  WithLp.toLp 2 (t,WithLp.toLp 2 (fun i => (Real.sqrt 2)⁻¹ • g i))

private theorem gradient_rowsOf (t : Column n F) (g : Fin n → Column n H) (i : Fin n) :
    gradientRow i (rowsOf t g) = g i := by
  change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • g i) = _
  rw [smul_smul,mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0),one_smul]

/-- Form a mixed-domain vector from the actual transverse vector and the weak
derivatives of its physical image, with the original one-half kinetic normalization. -/
def energyOf (I : F →L[ℝ] H) (t : Column n F) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume t) (fun j => g j)) : energyGraph n I :=
  ⟨rowsOf t g,(mem_energyGraph_iff I _).mpr (by
    change HasHilbertWeakGradientN (I.compLpL 2 volume t) (fun j => gradientRow j (rowsOf t g))
    simpa only [gradient_rowsOf] using weak)⟩

/-- A compact tag cutoff also multiplies the transverse form column in its own norm. -/
def cutEnergy (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) : energyGraph n I :=
  energyOf I (cutColumn χ (energyTransverse I w))
    (fun j => cutColumn (cutDeriv j χ) (energyValue I w) + cutColumn χ (energyGradient I j w)) (by
      rw [cutColumn_compLp]
      exact cutColumn_gradient χ _ _ (energyValue_gradient I w))

theorem cutEnergy_transverse (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) :
    energyTransverse I (cutEnergy I χ w) = cutColumn χ (energyTransverse I w) := rfl

theorem cutEnergy_value (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) :
    energyValue I (cutEnergy I χ w) = cutColumn χ (energyValue I w) :=
  cutColumn_compLp I χ (energyTransverse I w)

theorem cutEnergy_gradient (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) (i : Fin n) :
    energyGradient I i (cutEnergy I χ w) =
      cutColumn (cutDeriv i χ) (energyValue I w) + cutColumn χ (energyGradient I i w) :=
  gradient_rowsOf _ _ i

private theorem energy_norm_rows (I : F →L[ℝ] H) (z : energyGraph n I) :
    ‖z‖ ≤ ‖energyTransverse I z‖ + ∑ i, ‖energyGradient I i z‖ := by
  have e := energy_inner I z z
  simp only [real_inner_self_eq_norm_sq] at e
  have sumsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun j => ‖energyGradient I j z‖) (fun _ _ => norm_nonneg _)
  have pos : 0 ≤ ∑ j, ‖energyGradient I j z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have possq : 0 ≤ ∑ j, ‖energyGradient I j z‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [e,sumsq,possq,norm_nonneg z,add_nonneg (norm_nonneg (energyTransverse I z)) pos,
    mul_nonneg (norm_nonneg (energyTransverse I z)) pos]

/-- Every term on the right comes from the preceding energy level. The constants are
supremum norms of the fixed chart and its first derivatives. -/
theorem cutEnergy_norm (I : F →L[ℝ] H) (χ : Cutoff n) (w : energyGraph n I) :
    ‖cutEnergy I χ w‖ ≤ ‖(χ : Space n →ᵇ ℝ)‖ * ‖energyTransverse I w‖ +
      ∑ j, (‖(cutDeriv j χ : Space n →ᵇ ℝ)‖ * ‖energyValue I w‖ +
        ‖(χ : Space n →ᵇ ℝ)‖ * ‖energyGradient I j w‖) := by
  apply (energy_norm_rows I _).trans
  rw [cutEnergy_transverse]
  refine add_le_add (cutColumn_norm χ _) (Finset.sum_le_sum fun j _ => ?_)
  rw [cutEnergy_gradient]
  exact (norm_add_le _ _).trans (add_le_add (cutColumn_norm _ _) (cutColumn_norm _ _))

end ThermalCrystals.Ground.LiftRegularity

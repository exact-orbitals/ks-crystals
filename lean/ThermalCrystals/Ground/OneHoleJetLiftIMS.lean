module

public import ThermalCrystals.Ground.LiftInteriorSquaredMask
public import ThermalCrystals.Ground.LiftEnergyTests

/-! The first two energy estimates for the one-hole Coulomb equation with an ambient forcing column.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace H] in
private theorem cut_diagonal_pair (χ η : Cutoff n) (u g : Column n H) :
    inner ℝ (cutColumn η u + cutColumn χ g) (cutColumn η u + cutColumn χ g) =
      inner ℝ g (cutColumn η (cutColumn χ u) +
        cutColumn χ (cutColumn η u + cutColumn χ g)) + ‖cutColumn η u‖ ^ 2 := by
  have swap : cutColumn η (cutColumn χ u) = cutColumn χ (cutColumn η u) := by
    apply Lp.ext
    filter_upwards [cutColumn_ae η (cutColumn χ u), cutColumn_ae χ (cutColumn η u),
      cutColumn_ae χ u, cutColumn_ae η u] with x a b c d
    rw [a,b,c,d,smul_comm]
  rw [swap, inner_add_right g, ← cutColumn_symmetric χ g, ← cutColumn_symmetric χ g]
  simp only [inner_add_left, inner_add_right]
  simp only [real_inner_self_eq_norm_sq]
  rw [real_inner_comm (cutColumn η u) (cutColumn χ g)]
  ring

omit [CompleteSpace F] in
theorem cut_mask_pair (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (χ : Cutoff n) (w : energyGraph n I) :
    let B : energyGraph n I → energyGraph n I := transverseMask I A K compat
    let t := cutEnergy I χ w
    inner ℝ t (B (B t)) = inner ℝ w (B (B (cutEnergy I χ t))) +
      (1/2 : ℝ) * ∑ j, ‖cutColumn (cutDeriv j χ) (K.compLpL 2 volume (energyValue I w))‖ ^ 2 := by
  intro B t
  have trans : inner ℝ (energyTransverse I t) (energyTransverse I (B (B t))) =
      inner ℝ (energyTransverse I w) (energyTransverse I (B (B (cutEnergy I χ t)))) := by
    simp only [B, t, transverseMask_transverse, cutEnergy_transverse, cutColumn_compLp]
    rw [cutColumn_symmetric]
  have twice (u v : energyGraph n I) (j : Fin n) :
      inner ℝ (energyGradient I j u) (energyGradient I j (B (B v))) =
        inner ℝ (energyGradient I j (B u)) (energyGradient I j (B v)) := by
    simp only [B, transverseMask_gradient]
    exact (symmetric_column_pair K sym _ _).symm
  have kin (j : Fin n) :
      inner ℝ (energyGradient I j t) (energyGradient I j (B (B t))) =
        inner ℝ (energyGradient I j w) (energyGradient I j (B (B (cutEnergy I χ t)))) +
          ‖cutColumn (cutDeriv j χ) (K.compLpL 2 volume (energyValue I w))‖ ^ 2 := by
    rw [twice, twice]
    simp only [B, t, transverseMask_cutEnergy, cutEnergy_gradient, cutEnergy_value,
      transverseMask_value]
    exact cut_diagonal_pair χ (cutDeriv j χ) _ _
  rw [energy_inner, energy_inner, trans]
  simp_rw [kin]
  rw [Finset.sum_add_distrib]
  ring

end ThermalCrystals.Ground.LiftRegularity

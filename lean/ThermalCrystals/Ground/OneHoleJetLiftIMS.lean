import ThermalCrystals.Ground.LiftAdmissibleFirstGain
import ThermalCrystals.Ground.LiftEnergyTests

/-! # The first two energy estimates when the entire source is ambient

The one-hole row places the shift, the displacement and the pole in the
ambient column. The spectator Hilbert space already realizes the frozen
form, so there is no additional form-dual forcing to differentiate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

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

private theorem cut_mask_pair (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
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

/-- Base energy with the actual weighted source and spectator IMS loss.
The chart commutator at this level is exactly half the squared cutoff
gradient times the masked mass, with no derivative of the unknown. -/
theorem oneHole_lift_base_energy (I : F →L[ℝ] H) (D : F → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] Y) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖E (I v)‖ ^ 2)
    (range : ∀ f, D (A (A f))) (χ : Cutoff n) (inside : tsupport (⇑χ) ⊆ U) :
    ‖cutEnergy I χ (transverseMask I A K compat w)‖ ^ 2 ≤
      ‖cutColumn χ (K.compLpL 2 volume G)‖ *
        ‖cutColumn χ (K.compLpL 2 volume (energyValue I w))‖ +
      (1/2 : ℝ) * (∑ j, ‖cutColumn (cutDeriv j χ) (K.compLpL 2 volume (energyValue I w))‖ ^ 2) +
      ‖cutColumn χ (E.compLpL 2 volume (energyValue I w))‖ ^ 2 := by
  let t := cutEnergy I χ w
  have eqn := squared_mask_equation_of_admissible I A K compat D range w G 0 U base
    (cutEnergy I χ t) (cutEnergy_interior I U χ inside t)
  simp only [EnergyEquationAt, inner_zero_left, add_zero, transverseMask_value] at eqn
  rw [← symmetric_column_pair K sym] at eqn
  simp only [t, cutEnergy_value, cutColumn_compLp] at eqn
  rw [← cutColumn_symmetric] at eqn
  have sq := squared_mask_energy I A K E compat sym ims (cutEnergy I χ w)
  rw [cut_mask_pair I A K compat sym χ w, eqn, transverseMask_cutEnergy,
    cutEnergy_value, cutColumn_compLp] at sq
  exact sq.trans (add_le_add (add_le_add (real_inner_le_norm _ _) le_rfl) le_rfl)

private theorem oneHole_zero_flux (A : F →L[ℝ] F) (χ : Cutoff n) :
    HasHilbertWeakGradientN (cutColumn χ
      (weightedFlux A (ContinuousLinearMap.id ℝ F) (0 : Column n F)))
      (fun _ => ⇑(0 : Column n F)) := by
  have zero : cutColumn χ (0 : Column n F) = 0 := by
    apply Lp.ext
    filter_upwards [cutColumn_ae χ (0 : Column n F), Lp.coeFn_zero F 2 volume] with x hx hz
    rw [hx,hz]
    simp
  simp only [weightedFlux, map_zero, zero]
  apply (weakGradient_iff_tests (0 : Column n F) (fun _ => 0)).mpr
  intro φ hd hc v
  simp

/-- First differentiated energy on the same row. The regular forcing is
only needed at order zero. There is no derivative of a spectator flux. -/
theorem oneHole_lift_first_energy (I : F →L[ℝ] H) (D : F → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] Y) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖ ^ 2 ≤ inner ℝ v (A (A v)) + ‖E (I v)‖ ^ 2)
    (range : ∀ f, D (A (A f))) (χ : Cutoff n) (inside : tsupport (⇑χ) ⊆ U) (i : Fin n) :
    ∃ z : energyGraph n I,
      energyValue I z = cutColumn χ (K.compLpL 2 volume (energyGradient I i w)) ∧
      ‖z‖ ≤ Real.sqrt 2 * (‖cutColumn χ (K.compLpL 2 volume G)‖ +
        ‖chartError I χ (transverseMask I A K compat w)‖) +
        (‖cutColumn (cutDeriv i χ) (E.compLpL 2 volume (energyValue I w))‖ +
         ‖cutColumn χ (E.compLpL 2 volume (energyGradient I i w))‖) +
        ‖cutEnergy I (cutDeriv i χ) (transverseMask I A K compat w)‖ := by
  simpa only [norm_zero, add_zero] using
    first_gain_from_supported_equation I D w G 0 U base A K E compat sym ims range χ inside
      (fun _ => 0) (oneHole_zero_flux A χ) i

end ThermalCrystals.Ground.LiftRegularity

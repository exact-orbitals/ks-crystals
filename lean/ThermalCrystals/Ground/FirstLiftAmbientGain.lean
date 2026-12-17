import ThermalCrystals.Ground.LiftInteriorSquaredMask

/-! # Cartesian gain from the signed remainder on the squared test space -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private twice_range from ThermalCrystals.Ground.LiftPhysicalMaskedEnergy

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Read the signed form remainder as an ambient source on exactly the
squared tests. No equality on the whole transverse form space is required. -/
theorem firstLift_signed_pair (I : F →L[ℝ] H) (hinj : Function.Injective I)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (S : Column n F) (G : Column n H) (U : Set (Space n))
    (rep : ∀ᵐ x ∂volume, x ∈ U → ∀ f : F,
      inner ℝ (S x) (A (A f)) = inner ℝ (G x) (I (A (A f))))
    (v : energyGraph n I) (test : InteriorEnergyTest I U v) :
    let θ := transverseMask I A K compat (transverseMask I A K compat v)
    inner ℝ S (energyTransverse I θ) = inner ℝ G (energyValue I θ) := by
  intro θ
  have hθ : InteriorEnergyTest I U θ :=
    transverseMask_interior I A K compat (transverseMask_interior I A K compat test)
  obtain ⟨C, _, sub, off⟩ := hθ
  have ev : ∀ᵐ x ∂volume, energyValue I θ x = I (energyTransverse I θ x) :=
    I.coeFn_compLpL (energyTransverse I θ)
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ev, off, rep, twice_range I A K compat v] with x hx ho hr hA
  by_cases inside : x ∈ U
  · obtain ⟨f,hf⟩ := hA
    change A (A f) = energyTransverse I θ x at hf
    rw [hx, ← hf]
    exact hr inside f
  · have zero := ho (fun h => inside (sub h))
    have zeroF : energyTransverse I θ x = 0 := hinj (hx.symm.trans (zero.trans (map_zero I).symm))
    rw [zeroF, zero, inner_zero_right, inner_zero_right]

private theorem firstLift_zero_flux (χ : Cutoff n) (A : F →L[ℝ] F) :
    HasHilbertWeakGradientN
      (cutColumn χ (weightedFlux A (ContinuousLinearMap.id ℝ F) (0 : Column n F)))
      (fun _ => (0 : Column n F)) := by
  have z : cutColumn χ (0 : Column n F) = 0 :=
    norm_eq_zero.mp (le_antisymm ((cutColumn_norm χ (0 : Column n F)).trans (by simp)) (norm_nonneg _))
  rw [weightedFlux, map_zero, map_zero, z]
  exact (weakGradient_iff_tests (0 : Column n F) (fun _ => 0)).mpr (by intros; simp)

/-- One Cartesian derivative in the full graph. The zeroth receiver row
uses only the ambient source on squared tests. The right hand side charges
the actual once-masked source and the preceding IMS and cutoff rows. -/
theorem firstLift_ambient_gain (I : F →L[ℝ] H) (hinj : Function.Injective I)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] Y)
    (compat : I.comp A = K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖E (I f)‖^2)
    (w : energyGraph n I) (P : Column n H) (S : Column n F) (G : Column n H)
    (U : Set (Space n))
    (law : ∀ v : energyGraph n I, InteriorEnergyTest I U v →
      EnergyEquationAt I w (transverseMask I A K compat (transverseMask I A K compat v)) P S)
    (rep : ∀ᵐ x ∂volume, x ∈ U → ∀ f : F,
      inner ℝ (S x) (A (A f)) = inner ℝ (G x) (I (A (A f))))
    (χ : Cutoff n) (inside : tsupport χ ⊆ U) (i : Fin n) :
    ∃ z : energyGraph n I, energyValue I z = cutColumn χ (K.compLpL 2 volume (energyGradient I i w)) ∧
      ‖z‖ ≤ Real.sqrt 2 * (‖cutColumn χ (K.compLpL 2 volume (P + G))‖ +
        ‖chartError I χ (transverseMask I A K compat w)‖) +
        (‖cutColumn (cutDeriv i χ) (E.compLpL 2 volume (energyValue I w))‖ +
          ‖cutColumn χ (E.compLpL 2 volume (energyGradient I i w))‖) +
        ‖cutEnergy I (cutDeriv i χ) (transverseMask I A K compat w)‖ := by
  have tested (v : energyGraph n I) :
      let θ := transverseMask I A K compat (transverseMask I A K compat v)
      inner ℝ w (cutEnergy I χ θ) = inner ℝ (P + G) (energyValue I (cutEnergy I χ θ)) +
        inner ℝ (0 : Column n F)
          ((ContinuousLinearMap.id ℝ F).compLpL 2 volume (energyTransverse I (cutEnergy I χ θ))) := by
    intro θ
    have ht := cutEnergy_interior I U χ inside v
    have eqn := law _ ht
    have read := firstLift_signed_pair I hinj A K compat S G U rep _ ht
    dsimp only at read
    unfold EnergyEquationAt at eqn
    rw [read, ← inner_add_left] at eqn
    simpa only [θ, transverseMask_cutEnergy, inner_zero_left, add_zero] using eqn
  obtain ⟨z, val, bd⟩ := localized_successor_on_squared_mask I (ContinuousLinearMap.id ℝ F)
    A K E compat sym ims χ w (P + G) 0 (fun _ => 0) (firstLift_zero_flux χ A) tested i
  exact ⟨z, val, by simpa only [norm_zero, add_zero] using bd⟩

end ThermalCrystals.Ground.LiftRegularity

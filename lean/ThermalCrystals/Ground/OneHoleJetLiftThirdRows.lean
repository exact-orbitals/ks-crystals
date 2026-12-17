import ThermalCrystals.Ground.OneHoleJetLiftThird

/-! # Third graph representatives of a cut and masked solution -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Graph representatives in the order consumed by physicalEnergyJet. -/
def OneHoleEnergyRows (s : ℕ) (I : F →L[ℝ] H) (K : H →L[ℝ] H)
    (w : energyGraph n I) (φ : Cutoff n) (B : ℝ) : Prop :=
  ∃ u : List (Fin n) → energyGraph n I,
    energyValue I (u []) = cutColumn φ (K.compLpL 2 volume (energyValue I w)) ∧
    (∀ a, a.length < s → ∀ i, energyValue I (u (i::a)) = energyGradient I i (u a)) ∧
    ∀ a, a.length ≤ s → ‖u a‖ ≤ B

private theorem first_of_value (I : F →L[ℝ] H) (L : H →L[ℝ] H) (w b : energyGraph n I)
    (φ : Cutoff n) (read : energyValue I b = cutColumn φ (L.compLpL 2 volume (energyValue I w)))
    (i : Fin n) :
    energyGradient I i b = L.compLpL 2 volume (energyGradient I i (cutEnergy I φ w)) := by
  have eq : energyValue I b = L.compLpL 2 volume (energyValue I (cutEnergy I φ w)) := by
    rw [cutEnergy_value,cutColumn_compLp]
    exact read
  have t := difference_tendsto _ _ (energyValue_gradient I b) i
  rw [eq] at t
  have d := weakGradient_fiber L _ _ (energyValue_gradient I (cutEnergy I φ w))
  exact tendsto_nhds_unique t (difference_tendsto _ _ d i)

/-- Two mixed rows at both weights and the Hessian of the localized
forcing suffice. The IMS error uses the full second graph at weight J. -/
theorem oneHole_third_of_hessian (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D (A (A f))) (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U)
    {B Y T : ℝ} (target : OneHoleMixedRows I K w φ B) (err : OneHoleMixedRows I J w φ Y)
    (paid : OneHoleHessian (K.compLpL 2 volume (cutColumn φ G - chartError I φ w)) T) :
    OneHoleEnergyRows 3 I K w φ (max B (Real.sqrt 2 * T + Real.sqrt C * (Real.sqrt 2 * Y))) := by
  obtain ⟨b,v,z,ev,hb,read,hv,dz,hz⟩ := target
  obtain ⟨c,u,y,ec,_,er,_,dy,hy⟩ := err
  let W := cutEnergy I φ w
  let P := cutColumn φ G - chartError I φ w
  have step (i j k : Fin n) : ∃ r : energyGraph n I,
      energyValue I r = energyGradient I k (z i j) ∧
      ‖r‖ ≤ Real.sqrt 2 * T + Real.sqrt C * (Real.sqrt 2 * Y) := by
    obtain ⟨r,dr,hr⟩ := oneHole_lift_third_graph I inj A K J compat C sym ims W P paid
      i (v i) (u i) (z i) (y i) ((read i).trans (first_of_value I K w b φ ev i))
      ((er i).trans (first_of_value I J w c φ ec i)) (dz i) (dy i)
      (oneHole_lift_difference_law I A K compat D range w G U base φ inside) j k
    exact ⟨r,dr,hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hy i j) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))⟩
  choose r dr hr using step
  let family : List (Fin n) → energyGraph n I
    | [] => b
    | [i] => v i
    | [j,i] => z i j
    | k::j::i::_ => r i j k
  refine ⟨family,ev,?_,?_⟩
  · intro a ha k
    cases a with
    | nil => exact read k
    | cons j a =>
      cases a with
      | nil => exact dz j k
      | cons i a =>
        cases a with
        | nil => exact dr i j k
        | cons l a =>
          simp only [List.length_cons] at ha
          omega
  · intro a _
    cases a with
    | nil => exact hb.trans (le_max_left _ _)
    | cons k a =>
      cases a with
      | nil => exact (hv k).trans (le_max_left _ _)
      | cons j a =>
        cases a with
        | nil => exact (hz j k).trans (le_max_left _ _)
        | cons i a => exact (hr i j k).trans (le_max_right _ _)

end ThermalCrystals.Ground.LiftRegularity

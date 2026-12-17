import ThermalCrystals.Ground.OneHoleJetLiftCoordinate
import ThermalCrystals.Ground.OneHoleJetLiftPairCut

/-! # Physical kinetic differences with a vanishing cutoff

Differentiate the equation with a smooth cutoff, then commute both tag
derivatives and the translation through the cutoff. Every error uses
only the original tag Hessian or a lower row.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private cut_comm from ThermalCrystals.Ground.OneHoleJetLiftPairCut

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U : Set Phys} {B D T Y : ℝ}

theorem oneHole_coord_match (K : H →L[ℝ] H) (P V : Column 3 H)
    (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (P x)) (φ : Cutoff 3)
    (inside : tsupport (⇑φ) ⊆ U) : tagMaskedColumn φ K P = cutColumn φ V := by
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae φ K P,cutColumn_ae φ V,same] with x a b e
  rw [a,b]
  by_cases hx : x ∈ U
  · rw [e hx]
  · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (inside h))
    rw [hz,zero_smul,zero_smul]

private theorem match_grad (I : F →L[ℝ] H) (w : energyGraph 3 I) (K : H →L[ℝ] H)
    (V : Column 3 H) (g : Fin 3 → Column 3 H)
    (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (energyValue I w x))
    (weak : HasHilbertWeakGradientN V (fun i => g i)) (φ : Cutoff 3)
    (inside : tsupport (⇑φ) ⊆ U) (j : Fin 3) :
    tagMaskedColumn φ K (energyGradient I j w) = cutColumn φ (g j) := by
  have val (ψ : Cutoff 3) (sub : tsupport (⇑ψ) ⊆ U) :
      cutColumn ψ (K.compLpL 2 volume (energyValue I w)) = cutColumn ψ V :=
    oneHole_coord_match K _ V same ψ sub
  have a := cutColumn_gradient φ _ _ (weakGradient_fiber K _ _ (energyValue_gradient I w))
  rw [val φ inside] at a
  have eq := tendsto_nhds_unique (difference_tendsto _ _ a j)
    (difference_tendsto _ _ (cutColumn_gradient φ V g weak) j)
  rw [val (cutDeriv j φ)
    ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1:ℝ))).trans inside)] at eq
  exact add_left_cancel eq

def oneHoleCoordCost (D B C T Y : ℝ) : ℝ :=
  let Q := D*B+D*B
  Real.sqrt 2 * (Real.sqrt 2 * (T + 3*(Q + (1/2)*Q)) + Real.sqrt C * Y) +
    ((Q+Q)+Q)

/-- A compact representative of the physical row suffices. The first
derivative of the source is taken only after multiplication by φ. -/
theorem oneHole_coord_cut (I : F →L[ℝ] H) (H₀ : F → Prop)
    (w : energyGraph 3 I) (G : Column 3 H)
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, H₀ (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, H₀ (A (A f))) (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ U)
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (err : OneHoleHessian (tagMaskedColumn φ J (energyValue I w)) Y)
    (src : OneHoleGradient (tagMaskedColumn φ K G) T)
    (V : Column 3 H) (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (energyValue I w x))
    (weak : HasHilbertWeakGradientN V (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    (hv : ‖V‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B) (hp : ∀ i j, ‖p i j‖ ≤ B) (i : Fin 3) :
    OneHoleGradient (cutColumn φ (p i i)) (oneHoleCoordCost D B C T Y) := by
  let Q := D*B+D*B
  have ds (ψ : Cutoff 3) (sub : tsupport (⇑ψ) ⊆ U) (j : Fin 3) :
      tsupport (⇑(cutDeriv j ψ)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1:ℝ))).trans sub
  have first (j : Fin 3) : OneHoleGradient (cutColumn (cutDeriv j φ) (g j)) Q :=
    oneHole_gradient_cut _ (cap.2.1 j) (cap.2.2 j) _ _ (grad j) (hg j) (hp j)
  have second (j : Fin 3) :
      OneHoleGradient (cutColumn (cutDeriv j (cutDeriv j φ)) V) Q :=
    oneHole_gradient_cut _ (cap.2.2 j j) ((dcap j).2.2 j) V g weak hv hg
  have chart : OneHoleGradient (K.compLpL 2 volume (chartError I φ w))
      (3*(Q + (1/2)*Q)) := by
    simp only [chartError,map_sum,map_add,map_smul,cutColumn_compLp]
    apply oneHole_gradient_sum
    intro j
    change OneHoleGradient (tagMaskedColumn (cutDeriv j φ) K (energyGradient I j w) +
      (1/2:ℝ) • tagMaskedColumn (cutDeriv j (cutDeriv j φ)) K (energyValue I w)) _
    rw [match_grad I w K V g same weak _ (ds φ inside j) j,
      oneHole_coord_match K _ V same _ (ds _ (ds φ inside j) j)]
    exact oneHole_gradient_add (first j)
      (oneHole_gradient_smul (second j) (by norm_num : |(1/2:ℝ)| ≤ 1/2))
  let d := fun i => cutColumn (cutDeriv i φ) V + cutColumn φ (g i)
  let z := fun i j =>
    (cutColumn (cutDeriv j (cutDeriv i φ)) V + cutColumn (cutDeriv i φ) (g j)) +
    (cutColumn (cutDeriv j φ) (g i) + cutColumn φ (p i j))
  have a : HasHilbertWeakGradientN (tagMaskedColumn φ K (energyValue I w)) (fun j => d j) := by
    rw [oneHole_coord_match K _ V same _ inside]
    exact cutColumn_gradient φ V g weak
  have b (j : Fin 3) : HasHilbertWeakGradientN (d j) (fun k => z j k) :=
    gradient_add (cutColumn_gradient (cutDeriv j φ) V g weak)
      (cutColumn_gradient φ (g j) (p j) (grad j))
  have paid := oneHole_coordinate_diagonal I H₀ w G U base A K J C compat sym ims range
    φ inside err (T := T + 3*(Q + (1/2)*Q)) (by
      rw [map_sub,cutColumn_compLp]
      exact oneHole_gradient_sub src chart) d z a b i
  have h := oneHole_gradient_sub paid
    (oneHole_gradient_add (oneHole_gradient_add (second i) (first i)) (first i))
  have eq : z i i - ((cutColumn (cutDeriv i (cutDeriv i φ)) V +
      cutColumn (cutDeriv i φ) (g i)) + cutColumn (cutDeriv i φ) (g i)) =
      cutColumn φ (p i i) := by dsimp only [z]; abel
  rw [eq] at h
  exact h

/-- The translation commutator costs the unweighted Hessian, even if
the step crosses the pole or the boundary of the inner ball. -/
theorem oneHole_coord_difference (φ : Cutoff 3) (k : Fin 3)
    (cap : ∀ x, |cutDeriv k φ x| ≤ D) (u : Column 3 H)
    (hu : ‖u‖ ≤ B) (paid : OneHoleGradient (cutColumn φ u) T) (h : ℝ) :
    ‖cutColumn φ (difference (EuclideanSpace.single k 1) h u)‖ ≤ T + D*B := by
  obtain ⟨g,weak,cost⟩ := paid
  let e := EuclideanSpace.single k (1:ℝ)
  have d := (difference_norm_le _ _ weak k h).trans (cost k)
  have c : ‖difference e h (cutColumn φ u) - cutColumn φ (difference e h u)‖ ≤ D*B :=
    cut_comm φ k cap u hu h
  have a := (norm_sub_le (difference e h (cutColumn φ u))
    (difference e h (cutColumn φ u) - cutColumn φ (difference e h u))).trans (add_le_add d c)
  rwa [sub_sub_cancel] at a

end ThermalCrystals.Ground.LiftRegularity

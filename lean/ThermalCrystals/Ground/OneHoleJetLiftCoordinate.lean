import ThermalCrystals.Ground.OneHoleJetLiftTagSecond

/-! # Weak derivative of a localized physical Hessian entry

Choose a physical cutoff that vanishes to first order at the pole.
Only its product with the forcing is differentiated. The IMS error
uses the ambient Hessian at the next count weight.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private quotient_successor scaled_lift from ThermalCrystals.Ground.OneHoleJetLiftSecond
open private recover_physical from ThermalCrystals.Ground.LiftWeightedSuccessor
open private gradient_add gradient_smul gradient_sum from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private source_sub from ThermalCrystals.Ground.OneHoleJetLiftWeakColumns

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {u v : Column 3 H} {B T : ℝ}

theorem oneHole_gradient_add (hu : OneHoleGradient u B) (hv : OneHoleGradient v T) :
    OneHoleGradient (u+v) (B+T) := by
  obtain ⟨g,w,h⟩ := hu
  obtain ⟨f,d,p⟩ := hv
  exact ⟨fun i => g i + f i,gradient_add w d,fun i =>
    (norm_add_le _ _).trans (add_le_add (h i) (p i))⟩

theorem oneHole_gradient_sub (hu : OneHoleGradient u B) (hv : OneHoleGradient v T) :
    OneHoleGradient (u-v) (B+T) := by
  obtain ⟨g,w,h⟩ := hu
  obtain ⟨f,d,p⟩ := hv
  exact ⟨fun i => g i - f i,source_sub u v g f w d,fun i =>
    (norm_sub_le _ _).trans (add_le_add (h i) (p i))⟩

theorem oneHole_gradient_smul (hu : OneHoleGradient u B) {t : ℝ} (ht : |t| ≤ T) :
    OneHoleGradient (t • u) (T*B) := by
  obtain ⟨g,w,h⟩ := hu
  refine ⟨fun i => t • g i,gradient_smul t w,fun i => ?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul ht (h i) (norm_nonneg _) ((abs_nonneg _).trans ht)

theorem oneHole_gradient_sum (f : Fin 3 → Column 3 H)
    (h : ∀ j, OneHoleGradient (f j) B) : OneHoleGradient (∑ j, f j) (3*B) := by
  unfold OneHoleGradient at h
  choose g w p using h
  refine ⟨fun i => ∑ j, g j i,gradient_sum Finset.univ f g (fun j _ => w j),?_⟩
  intro i
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using Finset.sum_le_sum (s := Finset.univ) (fun j _ => p j i)

theorem oneHole_gradient_cut (φ : Cutoff 3) {D : ℝ} (a : ∀ x, |φ x| ≤ D)
    (d : ∀ i x, |cutDeriv i φ x| ≤ D) (f : Column 3 H) (g : Fin 3 → Column 3 H)
    (w : HasHilbertWeakGradientN f (fun i => g i)) (h : ‖f‖ ≤ B) (k : ∀ i, ‖g i‖ ≤ B) :
    OneHoleGradient (cutColumn φ f) (D*B + D*B) :=
  ⟨_,cutColumn_gradient φ f g w,fun i =>
    (norm_add_le _ _).trans (add_le_add (oneHole_cut_le _ f (d i) h) (oneHole_cut_le _ _ a (k i)))⟩

private theorem coordinate_read (I : F →L[ℝ] H) (w : energyGraph 3 I) (φ : Cutoff 3)
    (L : H →L[ℝ] H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN (tagMaskedColumn φ L (energyValue I w)) (fun j => g j))
    (i : Fin 3) :
    L.compLpL 2 volume (energyGradient I i (cutEnergy I φ w)) = g i := by
  let W := cutEnergy I φ w
  have h := weakGradient_fiber L (energyValue I W) (fun j => energyGradient I j W)
    (energyValue_gradient I W)
  unfold W at h
  rw [cutEnergy_value,cutColumn_compLp] at h
  exact tendsto_nhds_unique (difference_tendsto _ _ h i)
    (difference_tendsto (tagMaskedColumn φ L (energyValue I w)) g weak i)

-- Select the bounded lifts in abstract Hilbert spaces, before specializing
-- to the submodule of graph vectors and its physical evaluation map.
private theorem coordinate_limit (L : F →L[ℝ] H) (x : ℝ → H) (y : H) (M : ℝ)
    (step : ∀ h, ∃ z, L z = x h ∧ ‖z‖ ≤ M)
    (lim : Tendsto x (𝓝[≠] 0) (𝓝 y)) :
    ∃ z, L z = y ∧ ‖z‖ ≤ M := by
  choose z read bound using step
  refine recover_physical z M L y bound ?_
  simp only [read]
  exact lim

private theorem coordinate_gradient_of_value (I : F →L[ℝ] H) (M : ℝ) (v : energyGraph 3 I)
    (paid : ‖v‖ ≤ M) : OneHoleGradient (energyValue I v) (Real.sqrt 2 * M) := by
  refine ⟨fun j => energyGradient I j v, energyValue_gradient I v, fun j => ?_⟩
  exact ((energyGradient I j).le_opNorm v).trans
    (mul_le_mul (energyGradient_norm_le I j) paid (norm_nonneg v) (Real.sqrt_nonneg 2))

private theorem coordinate_recover_gradient (I : F →L[ℝ] H) (g : Column 3 H)
    (p : Fin 3 → Column 3 H) (grad : HasHilbertWeakGradientN g (fun j => p j))
    (k : Fin 3) (M : ℝ)
    (step : ∀ h : ℝ, ∃ z : energyGraph 3 I,
      energyValue I z = difference (EuclideanSpace.single k 1) h g ∧ ‖z‖ ≤ M) :
    OneHoleGradient (p k) (Real.sqrt 2 * M) := by
  let ev : ↥(energyGraph 3 I) →L[ℝ] Column 3 H := energyValue (n := 3) I
  have lift : ∃ z : energyGraph 3 I, ev z = p k ∧ ‖z‖ ≤ M :=
    coordinate_limit (F := ↥(energyGraph 3 I)) (H := Column 3 H) ev
      (fun h => difference (EuclideanSpace.single k 1) h g) (p k) M step
      (difference_tendsto g p grad k)
  exact Exists.elim lift fun v data =>
    Eq.mp (congrArg (fun u : Column 3 H => OneHoleGradient u (Real.sqrt 2 * M)) data.1)
      (coordinate_gradient_of_value I M v data.2)

-- The graph direction i and the difference direction k need not agree.
private theorem coordinate_mixed (I : F →L[ℝ] H) (D : F → Prop)
    (w : energyGraph 3 I) (G : Column 3 H) (U : Set Phys)
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D (A (A f))) (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ U)
    {Y : ℝ} (err : OneHoleHessian (tagMaskedColumn φ J (energyValue I w)) Y)
    (src : OneHoleGradient (K.compLpL 2 volume (cutColumn φ G - chartError I φ w)) T)
    (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN (tagMaskedColumn φ K (energyValue I w)) (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) (i k : Fin 3) :
    OneHoleGradient (p i k) (Real.sqrt 2 * (Real.sqrt 2 * T + Real.sqrt C * Y)) := by
  refine Exists.elim err (fun y byHessian => ?_)
  refine Exists.elim byHessian (fun q loss => ?_)
  refine Exists.elim src (fun dg force => ?_)
  let W := cutEnergy I φ w
  let P := cutColumn φ G - chartError I φ w
  let e := EuclideanSpace.single k (1:ℝ)
  have target : K.compLpL 2 volume (energyGradient I i W) = g i :=
    coordinate_read I w φ K g weak i
  have errorRow : J.compLpL 2 volume (energyGradient I i W) = y i :=
    coordinate_read I w φ J y loss.1 i
  refine coordinate_recover_gradient I (g i) (p i) (grad i) k
    (Real.sqrt 2 * T + Real.sqrt C * Y) ?_
  intro h
  have step := quotient_successor I A K compat (Real.sqrt C • J) sym ims
    (energyDifference I e h W) (difference e h P)
    (oneHole_lift_difference_law I A K compat D range w G U base φ inside e h) i
  refine Exists.elim step (fun z data => ?_)
  refine ⟨z,data.1.trans ?_,data.2.trans (add_le_add ?_ ?_)⟩
  · rw [energyDifference_gradient,difference_fiber,target]
  · rw [difference_fiber]
    exact mul_le_mul_of_nonneg_left
      ((difference_norm_le (K.compLpL 2 volume P) dg force.1 k h).trans (force.2 k))
      (Real.sqrt_nonneg _)
  · rw [scaled_lift,energyDifference_gradient,difference_fiber,errorRow,norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((difference_norm_le (y i) (q i) (loss.2.1 i) k h).trans (loss.2.2 i k))
      (Real.sqrt_nonneg _)

/-- The differentiated physical equation gives the gradient of one
diagonal second derivative. No derivative of an uncut pole is used. -/
theorem oneHole_coordinate_diagonal (I : F →L[ℝ] H) (D : F → Prop)
    (w : energyGraph 3 I) (G : Column 3 H) (U : Set Phys)
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D (A (A f))) (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ U)
    {Y : ℝ} (err : OneHoleHessian (tagMaskedColumn φ J (energyValue I w)) Y)
    (src : OneHoleGradient (K.compLpL 2 volume (cutColumn φ G - chartError I φ w)) T)
    (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN (tagMaskedColumn φ K (energyValue I w)) (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) (i : Fin 3) :
    OneHoleGradient (p i i) (Real.sqrt 2 * (Real.sqrt 2 * T + Real.sqrt C * Y)) := by
  exact coordinate_mixed I D w G U base A K J C compat sym ims range φ inside
    err src g p weak grad i i

end ThermalCrystals.Ground.LiftRegularity

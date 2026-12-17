import ThermalCrystals.Ground.OneHoleJetLiftThirdRows
import ThermalCrystals.Ground.OneHoleJetLiftModeOrderOps

/-! # Ordered graph successors with a spectator IMS error

Difference the already localized equation. Every difference removes
one ordinary source order and one graph order of the IMS column.
Only the final successor uses the squared-mask energy inequality.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private quotient_successor scaled_lift cut_zero from ThermalCrystals.Ground.OneHoleJetLiftSecond
open private difference_law_again from ThermalCrystals.Ground.OneHoleJetLiftThird
open private recover_physical from ThermalCrystals.Ground.LiftWeightedSuccessor

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem root_grad (I : F →L[ℝ] H) (K : H →L[ℝ] H) (w v : energyGraph n I)
    (root : energyValue I v = K.compLpL 2 volume (energyValue I w)) (j : Fin n) :
    energyGradient I j v = K.compLpL 2 volume (energyGradient I j w) := by
  have t := difference_tendsto _ _ (energyValue_gradient I v) j
  rw [root] at t
  exact tendsto_nhds_unique t
    (difference_tendsto _ _ (weakGradient_fiber K _ _ (energyValue_gradient I w)) j)

private theorem masked_step (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    {Y T : ℝ} (k : ℕ) (w : energyGraph n I) (G : Column n H)
    (law : ∀ t : energyGraph n I,
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ w θ = inner ℝ G (energyValue I θ))
    (v y : List (Fin n) → energyGraph n I)
    (root : energyValue I (v []) = K.compLpL 2 volume (energyValue I w))
    (base : energyValue I (y []) = J.compLpL 2 volume (energyValue I w))
    (dv : ∀ a, a.length < k → ∀ i, energyValue I (v (i::a)) = energyGradient I i (v a))
    (dy : ∀ a, a.length < k → ∀ i, energyValue I (y (i::a)) = energyGradient I i (y a))
    (cost : ∀ a, a.length ≤ k → ‖y a‖ ≤ Y)
    (src : OneHoleModeOrder k (K.compLpL 2 volume G) T)
    (a : List (Fin n)) (len : a.length = k) (i : Fin n) :
    ∃ z : energyGraph n I, energyValue I z = energyGradient I i (v a) ∧
      ‖z‖ ≤ Real.sqrt 2 * T + Real.sqrt C * (Real.sqrt 2 * Y) := by
  induction k generalizing w G v y a with
  | zero =>
    have h : a = [] := List.length_eq_zero_iff.mp len
    subst a
    obtain ⟨z,read,bd⟩ := quotient_successor I A K compat (Real.sqrt C • J) sym ims w G law i
    refine ⟨z,read.trans (root_grad I K w _ root i).symm,bd.trans (add_le_add
      (mul_le_mul_of_nonneg_left (oneHole_order_mass src) (Real.sqrt_nonneg _)) ?_)⟩
    rw [scaled_lift,← root_grad I J w _ base i,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (((energyGradient I i).le_opNorm (y [])).trans
      (mul_le_mul (energyGradient_norm_le I i) (cost [] le_rfl)
        (norm_nonneg _) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  | succ k ih =>
    cases a with
    | nil => simp at len
    | cons j b =>
      have lb : b.length = k := Nat.succ.inj len
      let e := EuclideanSpace.single j (1:ℝ)
      have step (h : ℝ) : ∃ z : energyGraph n I,
          energyValue I z = energyGradient I i (energyDifference I e h (v b)) ∧
          ‖z‖ ≤ Real.sqrt 2 * T + Real.sqrt C * (Real.sqrt 2 * Y) := by
        refine ih (energyDifference I e h w) (difference e h G)
          (difference_law_again I A K compat w G law e h)
          (fun a => energyDifference I e h (v a)) (fun a => energyDifference I e h (y a))
          ?_ ?_ ?_ ?_ ?_ ?_ b lb
        · rw [energyDifference_value,root,energyDifference_value,difference_fiber]
        · rw [energyDifference_value,base,energyDifference_value,difference_fiber]
        · intro c hc r
          rw [energyDifference_value,dv c (by omega) r,energyDifference_gradient]
        · intro c hc r
          rw [energyDifference_value,dy c (by omega) r,energyDifference_gradient]
        · intro c hc
          exact (oneHole_lift_graph_difference I inj (y c) (fun r => y (r::c))
            (dy c (by omega)) j h).trans (cost (j::c) (by simp [hc]))
        · rw [difference_fiber]
          exact oneHole_order_step src j h
      choose z obs bound using step
      apply recover_physical z _ (energyValue I) _ bound
      simp only [obs,energyDifference_gradient]
      exact difference_tendsto _ _
        ((physical_derivative_rows I inj (v b) (fun r => v (r::b)) (dv b (by omega))).2 i) j

/-- One more graph row at the target mask, using exactly k derivatives of
the localized source and k graph rows at the preceding IMS weight. -/
theorem oneHole_local_masked_gain (k : ℕ) (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D (A (A f))) (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U)
    {B Y T : ℝ} (target : OneHoleEnergyRows k I K w φ B) (err : OneHoleEnergyRows k I J w φ Y)
    (paid : OneHoleModeOrder k (K.compLpL 2 volume (cutColumn φ G - chartError I φ w)) T) :
    OneHoleEnergyRows (k+1) I K w φ
      (max B (Real.sqrt 2 * T + Real.sqrt C * (Real.sqrt 2 * Y))) := by
  classical
  obtain ⟨v,read,dv,cap⟩ := target
  obtain ⟨y,obs,dy,cost⟩ := err
  let W := cutEnergy I φ w
  let P := cutColumn φ G - chartError I φ w
  have law (t : energyGraph n I) :
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ W θ = inner ℝ P (energyValue I θ) := by
    intro θ
    have test := squared_mask_equation_of_admissible I A K compat D range w G 0 U base
      (cutEnergy I φ t) (cutEnergy_interior I U φ inside t)
    have loc := localized_energy_equation_at I (ContinuousLinearMap.id ℝ F) φ w G 0 θ (by
      simpa only [θ,EnergyEquationAt,transverseMask_cutEnergy,inner_zero_left,add_zero] using test)
    simpa only [W,P,cut_zero,inner_zero_left,add_zero] using loc
  have ev : energyValue I (v []) = K.compLpL 2 volume (energyValue I W) := by
    rw [show W = cutEnergy I φ w from rfl,cutEnergy_value,cutColumn_compLp,read]
  have ey : energyValue I (y []) = J.compLpL 2 volume (energyValue I W) := by
    rw [show W = cutEnergy I φ w from rfl,cutEnergy_value,cutColumn_compLp,obs]
  choose z hz price using fun (a : List (Fin n)) (h : a.length = k) (i : Fin n) =>
    masked_step I inj A K J C compat sym ims k W P law v y ev ey dv dy cost paid a h i
  let u : List (Fin n) → energyGraph n I
    | [] => v []
    | i::a => if h : a.length = k then z a h i else v (i::a)
  have same (a : List (Fin n)) (h : a.length ≤ k) : u a = v a := by
    cases a with
    | nil => rfl
    | cons i a =>
      rw [List.length_cons] at h
      simp [u,show a.length ≠ k by omega]
  refine ⟨u,read,?_,?_⟩
  · intro a ha i
    rw [same a (by omega)]
    by_cases e : a.length = k
    · simpa only [u,dif_pos e] using hz a e i
    · rw [same (i::a) (by rw [List.length_cons]; omega)]
      exact dv a (by omega) i
  · intro a ha
    by_cases e : a.length ≤ k
    · rw [same a e]
      exact (cap a e).trans (le_max_left _ _)
    · cases a with
      | nil => simp at e
      | cons i a =>
        rw [List.length_cons] at ha e
        have eq : a.length = k := by omega
        apply le_max_of_le_right
        simpa only [u,dif_pos eq] using price a eq i

end ThermalCrystals.Ground.LiftRegularity

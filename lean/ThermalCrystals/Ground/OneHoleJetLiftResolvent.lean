import ThermalCrystals.Ground.OneHoleJetLiftHessian

/-! # A localized trace estimate for a gauged column

Test the three-dimensional signed column against the scalar physical
operator before projecting. The localized graph needs only the L² source
in this equation. The two cutoff derivatives are supported on the same
ball. No derivative of the normalized radial coefficient enters.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology ContDiff ENNReal
namespace ThermalCrystals.Ground
open private local_chart_error from ThermalCrystals.Ground.OneHoleJetLiftBudget
namespace LiftRegularity
open ColumnEngine
open private quotient_successor cut_zero scaled_lift from ThermalCrystals.Ground.OneHoleJetLiftSecond
open private id_on_column from ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
open private gauged_proj_read from ThermalCrystals.Ground.OneHoleJetLiftPrincipal

section Graph

variable {n : ℕ} {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Keep the derivative of the *whole* compact column. Its source is the
cut right hand side minus the chart commutator. -/
theorem oneHole_cut_hessian (I : V →L[ℝ] H) (D : V → Prop)
    (w : energyGraph n I) (G : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (A : V →L[ℝ] V) (K J : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : V, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖J (I v)‖^2)
    (range : ∀ v, D (A (A v))) (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U)
    {B C Y : ℝ} (src : ‖tagMaskedColumn φ K G‖ ≤ B)
    (err : ‖chartError I φ (transverseMask I A K compat w)‖ ≤ C)
    (loss : ∀ i, ‖J.compLpL 2 volume (energyGradient I i (cutEnergy I φ w))‖ ≤ Y) :
    OneHoleHessian (tagMaskedColumn φ K (energyValue I w))
      (Real.sqrt 2 * (Real.sqrt 2 * (B+C) + Y)) := by
  let b := cutEnergy I φ w
  let f := cutColumn φ G - chartError I φ w
  have law (t : energyGraph n I) :
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ b θ = inner ℝ f (energyValue I θ) := by
    intro θ
    have test := squared_mask_equation_of_admissible I A K compat D range w G 0 U base
      (cutEnergy I φ t) (cutEnergy_interior I U φ inside t)
    have h := localized_energy_equation_at I (ContinuousLinearMap.id ℝ V) φ w G 0 θ (by
      simpa only [θ,EnergyEquationAt,transverseMask_cutEnergy,inner_zero_left,add_zero] using test)
    simpa only [cut_zero,inner_zero_left,add_zero] using h
  have pay : ‖K.compLpL 2 volume f‖ ≤ B+C := by
    dsimp only [f]
    rw [map_sub,cutColumn_compLp,chartError_masked I A K compat]
    exact (norm_sub_le _ _).trans (add_le_add src err)
  choose z read bound using quotient_successor I A K compat J sym ims b f law
  have val : tagMaskedColumn φ K (energyValue I w) = K.compLpL 2 volume (energyValue I b) := by
    rw [show energyValue I b = _ from cutEnergy_value I φ w,cutColumn_compLp] <;> rfl
  rw [val]
  refine ⟨fun i => K.compLpL 2 volume (energyGradient I i b),fun i j => energyGradient I j (z i),
    weakGradient_fiber K _ _ (energyValue_gradient I b),?_,?_⟩
  · intro i
    have weak := energyValue_gradient I (z i)
    rw [read i] at weak
    exact weak
  · intro i j
    exact ((energyGradient I j).le_opNorm (z i)).trans
      (mul_le_mul (energyGradient_norm_le I j) ((bound i).trans (add_le_add
        (mul_le_mul_of_nonneg_left pay (Real.sqrt_nonneg 2)) (loss i)))
        (norm_nonneg _) (Real.sqrt_nonneg 2))

/-- The cost only uses a common bound for the localized value and regular
source, including the cutoffs obtained by differentiation. -/
def oneHoleResolventCost (n : ℕ) (κ B : ℝ) : ℝ :=
  let P := Real.sqrt 2 * oneHoleDriftBudget n κ B + B
  let F := B + n * (|κ| * P) + (κ^2/2) * B
  Real.sqrt 2 * (Real.sqrt 2 * (F + n * (P + (1/2) * P)) + 0)

private theorem free_gauge_hessian (I : H →L[ℝ] H) (w : energyGraph n I)
    (κ : ℝ) (S : Column n H) (U : Set (Space n))
    (base : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      EnergyEquationAt I w θ (originalDriftForcing I κ (⇑S) w) 0)
    (φ : Cutoff n) (inside : tsupport (⇑φ) ⊆ U)
    {D B : ℝ} (cap : OneHoleCutBudget φ D) (hB : 0 ≤ B)
    (cost : ∀ ψ : Cutoff n, tsupport (⇑ψ) ⊆ U → (∀ x, |ψ x| ≤ D) →
      ‖cutColumn ψ S‖ ≤ B ∧ ‖cutColumn ψ (energyValue I w)‖ ≤ B) :
    OneHoleHessian (cutColumn φ (energyValue I w)) (oneHoleResolventCost n κ B) := by
  let K := ContinuousLinearMap.id ℝ H
  let J := (0:ℝ) • K
  let G := originalDriftForcing I κ (⇑S) w
  let P := Real.sqrt 2 * oneHoleDriftBudget n κ B + B
  let F := B + n * (|κ| * P) + (κ^2/2) * B
  have compat : I.comp K = K.comp I := ContinuousLinearMap.ext (fun _ => rfl)
  have sym : K.toLinearMap.IsSymmetric := fun _ _ => rfl
  have ims (x : H) : ‖K x‖^2 ≤ inner ℝ x (K (K x)) + ‖J (I x)‖^2 := by
    simp only [K, ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have zero (u : Column n H) : J.compLpL 2 volume u = 0 := by
    rw [show J = (0:ℝ) • K from rfl,scaled_lift,zero_smul]
  have sub (ψ : Cutoff n) (h : tsupport (⇑ψ) ⊆ U) (i : Fin n) :
      tsupport (⇑(cutDeriv i ψ)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans h
  have paid (ψ : Cutoff n) (h : tsupport (⇑ψ) ⊆ U) (v : ∀ x, |ψ x| ≤ D)
      (d : ∀ i x, |cutDeriv i ψ x| ≤ D) :
      (∀ i, ‖cutColumn ψ (K.compLpL 2 volume (energyGradient I i w))‖ ≤ P) ∧
      ‖cutColumn ψ (K.compLpL 2 volume G)‖ ≤ F := by
    refine (oneHole_lift_absorb_drift I (fun _ => True) w κ S U (fun θ h _ => base θ h)
      K K J compat sym ims (fun _ => trivial) ψ h (B := B) ?_ ?_ ?_ ?_).2
    · simpa only [K,id_on_column] using (cost ψ h v).1
    · simpa only [K,id_on_column] using (cost ψ h v).2
    · intro i
      simpa only [K,id_on_column] using (cost _ (sub ψ h i) (d i)).2
    · rwa [zero,cut_zero,norm_zero]
  obtain ⟨v,d,dd⟩ := cap
  have eb : B ≤ P := le_add_of_nonneg_left
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have comm := local_chart_error I K K compat w φ (B := P)
    (fun i => (paid _ (sub φ inside i) (d i) (dd i)).1 i)
    (fun i => by
      rw [show K.compLpL 2 volume (energyValue I w) = _ from id_on_column _]
      exact (cost _ (sub _ (sub φ inside i) i) (dd i i)).2.trans eb)
  have h := oneHole_cut_hessian I (fun _ => True) w G U (fun θ h _ => base θ h)
    K K J compat sym ims (fun _ => trivial) φ inside (paid φ inside v d).2 comm
    (Y := 0) (fun i => by rw [zero,norm_zero])
  change OneHoleHessian (cutColumn φ (K.compLpL 2 volume (energyValue I w))) _ at h
  rwa [show K.compLpL 2 volume (energyValue I w) = _ from id_on_column _] at h

end Graph

section Trace
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- On the open physical ball, f represents (1 − Δ/2 − Z/r)u.
Only the scalar tag test identity is used. -/
def OneHoleTagTrace (Z R : ℝ) (u f : Column 3 H) (du : Fin 3 → Column 3 H) : Prop :=
  ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
    ∀ z : H, inner ℝ (∫ x, φ x • u x) z +
      (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) z =
      inner ℝ (∫ x, φ x • (parentPrimaryPole Z u + f) x) z

/-- The gauged tag trace agrees under every interior cutoff with a single
energy graph whose drift equation has the projected regular source. -/
theorem oneHole_gauge_of_tag_trace (Z : ℝ) {R : ℝ} (hR : 0 < R)
    (u f : Column 3 H) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => du i)) (law : OneHoleTagTrace Z R u f du)
    (d : ℕ) (a : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1) :
    let κ := oneHoleCuspRate Z d
    let P := fun v : Column 3 H => cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a v))
    let I := ContinuousLinearMap.id ℝ H
    ∃ w : energyGraph (2*d+3) I,
      (∀ θ : energyGraph (2*d+3) I, InteriorEnergyTest I (ball 0 R) θ →
        EnergyEquationAt I w θ (originalDriftForcing I κ (⇑(P f)) w) 0) ∧
      ∀ ψ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R →
        cutColumn ψ (P u) = cutColumn ψ (energyValue I w) := by
  intro κ P I
  have wid : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun i => du i) := by
    rwa [show I.compLpL 2 volume u = u from id_on_column u]
  have bridge := oneHole_gauge_of_tensor_tests I (fun _ _ h => h) (fun _ => True)
    d a Z hR χ plateau u 0 du (parentPrimaryPole Z u + f) wid (by
      intro ψ sm cp sub z _
      have zero : (∫ x, ψ x • (0 : Column 3 H) x) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero H 2 volume] with x e
        simp [e]
      rw [zero,inner_zero_left,add_zero]
      exact law ψ sm cp sub z)
  obtain ⟨w,_,val,eqn⟩ := bridge.2
  refine ⟨w,?_,?_⟩
  · intro θ ht
    have e := eqn θ ht (.of_forall fun _ => trivial)
    change EnergyEquationAt I w θ (originalDriftForcing I κ
      (⇑(cuspSourceColumn κ χ (jetColumn (fun X : PartialWaveSpace d =>
        normalizedRealMode d a (parentPrimaryPole Z u + f) X -
          (Z / ‖X‖) • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ (I.compLpL 2 volume u) ‖X‖))))) w)
        (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a (0 : Column 3 H)))) at e
    rw [show I.compLpL 2 volume u = u from id_on_column u,
      oneHole_lift_remove_pole Z u f du weak d a, oneHole_lift_zero_transverse] at e
    exact e
  · intro ψ sub
    apply Lp.ext
    filter_upwards [cutColumn_ae ψ (P u),cutColumn_ae ψ (energyValue I w),val,
      gauged_proj_read d a κ χ plateau u] with x e h v t
    rw [e,h]
    by_cases hx : x ∈ ball (0 : PartialWaveSpace d) R
    · have value : energyValue I w x = cuspGauge κ x •
          (‖x‖⁻¹ ^ d • angCoeff ⟨d,a⟩ (I.compLpL 2 volume u) ‖x‖) := v hx
      rw [show I.compLpL 2 volume u = u from id_on_column u] at value
      rw [value,show P u x = _ from t hx] <;> rfl
    · have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (sub h))
      rw [hz,zero_smul,zero_smul]

/-- No regularity of the three-dimensional trace source is required.
Only its localized gauged mode and the corresponding value must be bounded. -/
theorem oneHole_hessian_of_tag_trace (Z : ℝ) {R : ℝ} (hR : 0 < R)
    (u f : Column 3 H) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => du i)) (law : OneHoleTagTrace Z R u f du)
    (d : ℕ) (a : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (φ : Cutoff (2*d+3)) (inside : tsupport (⇑φ) ⊆ ball 0 R)
    {D B : ℝ} (cap : OneHoleCutBudget φ D) (hB : 0 ≤ B) :
    let κ := oneHoleCuspRate Z d
    let P := fun v : Column 3 H => cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a v))
    (∀ ψ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R → (∀ X, |ψ X| ≤ D) →
      ‖cutColumn ψ (P f)‖ ≤ B ∧ ‖cutColumn ψ (P u)‖ ≤ B) →
    OneHoleHessian (cutColumn φ (P u)) (oneHoleResolventCost (2*d+3) κ B) := by
  intro κ P pay
  obtain ⟨w,base,same⟩ := oneHole_gauge_of_tag_trace Z hR u f du weak law d a χ plateau
  rw [same φ inside]
  refine free_gauge_hessian (ContinuousLinearMap.id ℝ H) w κ (P f) (ball 0 R)
    base φ inside cap hB ?_
  intro ψ sub b
  rw [← same ψ sub]
  exact pay ψ sub b

end Trace
end LiftRegularity
end ThermalCrystals.Ground

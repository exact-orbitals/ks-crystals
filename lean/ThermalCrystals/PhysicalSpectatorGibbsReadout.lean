import ThermalCrystals.PhysicalSpectatorMeasuredAnnihilator
import ThermalCrystals.PhysicalSpectatorProbe

/-! # Summed physical density controls the actual canonical annihilator

The square-root particle normalization turns the first-tag contraction into
the sum over all physical positions. Antisymmetry equates the tagged quadratic
expectations. The result applies to every allowed spin trace in the original
Gibbs configuration law and to arbitrarily concentrated probability mollifiers.
-/

noncomputable section
open MeasureTheory NormedSpace
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator

private abbrev Tag := Cell × Fin 2
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

/-- Occupation of any physical orbital, defined also on the vacuum. -/
def annihilatorSquare (S : Lattice) (f : Mode S) : {N : ℕ} → SpaceSpinL2 S N → ℝ
  | 0, _ => 0
  | n+1, ψ => (n+1 : ℝ) * ‖(insertMode S n f).adjoint ψ‖^2

/-- The adjoint of the actual fermion creator removes the labelled physical
orbital with exactly the square-root count, including arbitrary test normalization. -/
theorem createMode_adjoint_val (S : Lattice) {n : ℕ} (f : Mode S) (ψ : FermionSpace S (n+1)) :
    ((createMode f).adjoint ψ).val = (Real.sqrt (n+1) : ℂ) • (insertMode S n f).adjoint ψ.val := by
  let V := insertMode S n f
  let c := (Real.sqrt (n+1) : ℂ)
  apply ext_inner_left ℂ
  intro g
  have ha : V.adjoint ψ.val ∈ FermionSpace S n := by
    by_cases hf : f = 0
    · subst f
      simp [V,insertMode]
    · let u := normalize f
      have hu := norm_normalize hf
      have unit := labelled_annihilation_alternating S u hu ψ.val ψ.property
      simp only [V,insertMode,dite_eq_right hf]
      change (((‖f‖ : ℂ) • (tagInsertion S 0 u hu).toContinuousLinearMap).adjoint ψ.val) ∈ FermionSpace S n
      rw [ContinuousLinearMap.adjoint.map_smulₛₗ,smul_apply]
      exact (FermionSpace S n).smul_mem _ unit
  have hu := (FermionSpace S n).inner_orthogonalProjectionOnto_eq_of_mem_right
    (⟨V.adjoint ψ.val,ha⟩ : FermionSpace S n) g
  have h := (FermionSpace S n).inner_orthogonalProjectionOnto_eq_of_mem_right
    ((createMode f).adjoint ψ) g
  rw [← h,ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (c • ((FermionSpace S (n+1)).orthogonalProjectionOnto (V ((FermionSpace S n).orthogonalProjectionOnto g).val)).val) ψ.val = _
  rw [inner_smul_left,inner_smul_right, show (starRingEnd ℂ) c = c from Complex.conj_ofReal _]
  congr 1
  change inner ℂ ((FermionSpace S (n+1)).orthogonalProjectionOnto _) ψ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,← ContinuousLinearMap.adjoint_inner_right]
  exact hu

theorem annihilatorSquare_eq (S : Lattice) {n : ℕ} (f : Mode S) (ψ : FermionSpace S (n+1)) :
    annihilatorSquare S f ψ.val = ‖(createMode f).adjoint ψ‖^2 := by
  let V := insertMode S n f
  have eqn := createMode_adjoint_val S f ψ
  change (n+1 : ℝ) * ‖V.adjoint ψ.val‖^2 = ‖((createMode f).adjoint ψ).val‖^2
  rw [eqn,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]

theorem tag_integral_eq (S : Lattice) {n : ℕ} (a : C(Tag,ℝ)) (ψ : SpaceSpinL2 S (n+1))
    (hψ : ψ ∈ FermionSpace S (n+1)) (i : Fin (n+1)) :
    (∫ q, a (q i)^2 * ‖ψ q‖^2 ∂fermionConfigMeasure S (n+1)) =
      ∫ q, a (q 0)^2 * ‖ψ q‖^2 ∂fermionConfigMeasure S (n+1) := by
  let σ := Equiv.swap (0 : Fin (n+1)) i
  have he := measurePreserving_arrowCongr' (fun _ : Fin (n+1) => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have perm := fermionPerm_apply_ae σ ψ
  rw [(mem_fermionSpace _).mp hψ σ] at perm
  have sign := perm.symm.trans (Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ):ℂ) ψ)
  rw [← he.integral_comp' (fun q => a (q 0)^2 * ‖ψ q‖^2)]
  apply integral_congr_ae
  filter_upwards [sign] with q h
  change ψ (q ∘ σ) = ((Equiv.Perm.sign σ : ℤ):ℂ) * ψ q at h
  change _ = a (q (σ 0))^2 * ‖ψ (q ∘ σ)‖^2
  rw [h,show σ 0 = i from Equiv.swap_apply_left ..,norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

theorem annihilatorSquare_mollifier_le (S : Lattice) {N : ℕ} (a : C(Tag,ℝ))
    (unit : ‖amplitudeMode S a‖ = 1) (ψ : SpaceSpinL2 S N) (hψ : ψ ∈ FermionSpace S N) :
    annihilatorSquare S (amplitudeMode S (a*a)) ψ ≤
      ∫ q, ‖ψ q‖^2 * (∑ i : Fin N, a (q i)^2) ∂fermionConfigMeasure S N := by
  cases N with
  | zero => simp [annihilatorSquare]
  | succ n =>
    have hb := measured_annihilation_le S a unit ψ
    let qsum (i : Fin (n+1)) (q : Fin (n+1) → Tag) := a (q i)^2 * ‖ψ q‖^2
    have hi (i : Fin (n+1)) : Integrable (qsum i) (fermionConfigMeasure S (n+1)) := by
      have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).1 (Lp.memLp ψ)
      have ca : Continuous (fun q : Fin (n+1) → Tag => a (q i)^2) := (a.continuous.comp (continuous_apply i)).pow 2
      obtain ⟨C,hC⟩ := ca.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
      exact (hsq.const_mul C).mono' (ca.aestronglyMeasurable.mul hsq.aestronglyMeasurable)
        (ae_of_all _ fun q => by simpa [qsum,Real.norm_of_nonneg (sq_nonneg _)] using
          (mul_le_mul_of_nonneg_right (hC q) (sq_nonneg ‖ψ q‖)))
    have sumRep (q : Fin (n+1) → Tag) : ‖ψ q‖^2 * (∑ i : Fin (n+1), a (q i)^2) = ∑ i, qsum i q := by
      rw [mul_comm, Finset.sum_mul]
    simp_rw [sumRep]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [qsum,tag_integral_eq S a ψ hψ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

end ThermalCrystals.PhysicalSpectator
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Thermal occupation of the probability probe is bounded by the actual physical
position-spin count. The concentration scale does not enter the inequality. -/
theorem GibbsCell.mollifier_annihilator_bound (B : GibbsCell M β l hl)
    (a : C(Cell × Fin 2, ℝ)) (unit : ‖amplitudeMode (Λ.supercell l hl) a‖ = 1) :
    let term := fun j => canonicalGibbs B.levels j *
      annihilatorSquare (Λ.supercell l hl) (amplitudeMode (Λ.supercell l hl) (a*a)) (B.ψ j)
    Summable term ∧ ∑' j, term j ≤ ∫ q, (∑ i : Fin (M.q*l^3), a (q i)^2) ∂B.configurationLaw := by
  intro term
  let S := Λ.supercell l hl
  let F := fun q : Fin (M.q*l^3) → Cell × Fin 2 => ∑ i, a (q i)^2
  have cF : Continuous F := continuous_finsetSum _ (fun i _ => (a.continuous.comp (continuous_apply i)).pow 2)
  obtain ⟨C,hC⟩ := cF.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  have old := B.bounded_observable F cF.measurable (fun q => ⟨Finset.sum_nonneg (fun i _ => sq_nonneg _),
    (le_abs_self (F q)).trans (hC q)⟩)
  have member (j) : B.ψ j ∈ FermionSpace S (M.q*l^3) := by
    have h := B.member j
    cases eq : B.trace with
    | full => simpa [eq,SpinTrace.space] using h
    | fixed k => exact ((mem_spinSector ..).mp (by simpa [eq,SpinTrace.space] using h)).1
  have bounds (j) := mul_le_mul_of_nonneg_left (annihilatorSquare_mollifier_le S a unit (B.ψ j) (member j))
    (canonicalGibbs_pos B.levels j).le
  have nonneg {N : ℕ} (f : Lp ℂ 2 (spaceSpinMeasure S)) (ψ : SpaceSpinL2 S N) : 0 ≤ annihilatorSquare S f ψ := by
    cases N <;> simp only [annihilatorSquare] <;> positivity
  have hs := Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (nonneg _ _)) bounds old.1
  exact ⟨hs,(hs.tsum_le_tsum bounds old.1).trans_eq old.2⟩

end ThermalCrystals.PhysicalBoundary

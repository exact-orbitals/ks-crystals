module

public import ThermalCrystals.LocalWindowTrialSpectrum
public import ThermalCrystals.LocalGibbsAcceptedMass
public import ThermalCrystals.SectorOperatorTrace
public import ThermalCrystals.Uniqueness.Overlap
public import ThermalCrystals.HilbertBasisSums

/-! The comparison of the Gibbs state with a trial state that is a countable weighted sum of
positive operators. The sum is normalized as a whole, and the entropy is that of its eigenvalues.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Interacting

/-- The norm of a positive compact operator is at most its trace. -/
private theorem opNorm_le_trace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (compact : IsCompactOperator T) (pos : T.IsPositive)
    {m : ℝ} (tr : ∀ {ι : Type} (e : HilbertBasis ι ℂ H),
      HasSum (fun i => (inner ℂ (e i) (T (e i))).re) m) : ‖T‖ ≤ m := by
  obtain ⟨ι,e,ev,spec⟩ := compact_symmetric_eigenbasis T compact pos.isSymmetric
  let diag := fun i => (inner ℂ (e i) (T (e i))).re
  have nn i : 0≤diag i := pos.re_inner_nonneg_right _
  have mpos := (tsum_nonneg nn).trans_eq (tr e).tsum_eq
  have ub i : diag i ≤ m := ((tr e).summable.le_tsum i (fun j _ => nn j)).trans_eq (tr e).tsum_eq
  have cast (i) : ((diag i:ℝ):ℂ)=ev i := by
    have h : inner ℂ (T (e i)) (e i) = inner ℂ (e i) (T (e i)) := pos.isSymmetric (e i) (e i)
    have re := (ContinuousLinearMap.isPositive_iff_complex T).mp pos (e i)
    have eqn : inner ℂ (e i) (T (e i))=ev i := by
      rw [spec,inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one]; simp
    change (((inner ℂ (e i) (T (e i))).re:ℝ):ℂ) = ev i
    rw [← eqn,← h]; exact re.1
  apply T.opNorm_le_bound mpos
  intro x
  let a := fun i => ‖inner ℂ (e i) x‖^2
  have sx := hasSum_norm_inner_sq e x
  have sy := hasSum_norm_inner_sq e (T x)
  have upper (i) : ‖inner ℂ (e i) (T x)‖^2 ≤ m^2 * a i := by
    have h : inner ℂ (T (e i)) x = inner ℂ (e i) (T x) := pos.isSymmetric (e i) x
    rw [← h,spec,← cast,inner_smul_left,norm_mul,
      RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn i),mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn i) (ub i) 2) (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg mpos (norm_nonneg _))).mp
  rw [mul_pow,← sy.tsum_eq,← (sx.mul_left (m^2)).tsum_eq]
  exact sy.summable.tsum_le_tsum upper (sx.summable.mul_left _)

/-- If the weighted sum of the traces is finite, the sum of the operators converges in norm, has
this trace, and satisfies the comparison with the Gibbs state when the trace is positive. -/
theorem GibbsCell.weighted_window_comparison_in_trace {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (D : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x|≤1) (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x)
    (hp : (B.truncatedLaw g) univ ≠ 0) {J : Type} (c d : J → ℝ) (hc : ∀ j,0≤c j)
    (R : J → SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) →L[ℂ] SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))
    (comp : ∀ j, IsCompactOperator (R j)) (pos : ∀ j, (R j).IsPositive)
    (sector : ∀ j z, R j z ∈ B.trace.space (Λ.supercell l hl))
    (tr : ∀ {ι : Type} [Countable ι] (e : HilbertBasis ι ℂ (SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))) j,
      HasSum (fun i => (inner ℂ (e i) (R j (e i))).re) (d j))
    {mass : ℝ} (ms : HasSum (fun j => c j*d j) mass) :
    let A := fun j => (c j:ℂ) • R j
    let T := ∑' j, A j
    HasSum A T ∧ B.SectorOperatorTrace T mass ∧ (0 < mass → B.WindowComparison g D hg mass T) := by
  intro A T
  let S := Λ.supercell l hl
  let N := M.q*l^3
  have range j z : A j z ∈ B.trace.space S := (B.trace.space S).smul_mem _ (sector j z)
  have size j : ‖A j‖≤c j*d j := by
    rw [show ‖A j‖=c j*‖R j‖ by
      simp only [A,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc j)]]
    apply mul_le_mul_of_nonneg_left _ (hc j)
    apply opNorm_le_trace (R j) (comp j) (pos j)
    intro ι e
    let : Countable ι := spinHilbertBasis_countable e
    exact tr e j
  have positive j : (A j).IsPositive := (pos j).smul_of_nonneg (by exact_mod_cast hc j)
  have trace {ι : Type} [Countable ι] (e : HilbertBasis ι ℂ (SpaceSpinL2 S N)) j :
      HasSum (fun i => (inner ℂ (e i) (A j (e i))).re) (c j*d j) := by
    apply ((tr e j).mul_left (c j)).congr_fun
    intro i
    change (inner ℂ (e i) ((c j:ℂ) • (R j (e i)))).re = _
    rw [inner_smul_right,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  obtain ⟨sum,tp,ts,tt⟩ := positive_ensemble_sum A _ size ms positive (B.trace.space S)
    (B.trace.isPreparationSector S).isClosed range trace
  have compact : IsCompactOperator T := isCompactOperator_of_tendsto sum
    (Eventually.of_forall fun I => (compactOperator (RingHom.id ℂ) _ _).sum_mem
      fun j (_ : j ∈ I) => (compactOperator (RingHom.id ℂ) _ _).smul_mem (c j:ℂ) (comp j))
  refine ⟨sum,⟨compact,tp,ts,tt⟩,?_⟩
  intro hm
  obtain ⟨ι,e,q,occ,one,ev,inSector⟩ := normalized_chamber_spectrum T compact tp _ ts hm tt
  have ok i (hi : 0<q i) : e i ∈ B.trace.space S := inSector i hi
  obtain ⟨κ,u,s,sev,sone,compare⟩ := B.smooth_cutoff_vs_trial g D hg symm hp e q occ one ok
  exact ⟨ι,e,q,κ,u,s,fun i => ⟨occ i,ev i⟩,one,sev,sone,compare⟩

end ThermalCrystals.Interacting

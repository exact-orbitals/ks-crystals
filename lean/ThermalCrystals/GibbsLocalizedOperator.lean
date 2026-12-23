module

public import ThermalCrystals.GibbsRadialCutoffEntropy
public import ThermalCrystals.GibbsCompactSpectralBasis

/-! The Gibbs state localized by a function `g` and normalized: `T = p⁻¹ Σₙ wₙ |g ψₙ⟩⟨g ψₙ|`, with
its entropy inequality. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology InnerProductSpace Module.End
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
abbrev CutoffH := SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)

/-- The operator `p⁻¹ Σₙ wₙ |g ψₙ⟩⟨g ψₙ|`, where `wₙ` are the Gibbs weights and `p` is the
expectation of `g²`. -/
def GibbsCell.radialSelectedOperator (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) :
    CutoffH (M:=M) (hl:=hl) →L[ℂ] CutoffH (M:=M) (hl:=hl) :=
  let v := B.radialTruncatedEigenfunction g hm hg
  let p := ((B.truncatedLaw g) univ).toReal
  ∑' n, ((canonicalGibbs B.levels n/p : ℝ):ℂ) • rankOne ℂ (v n) (v n)

/-- The series for the localized state converges in norm. -/
theorem GibbsCell.radialSelectedOperator_series (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (hp : (B.truncatedLaw g) univ ≠ 0) :
    let v := B.radialTruncatedEigenfunction g hm hg
    let p := ((B.truncatedLaw g) univ).toReal
    let w := fun n => canonicalGibbs B.levels n/p
    let term := fun n => (w n:ℂ) • rankOne ℂ (v n) (v n)
    HasSum term (B.radialSelectedOperator g hm hg) := by
  intro v p w term
  have hw n : 0 ≤ w n := div_nonneg (canonicalGibbs_pos B.levels n).le ENNReal.toReal_nonneg
  have sums : Summable term := by
    apply Summable.of_norm
    convert (B.radialKetTrace g hm hg hp).summable using 1
    funext n
    change ‖(w n:ℂ) • rankOne ℂ (v n) (v n)‖ = w n * ‖v n‖^2
    rw [norm_smul,norm_rankOne,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw n),pow_two]
  exact sums.hasSum

/-- For symmetric `g` the range of the localized state lies in the original spin sector. -/
theorem GibbsCell.radialSelectedOperator_member (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (hp : (B.truncatedLaw g) univ ≠ 0)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ) = g x) (f : CutoffH (M:=M) (hl:=hl)) :
    B.radialSelectedOperator g hm hg f ∈ B.trace.space (Λ.supercell l hl) := by
  let U := B.trace.space (Λ.supercell l hl)
  have closed : IsClosed (U : Set (CutoffH (M:=M) (hl:=hl))) := by
    dsimp only [U]
    cases B.trace with
    | full => exact fermionSpace_isClosed _ _
    | fixed k => exact spinSector_isClosed _ _ _
  have hs := (ContinuousLinearMap.apply ℂ (CutoffH (M:=M) (hl:=hl)) f).hasSum
    (B.radialSelectedOperator_series g hm hg hp)
  apply closed.mem_of_tendsto hs
  filter_upwards with J
  apply U.sum_mem
  intro n _
  exact U.smul_mem _ (U.smul_mem _ (B.radialTruncatedEigenfunction_member g hm hg symm n))

/-- The localized state is compact and positive, with an explicit quadratic form. -/
theorem GibbsCell.radialSelectedOperator_data (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (hp : (B.truncatedLaw g) univ ≠ 0) :
    let T := B.radialSelectedOperator g hm hg
    let v := B.radialTruncatedEigenfunction g hm hg
    let p := ((B.truncatedLaw g) univ).toReal
    IsCompactOperator T ∧ T.IsPositive ∧ ∀ f,
      inner ℂ f (T f) = (((∑' n, ‖inner ℂ (v n) f‖^2 * canonicalGibbs B.levels n)/p : ℝ):ℂ) := by
  intro T v p
  let H := CutoffH (M:=M) (hl:=hl)
  let w := fun n => canonicalGibbs B.levels n/p
  let term := fun n => (w n:ℂ) • rankOne ℂ (v n) (v n)
  have hw n : 0 ≤ w n := div_nonneg (canonicalGibbs_pos B.levels n).le ENNReal.toReal_nonneg
  have sums : Summable term := (B.radialSelectedOperator_series g hm hg hp).summable
  have ct (n) : term n ∈ compactOperator (RingHom.id ℂ) H H := by
    apply Submodule.smul_mem
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (v n))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (v n))
  have compact : IsCompactOperator T := isCompactOperator_of_tendsto sums.hasSum
    (Eventually.of_forall fun J => (compactOperator (RingHom.id ℂ) H H).sum_mem (fun n (_ : n ∈ J) => ct n))
  have quad (f : H) : inner ℂ f (T f) =
      (((∑' n, ‖inner ℂ (v n) f‖^2 * canonicalGibbs B.levels n)/p : ℝ):ℂ) := by
    have lin := ((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ H f)).map_tsum sums
    change inner ℂ f (T f) = ∑' n, inner ℂ f (term n f) at lin
    rw [lin,← tsum_div_const,Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [term,smul_apply,rankOne_apply,inner_smul_right,← mul_assoc]
    rw [← inner_conj_symm (𝕜:=ℂ) f (v n),mul_assoc,Complex.mul_conj]
    simp only [Complex.normSq_eq_norm_sq,Complex.ofReal_div,Complex.ofReal_mul,w,Complex.ofReal_pow]
    ring
  refine ⟨compact,?_,quad⟩
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro f
  rw [← inner_conj_symm (𝕜:=ℂ) (T f) f,quad,Complex.conj_ofReal]
  exact ⟨rfl,div_nonneg (tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (canonicalGibbs_pos B.levels n).le)
    ENNReal.toReal_nonneg⟩

/-- For the Gibbs weights, `-wₙ log wₙ = wₙ β (Eₙ - F)` with the canonical free energy `F`. -/
theorem GibbsCell.radial_gibbs_surprisal (B : GibbsCell M β l hl) (n : ℕ) :
    Real.negMulLog (canonicalGibbs B.levels n) =
      canonicalGibbs B.levels n * (β*(B.levels.energy n - canonicalFreeEnergy B.levels)) := by
  have pos := B.levels.beta_pos
  have logw : Real.log (canonicalGibbs B.levels n) =
      -B.levels.β * B.levels.energy n - Real.log (canonicalPartition B.levels) := by
    rw [canonicalGibbs,Real.log_div (Real.exp_pos _).ne' (canonicalPartition_pos B.levels).ne',Real.log_exp]
  have hb : 0 < β := B.temperature ▸ pos
  simp only [Real.negMulLog_def,logw,canonicalFreeEnergy,B.temperature]
  field_simp [hb.ne']; ring

/-- In an eigenbasis of the localized state, `β` times its expected energy above the free energy,
taken with the original eigenvalues, is at most its entropy plus `-log p`. -/
theorem GibbsCell.radialSelected_entropy (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (hp : (B.truncatedLaw g) univ ≠ 0) :
    let T := B.radialSelectedOperator g hm hg
    let v := B.radialTruncatedEigenfunction g hm hg
    let p := ((B.truncatedLaw g) univ).toReal
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (CutoffH (M:=M) (hl:=hl))) (q : ι → ℝ),
      (∀ j, 0 ≤ q j ∧ T (e j) = (q j:ℂ) • e j) ∧
      (∑' j, ENNReal.ofReal (q j)) = 1 ∧
      (∑' n, ENNReal.ofReal (canonicalGibbs B.levels n / p * ‖v n‖^2 *
        (β*(B.levels.energy n - canonicalFreeEnergy B.levels)))) ≤
        (∑' j, ENNReal.ofReal (Real.negMulLog (q j))) + ENNReal.ofReal (-Real.log p) := by
  intro T v p
  obtain ⟨hc,hpos,quad⟩ := B.radialSelectedOperator_data g hm hg hp
  obtain ⟨ι,e,ev,hev⟩ := compact_symmetric_eigenbasis T hc hpos.isSymmetric
  let q := fun j => (∑' n, ‖inner ℂ (v n) (e j)‖^2 * canonicalGibbs B.levels n)/p
  refine ⟨ι,e,q,fun j => ⟨div_nonneg (tsum_nonneg fun n => mul_nonneg (sq_nonneg _)
    (canonicalGibbs_pos B.levels n).le) ENNReal.toReal_nonneg,?_⟩,(B.radialCutoff_entropy_basis g hm hg hp e).1,?_⟩
  · have h := quad (e j)
    change inner ℂ (e j) (T (e j)) = (q j:ℂ) at h
    rw [hev,inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one j] at h
    have eqn : ev j = (q j:ℂ) := by simpa using h
    rw [hev,eqn]
  · refine le_trans (le_of_eq (tsum_congr fun n => congrArg ENNReal.ofReal ?_))
      (B.radialCutoff_entropy_basis g hm hg hp e).2
    rw [B.radial_gibbs_surprisal]
    ring

end ThermalCrystals.Interacting

module

public import ThermalCrystals.GibbsSmoothPostselection
public import ThermalCrystals.EntropyOfReferenceBasis

/-! The Gibbs variational principle for a trial state, and the comparison of a localized Gibbs
state with a trial state. The estimates are stated
for sums of nonnegative terms, which may be infinite. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The entropy of a trial state in the spin sector is at most `β` times its energy above the
canonical free energy. -/
theorem GibbsCell.trial_ensemble_variational {ι : Type} (B : GibbsCell M β l hl)
    (e : HilbertBasis ι ℂ (SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))) (q : ι → ℝ)
    (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) (mass : ∑' i, ENNReal.ofReal (q i) = 1)
    (mem : ∀ i, 0 < q i → e i ∈ B.trace.space _) :
    (∑' i, ENNReal.ofReal (Real.negMulLog (q i))) ≤
      ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (B.ψ j) (e i)‖^2 *
        (q i * (β*(B.levels.energy j - canonicalFreeEnergy B.levels)))) := by
  let a := fun i j => ‖inner ℂ (B.ψ j) (e i)‖^2
  let A := fun i j => ENNReal.ofReal (a i j)
  let w := canonicalGibbs B.levels
  let cost := fun j => -Real.log (w j)
  have hw j : 0<w j := canonicalGibbs_pos B.levels j
  have upper j : w j ≤ 1 := (canonicalGibbs_summable B.levels).le_tsum j (fun k _ => (hw k).le) |>.trans_eq
    (canonicalGibbs_sum_one B.levels)
  have val j : cost j = β*(B.levels.energy j - canonicalFreeEnergy B.levels) := by
    have h := B.radial_gibbs_surprisal j
    change Real.negMulLog (w j) = w j * _ at h
    rw [Real.negMulLog_def] at h
    apply mul_left_cancel₀ (hw j).ne'
    dsimp [cost]
    linarith
  have nonneg i j : 0 ≤ a i j := sq_nonneg _
  have row i (hi : 0 < q i) : ∑' j, A i j = 1 := by
    have hs := B.hasSum_sector_expansion (e i) (mem i hi)
    have h := Complex.reCLM.hasSum ((innerSL ℂ (e i)).hasSum hs)
    have h₁ : HasSum (a i) 1 := by
      convert h using 1
      · funext j
        simp only [innerSL_apply_apply,inner_smul_right,Complex.reCLM_apply]
        rw [← inner_conj_symm (𝕜:=ℂ) (e i) (B.ψ j),mul_comm,Complex.conj_mul']
        simp [a,← Complex.ofReal_pow]
      · simp [inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one]
    rw [show (∑' j, A i j) = _ from (ENNReal.ofReal_tsum_of_nonneg (nonneg i) h₁.summable).symm,h₁.tsum_eq]
    simp
  have col j : ∑' i, A i j = 1 := by
    have h := Complex.reCLM.hasSum (e.hasSum_inner_mul_inner (B.ψ j) (B.ψ j))
    have h₁ : HasSum (fun i => a i j) 1 := by
      convert h using 1
      · funext i
        simp only [Complex.reCLM_apply]
        rw [← inner_conj_symm (𝕜:=ℂ) (e i) (B.ψ j),Complex.mul_conj]
        simp only [a,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
      · simp [inner_self_eq_norm_sq_to_K,B.ortho.norm_eq_one]
    rw [show (∑' i, A i j) = _ from (ENNReal.ofReal_tsum_of_nonneg (fun i => nonneg i j) h₁.summable).symm,h₁.tsum_eq]
    simp
  have ww : ∑' j, ENNReal.ofReal (w j) = 1 := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun j => (hw j).le) (canonicalGibbs_summable B.levels),
      canonicalGibbs_sum_one]; simp
  have out := measured_reference_entropy q w A hq (fun j => ⟨(hw j).le, upper j⟩) mass ww row col
    (fun _ j h => False.elim ((hw j).ne' h))
  simpa only [←ENNReal.ofReal_mul (hq _).1, A,←ENNReal.ofReal_mul (nonneg _ _),←val,
    cost, a] using out

/-- Let `T` be the Gibbs state localized by a smooth symmetric function `g` with `|g| ≤ 1` and
normalized, and let a trial state be given. Subtracting the variational principle for the trial
state bounds the energy of `T` by that of the trial state, plus the entropy difference, the
localization error `Σ |∇g|² / (2p)` and `-log p`, where `p` is the expectation of `g²`. -/
theorem GibbsCell.smooth_cutoff_vs_trial {ι : Type} (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (D : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x| ≤ 1) (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ) = g x)
    (hp : (B.truncatedLaw g) univ ≠ 0)
    (e : HilbertBasis ι ℂ (SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))) (q : ι → ℝ)
    (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) (mass : ∑' i, ENNReal.ofReal (q i) = 1)
    (mem : ∀ i, 0 < q i → e i ∈ B.trace.space _) :
    let T := B.radialSelectedOperator g g.continuous.measurable hg
    let p := ((B.truncatedLaw g) univ).toReal
    let F := canonicalFreeEnergy B.levels
    ∃ (J : Type) (u : HilbertBasis J ℂ (SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))) (s : J → ℝ),
      (∀ j, 0 ≤ s j ∧ T (u j) = (s j:ℂ) • u j) ∧ (∑' j, ENNReal.ofReal (s j)) = 1 ∧
      ENNReal.ofReal β * (∑' j, ENNReal.ofReal ((B.levels.energy j-F) *
        (inner ℂ (B.ψ j) (T (B.ψ j))).re)) +
          (∑' i, ENNReal.ofReal (Real.negMulLog (q i))) ≤
        (∑' j, ENNReal.ofReal (Real.negMulLog (s j))) + ENNReal.ofReal (-Real.log p) +
        ENNReal.ofReal (β * ((∑ i, ∑ a, ∫ x, (D.d i a x)^2 ∂B.configurationLaw) / (2*p))) +
        ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (B.ψ j) (e i)‖^2 *
          (q i * (β*(B.levels.energy j-F)))) := by
  intro T p F
  obtain ⟨J,u,s,hs,one,gate⟩ := B.smooth_postselection g D hg symm hp
  exact ⟨J,u,s,hs,one,add_le_add gate (B.trial_ensemble_variational e q hq mass mem)⟩

end ThermalCrystals.Interacting

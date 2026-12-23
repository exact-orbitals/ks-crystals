module

public import ThermalCrystals.GibbsRadialCutoffEnergy
public import ThermalCrystals.SmoothMultiplierKinetic

/-! The energy of the Gibbs state localized by a smooth symmetric function `g`, by the
localization formula: multiplying an eigenvector by `g` adds `½ Σ |∇g|² |ψ|²` to its energy. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

theorem truncated_eq_mult (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) :
    B.radialTruncatedEigenfunction g g.continuous.measurable hg n =
      SmoothMultiplier.mult (Λ.supercell l hl) g (B.ψ n) := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (SmoothMultiplier.mult_ae _ g _).symm

/-- For an eigenvector `ψₙ` and a smooth function `g`, the energy operator maps `v = g ψₙ` to a
vector `H` with `⟨v, H⟩ = Eₙ ‖v‖² + ½ ∫ |∇g|² |ψₙ|²`. -/
theorem GibbsCell.truncated_equation (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (G : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x| ≤ 1) (n : ℕ) :
    let S := Λ.supercell l hl
    let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg n
    ∃ (hv : sectorMemH2 S v) (H : SpaceSpinL2 S (M.q*l^3)),
      (∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3),
        H x = sectorKinOp S v hv x + (coulomb M l hl B.green x:ℂ)*v x) ∧
      (inner ℂ v H).re = B.levels.energy n*‖v‖^2 +
        (1/2:ℝ)*∑ i, ∑ a, ‖SmoothMultiplier.mult S (G.d i a) (B.ψ n)‖^2 := by
  intro S v
  let u := B.ψ n
  let c := SmoothMultiplier.correction S G u
  let E := B.levels.energy n
  let H := (E:ℂ) • v + c
  have eqv : v = SmoothMultiplier.mult S g u := truncated_eq_mult B g hg n
  obtain ⟨hgu,kg⟩ := SmoothMultiplier.graph_mult S G u (B.graph n)
  have hv : sectorMemH2 S v := eqv ▸ hgu
  have K : sectorKinOp S v hv = SmoothMultiplier.mult S g (sectorKinOp S u (B.graph n)) + c := by
    simpa only [eqv] using kg
  have hH : ∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3),
      H x = sectorKinOp S v hv x + (coulomb M l hl B.green x:ℂ)*v x := by
    have hK := Lp.coeFn_add (SmoothMultiplier.mult S g (sectorKinOp S u (B.graph n))) c
    rw [← K] at hK
    have vg : ⇑v =ᵐ[fermionConfigMeasure S (M.q*l^3)] fun x => (g x:ℂ)*u x := MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_add ((E:ℂ) • v) c,Lp.coeFn_smul (E:ℂ) v,hK,vg,
      SmoothMultiplier.mult_ae S g (sectorKinOp S u (B.graph n)),B.eigen n] with x ha hb hk hx hm he
    change sectorKinOp S u (B.graph n) x + (coulomb M l hl B.green x:ℂ)*u x = (E:ℂ)*u x at he
    change ((E:ℂ) • v + c) x = _
    rw [ha]
    change ((E:ℂ) • v) x + c x = _
    rw [hb,hk]
    change (E:ℂ)*v x + c x = (SmoothMultiplier.mult S g (sectorKinOp S u (B.graph n))) x + c x + _
    rw [hm,hx]
    linear_combination -(g x:ℂ)*he
  have pair := SmoothMultiplier.correction_pair S G u (B.graph n)
  refine ⟨hv,H,hH,?_⟩
  change (inner ℂ v ((E:ℂ) • v + c)).re = _
  have self : (inner ℂ v v).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
  rw [inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,self]
  congr 1
  rw [eqv]
  exact pair

/-- The energy of `g ψₙ` is `Eₙ ‖g ψₙ‖²` plus half the integral of `|∇g|² |ψₙ|²`. -/
theorem GibbsCell.radialCutoff_column_energy (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (G : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x| ≤ 1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ) = g x)
    (n : ℕ) (shift : ℝ) :
    let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg n
    HasSum (fun j => (B.levels.energy j-shift)*‖inner ℂ (B.ψ j) v‖^2)
      ((B.levels.energy n-shift)*‖v‖^2 +
        (1/2 : ℝ) * ∑ i, ∑ a, ‖SmoothMultiplier.mult _ (G.d i a) (B.ψ n)‖^2) := by
  intro v
  let S := Λ.supercell l hl
  obtain ⟨hv,H,hH,calcH⟩ := B.truncated_equation g G hg n
  have sector := B.radialTruncatedEigenfunction_member g g.continuous.measurable hg symm n
  let a := fun j => ‖inner ℂ (B.ψ j) v‖^2
  have expansion := B.hasSum_sector_expansion v sector
  have pairing (y) : HasSum (fun j => (inner ℂ (B.ψ j) v * inner ℂ y (B.ψ j)).re) (inner ℂ y v).re := by
    simpa only [Complex.reCLM_apply,innerSL_apply_apply,inner_smul_right] using
      Complex.reCLM.hasSum ((innerSL ℂ y).hasSum expansion)
  have mass : HasSum a (‖v‖^2) := by
    convert pairing v using 1
    · funext j
      rw [← inner_conj_symm (𝕜:=ℂ) v (B.ψ j),Complex.mul_conj]
      simp [a,Complex.normSq_eq_norm_sq,-Complex.ofReal_pow]
    · exact (inner_self_eq_norm_sq (𝕜:=ℂ) v).symm
  have energy : HasSum (fun j => a j * B.levels.energy j) (inner ℂ v H).re := by
    convert pairing H using 1
    · funext j
      rw [← inner_conj_symm (𝕜:=ℂ) H (B.ψ j), B.trial_graph_overlap v H hv hH,
        map_mul,Complex.conj_ofReal,mul_left_comm,mul_comm _ (starRingEnd ℂ _),Complex.conj_mul']
      simp [a,← Complex.ofReal_pow,mul_comm]
    · simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) H v)
  rw [calcH] at energy
  convert energy.sub (mass.mul_left shift) using 1
  · funext j
    dsimp only [a]
    ring
  · ring

/-- Every eigenvalue is at least the canonical free energy. -/
theorem energy_free_nonneg (B : GibbsCell M β l hl) (j : ℕ) :
    0 ≤ B.levels.energy j - canonicalFreeEnergy B.levels := by
  have hw := canonicalGibbs_pos B.levels j
  have le : canonicalGibbs B.levels j ≤ 1 := by
    rw [← canonicalGibbs_sum_one B.levels]
    exact (canonicalGibbs_summable B.levels).le_tsum j fun k _ => (canonicalGibbs_pos B.levels k).le
  have h := Real.negMulLog_nonneg hw.le le
  rw [B.radial_gibbs_surprisal] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hw)
    (B.temperature ▸ B.levels.beta_pos)

/-- The expected energy of the localized state above the free energy is the sum of the energies of
the original eigenstates and of the localization errors, both divided by `p`. -/
theorem GibbsCell.radialSelected_energy (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (G : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x| ≤ 1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ) = g x)
    (hp : (B.truncatedLaw g) univ ≠ 0) :
    let T := B.radialSelectedOperator g g.continuous.measurable hg
    let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg
    let p := ((B.truncatedLaw g) univ).toReal
    let e := fun n => B.levels.energy n - canonicalFreeEnergy B.levels
    let w := fun n => canonicalGibbs B.levels n / p
    let cost := fun n => (1/2 : ℝ)*∑ i, ∑ a, ‖SmoothMultiplier.mult _ (G.d i a) (B.ψ n)‖^2
    (∑' j, ENNReal.ofReal (e j * (inner ℂ (B.ψ j) (T (B.ψ j))).re)) =
      (∑' n, ENNReal.ofReal (w n * (e n*‖v n‖^2))) +
      ∑' n, ENNReal.ofReal (w n * cost n) := by
  intro T v p e w cost
  let a := fun n j => ‖inner ℂ (B.ψ j) (v n)‖^2
  have he := energy_free_nonneg B
  have hw (n) : 0 ≤ w n := div_nonneg (canonicalGibbs_pos B.levels n).le ENNReal.toReal_nonneg
  have hcost (n) : 0 ≤ cost n := by dsimp only [cost]; positivity
  have col (j) : HasSum (fun n => w n*(e j*a n j))
      (e j*(inner ℂ (B.ψ j) (T (B.ψ j))).re) := by
    have h := B.radialSelected_energy_cutoff g g.continuous.measurable hg hp {j} (canonicalFreeEnergy B.levels)
    simp only [Finset.sum_singleton] at h
    apply h.congr_fun
    intro n
    rw [norm_inner_symm (v n) (B.ψ j)]
    dsimp only [a,w,e,p]
    ring
  have row (n) : HasSum (fun j => w n*(e j*a n j)) (w n*(e n*‖v n‖^2 + cost n)) :=
    (B.radialCutoff_column_energy g G hg symm n (canonicalFreeEnergy B.levels)).mul_left (w n)
  have nonneg (n j) : 0 ≤ w n*(e j*a n j) := mul_nonneg (hw n) (mul_nonneg (he j) (sq_nonneg _))
  calc
    _ = ∑' j, ∑' n, ENNReal.ofReal (w n*(e j*a n j)) := by
      apply tsum_congr
      intro j
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => nonneg n j) (col j).summable,(col j).tsum_eq]
    _ = ∑' n, ∑' j, ENNReal.ofReal (w n*(e j*a n j)) := tsum_comm
    _ = ∑' n, (ENNReal.ofReal (w n*(e n*‖v n‖^2)) + ENNReal.ofReal (w n*cost n)) := by
      apply tsum_congr
      intro n
      rw [← ENNReal.ofReal_tsum_of_nonneg (nonneg n) (row n).summable,(row n).tsum_eq,mul_add,
        ENNReal.ofReal_add (mul_nonneg (hw n) (mul_nonneg (he n) (sq_nonneg _))) (mul_nonneg (hw n) (hcost n))]
    _ = _ := tsum_add

/-- The Gibbs average of `‖d ψₙ‖²` is the expectation of `d²` under the Gibbs law. -/
theorem GibbsCell.radialCutoff_derivative_expectation (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (d : SmoothMultiplier.Rep (M.q*l^3)) :
    let p := ((B.truncatedLaw g) univ).toReal
    HasSum (fun n => canonicalGibbs B.levels n / p *
      ‖SmoothMultiplier.mult (Λ.supercell l hl) d (B.ψ n)‖^2)
      ((∫ x, (d x)^2 ∂B.configurationLaw) / p) := by
  intro p
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  have h := B.bounded_observable (fun x => d x ^ 2) (d.continuous.measurable.pow_const 2)
    (C:=‖d‖^2) (fun x => ⟨sq_nonneg _,by
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg (d x)) (d.norm_coe_le_norm x) 2⟩)
  apply ((h.1.hasSum_iff.mpr h.2).div_const p).congr_fun
  intro n
  let v := SmoothMultiplier.mult (Λ.supercell l hl) d (B.ψ n)
  have hn := L2.inner_def (𝕜:=ℂ) v v
  simp_rw [inner_self_eq_norm_sq_to_K] at hn
  change ((‖v‖:ℂ)^2) = ∫ x, (‖v x‖:ℂ)^2 ∂μ at hn
  simp_rw [← Complex.ofReal_pow,integral_complex_ofReal] at hn
  have eqn : ‖v‖^2 = ∫ x, ‖B.ψ n x‖^2 * d x^2 ∂μ := by
    refine (Complex.ofReal_injective hn).trans (integral_congr_ae ?_)
    filter_upwards [SmoothMultiplier.mult_ae (Λ.supercell l hl) d (B.ψ n)] with x hx
    rw [show v x = (d x:ℂ)*B.ψ n x from hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
  change canonicalGibbs B.levels n / p * ‖v‖^2 = canonicalGibbs B.levels n * _ / p
  rw [eqn]
  ring

/-- The localization error is the expectation of `|∇g|²` divided by `2p`. -/
theorem GibbsCell.radialCutoff_mean_cost (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (G : SmoothMultiplier.Derivatives (Λ.supercell l hl) g) :
    let p := ((B.truncatedLaw g) univ).toReal
    HasSum (fun n => (canonicalGibbs B.levels n / p) *
        ((1/2:ℝ) * ∑ i, ∑ a, ‖SmoothMultiplier.mult _ (G.d i a) (B.ψ n)‖^2))
      ((∑ i, ∑ a, ∫ x, (G.d i a x)^2 ∂B.configurationLaw) / (2*p)) := by
  intro p
  have h := (hasSum_sum (s:=Finset.univ) (fun i _ => hasSum_sum (s:=Finset.univ)
    (fun a _ => B.radialCutoff_derivative_expectation g (G.d i a)))).mul_left (1/2:ℝ)
  convert h using 1
  · funext n
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro a _
    ring
  · simp only [← Finset.sum_div]
    dsimp only [p]
    ring

/-- The energy identity for the localized state, with the sum over eigenstates split into a finite
set and its complement. -/
theorem GibbsCell.radialSelected_localization (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (G : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x| ≤ 1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ) = g x)
    (hp : (B.truncatedLaw g) univ ≠ 0) (J : Finset ℕ) :
    let T := B.radialSelectedOperator g g.continuous.measurable hg
    let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg
    let p := ((B.truncatedLaw g) univ).toReal
    let e := fun j => B.levels.energy j - canonicalFreeEnergy B.levels
    let out := fun j => ENNReal.ofReal (e j*(inner ℂ (B.ψ j) (T (B.ψ j))).re)
    (∑ j ∈ J, out j) + (∑' j : ↥(J : Set ℕ)ᶜ, out j) =
      (∑' n, ENNReal.ofReal (canonicalGibbs B.levels n / p * (e n * ‖v n‖^2))) +
      ENNReal.ofReal ((∑ i, ∑ a, ∫ x, (G.d i a x)^2 ∂B.configurationLaw) / (2*p)) := by
  intro T v p e out
  rw [sum_add_tsum_compl]
  have h := B.radialSelected_energy g G hg symm hp
  have cost := B.radialCutoff_mean_cost g G
  rw [← cost.tsum_eq,ENNReal.ofReal_tsum_of_nonneg _ cost.summable]
  · exact h
  · intro n
    exact mul_nonneg (div_nonneg (canonicalGibbs_pos B.levels n).le ENNReal.toReal_nonneg)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _))

end ThermalCrystals.Interacting

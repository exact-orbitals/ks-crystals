module

public import ThermalCrystals.CountCalibratedReplacement
public import ThermalCrystals.GibbsSmoothCutoffComparison
public import ThermalCrystals.GibbsTrialPartition
public import ThermalCrystals.GibbsShortRangeLocalization
public import ThermalCrystals.SmearRadius
public import ThermalCrystals.GibbsKineticHeatTrace
public import ThermalCrystals.GreenOffPole
public import ThermalCrystals.NewtonPoint
public import ThermalCrystals.NewtonShellLaw
public import ThermalCrystals.GibbsFarFieldCollar
public import ThermalCrystals.SpectatorOneBodyHardy
public import ThermalCrystals.CountCalibratedNuclearField
public import ThermalCrystals.CountCalibratedEntropy

/-! # Energies of the Gibbs state, the postselected state and the trial

Every eigenvalue of the supercell Hamiltonian is at least half of its kinetic energy minus `A l³`,
so the Gibbs state has finite entropy and finite energy. The kinetic plus Coulomb energy of a
truncated eigenfunction `g ψ_n` is `E_n ‖g ψ_n‖²` plus half of `∑ ‖(∂g) ψ_n‖²`. Hence the energy of
the postselected state is finite and is the sum of these energies with the Gibbs weights. The
kinetic and the Coulomb estimate for the trial are stated relative to it. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Interacting
open RadialCountCutoff Crowding

variable {Λ : Lattice}

/-! ### Finite energy of the Gibbs state -/

/-- **Stability of each level.** There is a constant `A` for the motif such that every eigenvalue
is at least half of its kinetic energy minus `A l³`. -/
theorem gibbs_level_stability (Λ : Lattice) (M : NeutralMotif Λ) :
    ∃ A : ℝ, ∀ l (hl : 1 ≤ l) β (B : GibbsCell M β l hl) j,
      (1/2:ℝ)*B.levelKineticEnergy j - A*(l:ℝ)^3 ≤ B.levels.energy j := by
  obtain ⟨δ, a, η, hη, hδ, sep, small, small'⟩ := exists_smear_radius Λ (d := 1) one_pos
  obtain ⟨G₁, h₁, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨A, hA⟩ := short_stability_of_green M η h₁ hη hδ sep small
  refine ⟨A, fun l hl β B j => ?_⟩
  have h := hA l hl β B j
  have hd : 0 ≤ B.levelDirichletEnergy η j :=
    integral_nonneg fun x => div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  linarith

private theorem negMulLog_le_two_sqrt {c : ℝ} (hc : 0 ≤ c) : Real.negMulLog c ≤ 2 * Real.sqrt c := by
  rcases hc.eq_or_lt with h | h
  · subst h; simp
  have s0 : 0 < Real.sqrt c := Real.sqrt_pos.mpr h
  have hlog : Real.log c = 2 * Real.log (Real.sqrt c) := by
    rw [← Real.log_rpow s0, Real.rpow_two, Real.sq_sqrt hc]
  have key := Real.one_sub_inv_le_log_of_pos s0
  rw [Real.negMulLog, hlog]
  have cs : c / Real.sqrt c = Real.sqrt c := by
    rw [div_eq_iff s0.ne']; exact (Real.mul_self_sqrt hc).symm
  have h1 : -c * (2 * Real.log (Real.sqrt c)) ≤ -c * (2 * (1 - (Real.sqrt c)⁻¹)) := by nlinarith
  have h2 : -c * (2 * (1 - (Real.sqrt c)⁻¹)) = 2 * (c / Real.sqrt c) - 2*c := by ring
  rw [cs] at h2
  linarith

variable {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The entropy of the Gibbs state is finite. -/
theorem GibbsCell.gibbs_entropy_summable (B : GibbsCell M β l hl) :
    Summable (fun j => Real.negMulLog (canonicalGibbs B.levels j)) := by
  obtain ⟨A, stab⟩ := gibbs_level_stability Λ M
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  obtain ⟨C, _, heat⟩ := canonical_diagonal_kinetic_heat Λ (t := β/4) (by positivity)
  have hk := (heat M l hl β B).1
  have Z := canonicalPartition_pos B.levels
  have hs : Summable (fun j => 2 * (Real.sqrt (canonicalPartition B.levels))⁻¹ *
      (Real.exp (β*A*(l:ℝ)^3/2) * Real.exp (-(β/4*B.levelKineticEnergy j)))) :=
    (hk.mul_left _).mul_left _
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hs
  · have hw := canonicalGibbs_pos B.levels j
    have le : canonicalGibbs B.levels j ≤ 1 := by
      rw [← canonicalGibbs_sum_one B.levels]
      exact (canonicalGibbs_summable B.levels).le_tsum j fun k _ => (canonicalGibbs_pos B.levels k).le
    exact Real.negMulLog_nonneg hw.le le
  · refine (negMulLog_le_two_sqrt (canonicalGibbs_pos B.levels j).le).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hc : canonicalGibbs B.levels j = Real.exp (-β * B.levels.energy j) / canonicalPartition B.levels := by
      rw [canonicalGibbs, B.temperature]
    rw [hc, Real.sqrt_div' _ Z.le, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← Real.exp_add, show Real.sqrt (Real.exp (-β * B.levels.energy j)) =
      Real.exp (-β * B.levels.energy j / 2) by
        rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf]
    apply Real.exp_le_exp.mpr
    have := stab l hl β B j
    unfold GibbsCell.levelKineticEnergy at this ⊢
    nlinarith

/-- The energy of the Gibbs state relative to its free energy, `∑ c_j (E_j - F)`, is summable. -/
theorem GibbsCell.free_energy_summable (B : GibbsCell M β l hl) :
    Summable (fun j => canonicalGibbs B.levels j * (B.levels.energy j - canonicalFreeEnergy B.levels)) := by
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  refine (B.gibbs_entropy_summable.div_const β).congr fun j => ?_
  rw [B.radial_gibbs_surprisal j]
  field_simp

/-! ### Energies on the operator domain -/

/-- On the `H²` domain, the kinetic form plus the Coulomb integral is `Re ⟨u, H u⟩`, and the
Coulomb energy density is integrable. -/
theorem graph_form_split {S : Lattice} {N : ℕ} (V : SectorConfig N → ℝ) (u H : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u)
    (hH : ∀ᵐ x ∂fermionConfigMeasure S N, H x = sectorKinOp S u hu x + (V x : ℂ) * u x) :
    Integrable (fun x => V x * ‖u x‖^2) (fermionConfigMeasure S N) ∧
      (sectorKin S u u).re + (∫ x, V x * ‖u x‖^2 ∂fermionConfigMeasure S N) = (inner ℂ u H).re := by
  let μ := fermionConfigMeasure S N
  let T := sectorKinOp S u hu
  let d (x : SectorConfig N) := (inner ℂ (u x) (H x)).re
  let t (x : SectorConfig N) := (inner ℂ (u x) (T x)).re
  have hd : Integrable d μ := (L2.integrable_inner (𝕜 := ℂ) u H).re
  have ht : Integrable t μ := (L2.integrable_inner (𝕜 := ℂ) u T).re
  have eqn : (fun x => V x * ‖u x‖^2) =ᵐ[μ] fun x => d x - t x := by
    filter_upwards [hH] with x hx
    have sq : (inner ℂ (u x) (u x)).re = ‖u x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (u x)
    change _ = (inner ℂ (u x) (H x)).re - (inner ℂ (u x) (T x)).re
    rw [hx]
    change _ = (inner ℂ (u x) (T x + (V x : ℂ) • u x)).re - _
    simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, sq]
    ring
  have hD : (∫ x, d x ∂μ) = (inner ℂ u H).re := integral_re (L2.integrable_inner (𝕜 := ℂ) u H)
  have kin : (∫ x, t x ∂μ) = (sectorKin S u u).re := by
    calc
      _ = (inner ℂ u T).re := integral_re (L2.integrable_inner (𝕜 := ℂ) u T)
      _ = _ := congrArg Complex.re (sectorKin_eq_inner_kinOp S u u hu.memH1 hu).symm
  refine ⟨(hd.sub ht).congr eqn.symm, ?_⟩
  rw [integral_congr_ae eqn, integral_sub hd ht, hD, kin]
  ring

/-- **The localization formula for one level.** The kinetic plus Coulomb energy of `g ψ_n` is `E_n
‖g ψ_n‖²` plus half of the sum of the squared norms of `(∂g) ψ_n`. -/
theorem GibbsCell.level_truncated_form (B : GibbsCell M β l hl)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (G : SmoothMultiplier.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x| ≤ 1) (n : ℕ) :
    let S := Λ.supercell l hl
    let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg n
    Integrable (fun x => coulomb M l hl B.green x * ‖v x‖^2) (fermionConfigMeasure S (M.q*l^3)) ∧
      (sectorKin S v v).re + (∫ x, coulomb M l hl B.green x * ‖v x‖^2 ∂fermionConfigMeasure S (M.q*l^3)) =
        B.levels.energy n * ‖v‖^2 + (1/2:ℝ) * ∑ i, ∑ a, ‖SmoothMultiplier.mult S (G.d i a) (B.ψ n)‖^2 := by
  intro S v
  obtain ⟨hv, H, hH, pair⟩ := B.truncated_equation g G hg n
  obtain ⟨hi, split⟩ := graph_form_split (coulomb M l hl B.green) v H hv hH
  exact ⟨hi, split.trans pair⟩

theorem GibbsCell.radialTruncatedEigenfunction_norm_le (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) : ‖B.radialTruncatedEigenfunction g hm hg n‖ ≤ 1 := by
  refine le_trans ?_ (B.ortho.norm_eq_one n).le
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [MemLp.coeFn_toLp (μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3))
    (p := 2) (f := fun x => (g x : ℂ) * B.ψ n x) (by
      apply (Lp.memLp (B.ψ n)).mono ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _))
      filter_upwards with x
      change ‖(g x:ℂ)*B.ψ n x‖ ≤ ‖B.ψ n x‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg x))] with x hx
  change ‖(B.radialTruncatedEigenfunction g hm hg n) x‖ ≤ _
  unfold GibbsCell.radialTruncatedEigenfunction
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg x)

/-! ### Kinetic and Coulomb energies in a window -/

namespace CountWindow
variable {W : ℝ} (D : CountWindow M β W)

/-- The kinetic energy of a vector. -/
def kinForm (f : SpaceSpinL2 D.S D.N) : ℝ := (sectorKin D.S f f).re

/-- The Coulomb energy of a vector. -/
def coulForm (f : SpaceSpinL2 D.S D.N) : ℝ :=
  ∫ x, coulomb M D.l D.hl D.B.green x * ‖f x‖^2 ∂fermionConfigMeasure D.S D.N

end CountWindow

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} (w : CalibratedWindow d M β)

/-- **The energy of the postselected state** is finite. It is `β / p` times the sum of the kinetic
and Coulomb energies of the truncated eigenfunctions with the Gibbs weights, relative to the free
energy. -/
theorem postEnergy_real :
    w.D.postEnergy ≠ ⊤ ∧
    Summable (fun n => canonicalGibbs w.D.B.levels n *
      (w.D.kinForm (w.D.level n) + w.D.coulForm (w.D.level n))) ∧
    w.D.postEnergy.toReal = β / w.D.p * ((∑' n, canonicalGibbs w.D.B.levels n *
      (w.D.kinForm (w.D.level n) + w.D.coulForm (w.D.level n))) -
        canonicalFreeEnergy w.D.B.levels * w.D.p) := by
  set D := w.D
  set B := D.B
  set F := canonicalFreeEnergy B.levels
  set c := canonicalGibbs B.levels
  set pg := ((B.truncatedLaw D.cutoff) univ).toReal
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  have pe : pg = D.p := B.cutoffMass_eq _ D.cutoff.continuous.measurable
  have finite : (B.truncatedLaw D.cutoff) univ ≠ ⊤ :=
    ((B.truncatedLaw_le D.cutoff_le univ).trans_lt (measure_lt_top _ _)).ne
  have ppos : 0 < pg := ENNReal.toReal_pos w.hp finite
  set v := D.level
  let e := fun n => B.levels.energy n - F
  let cost := fun n => (1/2 : ℝ)*∑ i, ∑ a, ‖SmoothMultiplier.mult D.S (w.J.d i a) (B.ψ n)‖^2
  let a := fun n => c n / pg * (e n * ‖v n‖^2)
  let b := fun n => c n / pg * cost n
  have he n : 0 ≤ e n := energy_free_nonneg B n
  have hc n : 0 ≤ c n := (canonicalGibbs_pos _ n).le
  have ha n : 0 ≤ a n := mul_nonneg (div_nonneg (hc n) ppos.le) (mul_nonneg (he n) (sq_nonneg _))
  have hb n : 0 ≤ b n := mul_nonneg (div_nonneg (hc n) ppos.le) (by positivity)
  have sa : Summable a := by
    refine Summable.of_nonneg_of_le ha (fun n => ?_) (B.free_energy_summable.div_const pg)
    have v1 : ‖v n‖^2 ≤ 1 := by
      have h : ‖v n‖ ≤ 1 := B.radialTruncatedEigenfunction_norm_le D.cutoff D.cutoff.continuous.measurable D.cutoff_le n
      nlinarith [norm_nonneg (v n)]
    calc a n ≤ c n / pg * (e n * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v1 (he n)) (div_nonneg (hc n) ppos.le)
      _ = c n * e n / pg := by ring
  have hbs := B.radialCutoff_mean_cost D.cutoff w.J
  have sb : Summable b := hbs.summable
  have sel : (∑' j, ENNReal.ofReal ((B.levels.energy j - F) * (inner ℂ (B.ψ j) (D.T (B.ψ j))).re)) =
      (∑' n, ENNReal.ofReal (a n)) + ∑' n, ENNReal.ofReal (b n) := by
    have h := B.radialSelected_energy D.cutoff w.J D.cutoff_le w.sym w.hp
    exact h
  have post : D.postEnergy = ENNReal.ofReal (β * ((∑' n, a n) + ∑' n, b n)) := by
    change ENNReal.ofReal β * (∑' j, ENNReal.ofReal ((B.levels.energy j - F) *
      (inner ℂ (B.ψ j) (D.T (B.ψ j))).re)) = _
    rw [sel, ← ENNReal.ofReal_tsum_of_nonneg ha sa, ← ENNReal.ofReal_tsum_of_nonneg hb sb,
      ← ENNReal.ofReal_add (tsum_nonneg ha) (tsum_nonneg hb), ← ENNReal.ofReal_mul hβ.le]
  have level n : c n * (D.kinForm (v n) + D.coulForm (v n)) = pg * (a n + b n) + F * (c n * ‖v n‖^2) := by
    have h := (B.level_truncated_form D.cutoff w.J D.cutoff_le n).2
    change D.kinForm (v n) + D.coulForm (v n) = B.levels.energy n * ‖v n‖^2 + cost n at h
    rw [h]
    simp only [a, b, e]
    field_simp
    ring
  have trace := B.radialKetTrace D.cutoff D.cutoff.continuous.measurable D.cutoff_le w.hp
  have tr' : HasSum (fun n => c n * ‖v n‖^2) pg := by
    have h := trace.mul_left pg
    rw [mul_one] at h
    refine h.congr_fun fun n => ?_
    change c n * ‖v n‖^2 = pg * (c n / pg * ‖v n‖^2)
    field_simp
  have sum : HasSum (fun n => c n * (D.kinForm (v n) + D.coulForm (v n)))
      (pg * ((∑' n, a n) + ∑' n, b n) + F * pg) := by
    have h := ((sa.hasSum.add sb.hasSum).mul_left pg).add (tr'.mul_left F)
    exact h.congr_fun fun n => level n
  refine ⟨by rw [post]; exact ENNReal.ofReal_ne_top, sum.summable, ?_⟩
  rw [post, ENNReal.toReal_ofReal (mul_nonneg hβ.le (add_nonneg (tsum_nonneg ha) (tsum_nonneg hb))),
    sum.tsum_eq, ← pe]
  field_simp
  ring

/-- The kinetic energies of the truncated eigenfunctions are summable with the Gibbs weights. -/
theorem level_kinetic_summable :
    Summable (fun n => canonicalGibbs w.D.B.levels n * w.D.kinForm (w.D.level n)) := by
  set D := w.D
  have hβ : 0 < β := D.B.temperature ▸ D.B.levels.beta_pos
  obtain ⟨_, hk⟩ := gibbs_mean_kinetic_le M hβ
  have hs := (hk D.l D.hl D.B).1
  let Db := ∑ i, ∑ j, ‖w.J.d i j‖
  have hD (i : Fin D.N) (j : Fin 3) (x : SectorConfig D.N) : ‖w.J.d i j x‖ ≤ Db := by
    have h1 : ‖w.J.d i j x‖ ≤ ‖w.J.d i j‖ := (w.J.d i j).norm_coe_le_norm x
    have h2 : ‖w.J.d i j‖ ≤ ∑ j', ‖w.J.d i j'‖ :=
      Finset.single_le_sum (f := fun j' => ‖w.J.d i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j', ‖w.J.d i j'‖ ≤ Db :=
      Finset.single_le_sum (f := fun i' => ∑ j', ‖w.J.d i' j'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  have Db0 : 0 ≤ Db := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have each (n : ℕ) (i : Fin D.N) (j : Fin 3) :
      ‖hardySectorGradient D.S (D.level n) i j‖^2 ≤
        2*Db^2 + 2*‖hardySectorGradient D.S (D.B.ψ n) i j‖^2 := by
    set h := hardySectorGradient D.S (D.B.ψ n) i j
    have le : ‖hardySectorGradient D.S (D.level n) i j‖ ≤ ‖(Db:ℂ) • D.B.ψ n‖ + ‖h‖ := by
      have hp := (SmoothMultiplier.directional_product D.S w.J (D.B.ψ n) (D.B.graph n) i j).1
      have eq : hardySectorGradient D.S (D.level n) i j =
          SmoothMultiplier.mult D.S (w.J.d i j) (D.B.ψ n) + SmoothMultiplier.mult D.S D.cutoff h := by
        simp only [CountWindow.level]
        rw [w.truncatedEigenfunction_eq_mult]
        exact hp
      rw [eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · apply Lp.norm_le_norm_of_ae_le
        filter_upwards [SmoothMultiplier.mult_ae D.S (w.J.d i j) (D.B.ψ n),
          Lp.coeFn_smul (Db:ℂ) (D.B.ψ n)] with x h1 h2
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg Db0]
        exact mul_le_mul_of_nonneg_right (hD i j x) (norm_nonneg _)
      · apply Lp.norm_le_norm_of_ae_le
        filter_upwards [SmoothMultiplier.mult_ae D.S D.cutoff h] with x h1
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (D.cutoff_le x)
    have n1 : ‖(Db:ℂ) • D.B.ψ n‖ = Db := by
      rw [norm_smul, D.B.ortho.norm_eq_one n, mul_one, Complex.norm_real, Real.norm_of_nonneg Db0]
    rw [n1] at le
    have g0 := norm_nonneg (hardySectorGradient D.S (D.level n) i j)
    nlinarith [sq_nonneg (Db - ‖h‖), norm_nonneg h]
  have tot (n : ℕ) : D.kinForm (D.level n) =
      (1/2:ℝ) * ∑ i, ∑ j, ‖hardySectorGradient D.S (D.level n) i j‖^2 := by
    have h := hardySectorGradient_total D.S (D.level n) (w.truncatedEigenfunction_memH1 n)
    simp only [CountWindow.kinForm]
    linarith
  have tot' (n : ℕ) : ∑ i, ∑ j, ‖hardySectorGradient D.S (D.B.ψ n) i j‖^2 =
      2 * D.B.levelKineticEnergy n := hardySectorGradient_total D.S _ (D.B.graph n).memH1
  have bound (n : ℕ) : canonicalGibbs D.B.levels n * D.kinForm (D.level n) ≤
      ((D.N:ℝ) * 3 * Db^2) * canonicalGibbs D.B.levels n +
        2 * (canonicalGibbs D.B.levels n * D.B.levelKineticEnergy n) := by
    have hc := (canonicalGibbs_pos D.B.levels n).le
    have k : D.kinForm (D.level n) ≤ (D.N:ℝ) * 3 * Db^2 + 2 * D.B.levelKineticEnergy n := by
      rw [tot, ← tot']
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each n i j
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
      linarith
    nlinarith
  have nonneg (n : ℕ) : 0 ≤ canonicalGibbs D.B.levels n * D.kinForm (D.level n) := by
    refine mul_nonneg (canonicalGibbs_pos _ n).le ?_
    rw [tot n]; positivity
  exact Summable.of_nonneg_of_le nonneg bound
    (((canonicalGibbs_summable D.B.levels).mul_left _).add (hs.mul_left 2))

end CalibratedWindow

/-! ### The kinetic and the Coulomb estimate for the trial -/

section Readout
variable {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ)

/-- **The kinetic estimate for the trial.** In every calibrated window the kinetic energy of the
trial is at most that of the postselected state, minus the kinetic energy of its inside electrons,
plus the kinetic bound `w.trial.blobKinetic` of the new inside orbitals. All three are multiplied
by the postselected mass `p`. -/
def CalibratedTrialKinetic : Prop :=
  ∀ w : CalibratedWindow d M β,
    Summable (fun i => w.trial.q i * w.D.kinForm (w.trial.e i)) ∧
    w.D.p * (∑' i, w.trial.q i * w.D.kinForm (w.trial.e i)) ≤
      (∑' n, canonicalGibbs w.D.B.levels n * w.D.kinForm (w.D.level n)) -
        w.D.insideKinetic + w.trial.bumpKinetic

/-- **The Coulomb estimate for the trial.** In every calibrated window the change of the classical
Coulomb energy is integrable, and the Coulomb energy of the trial, multiplied by `p`, is at most
that of the postselected state plus the expected change plus `CE(A,r) K^{3/2} p`. -/
def CalibratedTrialCoulomb (CE : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β,
    Integrable w.trial.coulomb w.D.ν ∧
    Summable (fun i => w.trial.q i * w.D.coulForm (w.trial.e i)) ∧
    w.D.p * (∑' i, w.trial.q i * w.D.coulForm (w.trial.e i)) ≤
      (∑' n, canonicalGibbs w.D.B.levels n * w.D.coulForm (w.D.level n)) +
        (∫ x, w.trial.coulomb x ∂w.D.ν) + CE w.D.A w.D.r * w.D.K^(3/2:ℝ) * w.D.p

end Readout

end ThermalCrystals.Interacting

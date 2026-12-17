import ThermalCrystals.SharedCountCalibratedReplacement
import ThermalCrystals.GibbsSmoothGateComparison
import ThermalCrystals.GibbsTrialPartition
import ThermalCrystals.GibbsShortRangeLocalization
import ThermalCrystals.PhysicalSmearChoice
import ThermalCrystals.GibbsKineticHeatTrace
import ThermalCrystals.ThermalGreenLocalInput
import ThermalCrystals.NewtonPoint
import ThermalCrystals.NewtonShellLaw
import ThermalCrystals.WarmLatticeClosure

/-!
# The energy readout of the calibrated trial

`CalibratedEnergyReadout` says that, per accepted mass, the energy of the
calibrated trial in the actual Gibbs eigenbasis exceeds the postselected energy
by at most the gated classical Coulomb change, minus the inside kinetic energy,
plus the blob kinetic envelope, plus a `K^{3/2}` remainder; and that both
energies are finite and the Coulomb change integrable.

This file splits the readout into its spectral bookkeeping, which is proved
here, and three statements about the trial itself.

Proved:

* `gibbs_level_stability`: every physical eigenvalue is at least half its
  kinetic energy minus `A l³` (from `short_stability_of_green`, with all three
  Green laws now proved).
* `GibbsCell.gibbs_entropy_summable`, `GibbsCell.free_energy_summable`: the
  canonical Gibbs state has finite entropy and finite energy above the free
  energy (stability plus the kinetic heat trace).
* `graph_form_split`: on the graph domain, kinetic form plus Coulomb integral
  is the real part of `⟨u, H u⟩`.
* `GibbsCell.level_gated_form`: the IMS identity for each gated Gibbs level:
  kinetic plus Coulomb energy of `g ψ_n` is `E_n ‖g ψ_n‖² + ½ Σ ‖(∂g) ψ_n‖²`.
* `CalibratedWindow.postEnergy_real`: the postselected energy is finite and
  equals `β/p · (Σ c_n (kinetic + Coulomb of g ψ_n) - F p)`.

Open, one named statement per missing estimate, all about the calibrated
trial of each window:

* `CalibratedTrialGraph`: every occupied trial eigenvector is in the H²
  graph domain of the physical Hamiltonian.
* `CalibratedTrialKinetic`: the trial kinetic energy is at most the old gated
  kinetic energy minus its inside part plus the blob kinetic envelope.
* `CalibratedTrialCoulomb CE`: the trial Coulomb energy is at most the old
  gated Coulomb energy plus the gated classical Coulomb change plus
  `CE(A,r) K^{3/2} p`, and the classical change is integrable.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate BlobBudget

variable {Λ : Lattice}

/-! ### Finite energy of the physical Gibbs state -/

/-- **Per-level stability.** One constant `A` for the motif such that every
physical eigenvalue is at least half its kinetic energy minus `A l³`. -/
theorem gibbs_level_stability (Λ : Lattice) (M : NeutralMotif Λ) :
    ∃ A : ℝ, ∀ l (hl : 1 ≤ l) β (B : GibbsCell M β l hl) j,
      (1/2:ℝ)*B.levelKineticEnergy j - A*(l:ℝ)^3 ≤ B.levels.energy j := by
  obtain ⟨δ, a, η, hη, hδ, sep, small, small'⟩ := physical_smear_geometry Λ (d := 1) one_pos
  obtain ⟨G₁, h₁, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨A, hA⟩ := short_stability_of_green M η h₁ hη hδ sep small small' newtonEnclosedMassLaw
    euclidean_newton_poisson (green_off_pole_of_weyl euclidean_harmonic_weyl euclidean_newton_poisson)
  refine ⟨A, fun l hl β B j => ?_⟩
  have h := hA l hl β B 0 j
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

/-- **Finite Gibbs entropy.** The Shannon entropy of the canonical weights of
every physical Gibbs state is finite. -/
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

/-- **Finite Gibbs energy.** `Σ c_j (E_j - F)` is summable for every physical
Gibbs state. -/
theorem GibbsCell.free_energy_summable (B : GibbsCell M β l hl) :
    Summable (fun j => canonicalGibbs B.levels j * (B.levels.energy j - canonicalFreeEnergy B.levels)) := by
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  refine (B.gibbs_entropy_summable.div_const β).congr fun j => ?_
  rw [B.radial_gibbs_surprisal j]
  field_simp

/-! ### Graph-domain forms and the eigen-expansion -/

/-- On the graph domain, kinetic form plus Coulomb integral is `Re ⟨u, H u⟩`,
and the Coulomb density is integrable. -/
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

/-- **IMS identity for one gated level.** The gated Gibbs level `g ψ_n` is in
the graph domain; its Coulomb density is integrable, and its kinetic plus
Coulomb energy is `E_n ‖g ψ_n‖²` plus the localization cost. -/
theorem GibbsCell.level_gated_form (B : GibbsCell M β l hl)
    (g : GateKinetic.Rep (M.q*l^3)) (G : GateKinetic.Derivatives (Λ.supercell l hl) g)
    (hg : ∀ x, |g x| ≤ 1) (n : ℕ) :
    let S := Λ.supercell l hl
    let v := B.radialGatedKet g g.continuous.measurable hg n
    Integrable (fun x => coulomb M l hl B.green x * ‖v x‖^2) (fermionConfigMeasure S (M.q*l^3)) ∧
      (sectorKin S v v).re + (∫ x, coulomb M l hl B.green x * ‖v x‖^2 ∂fermionConfigMeasure S (M.q*l^3)) =
        B.levels.energy n * ‖v‖^2 + (1/2:ℝ) * ∑ i, ∑ a, ‖GateKinetic.mult S (G.d i a) (B.ψ n)‖^2 := by
  intro S v
  let u := B.ψ n
  let c := GateKinetic.correction S G u
  let E := B.levels.energy n
  let H := (E:ℂ) • v + c
  have eqv : v = GateKinetic.mult S g u := PhysicalBoundary.gated_eq_mult B g hg n
  obtain ⟨hgu, kg⟩ := GateKinetic.graph_mult S G u (B.graph n)
  have hv : sectorMemH2 S v := eqv ▸ hgu
  have K : sectorKinOp S v hv = GateKinetic.mult S g (sectorKinOp S u (B.graph n)) + c := by
    simpa only [eqv] using kg
  have hH : ∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3),
      H x = sectorKinOp S v hv x + (coulomb M l hl B.green x:ℂ)*v x := by
    have hK := Lp.coeFn_add (GateKinetic.mult S g (sectorKinOp S u (B.graph n))) c
    rw [← K] at hK
    have vg : ⇑v =ᵐ[fermionConfigMeasure S (M.q*l^3)] fun x => (g x:ℂ)*u x := MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_add ((E:ℂ) • v) c, Lp.coeFn_smul (E:ℂ) v, hK, vg,
      GateKinetic.mult_ae S g (sectorKinOp S u (B.graph n)), B.eigen n] with x ha hb hk hx hm he
    change sectorKinOp S u (B.graph n) x + (coulomb M l hl B.green x:ℂ)*u x = (E:ℂ)*u x at he
    change ((E:ℂ) • v + c) x = _
    rw [ha]
    change ((E:ℂ) • v) x + c x = _
    rw [hb, hk]
    change (E:ℂ)*v x + c x = (GateKinetic.mult S g (sectorKinOp S u (B.graph n))) x + c x + _
    rw [hm, hx]
    linear_combination -(g x:ℂ)*he
  obtain ⟨hi, split⟩ := graph_form_split (coulomb M l hl B.green) v H hv hH
  refine ⟨hi, ?_⟩
  rw [split]
  have pair := GateKinetic.correction_pair S G u (B.graph n)
  change (inner ℂ v ((E:ℂ) • v + c)).re = _
  have self : (inner ℂ v v).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, self]
  congr 1
  rw [eqv]
  exact pair

theorem GibbsCell.radialGatedKet_norm_le (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1) (n : ℕ) : ‖B.radialGatedKet g hm hg n‖ ≤ 1 := by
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
  change ‖(B.radialGatedKet g hm hg n) x‖ ≤ _
  unfold GibbsCell.radialGatedKet
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg x)


/-! ### The window forms -/

namespace CountWindow
variable {W : ℝ} (D : CountWindow M β W)

/-- The gated Gibbs level `g ψ_n` of the window. -/
def level (n : ℕ) : SpaceSpinL2 D.S D.N := D.B.radialGatedKet D.gate D.gate.continuous.measurable D.gate_le n

/-- The kinetic energy of a state: the real part of the physical kinetic form. -/
def kinForm (f : SpaceSpinL2 D.S D.N) : ℝ := (sectorKin D.S f f).re

/-- The Coulomb energy of a state in the configuration-dependent Ewald potential
of the window's Gibbs state. -/
def coulForm (f : SpaceSpinL2 D.S D.N) : ℝ :=
  ∫ x, coulomb M D.l D.hl D.B.green x * ‖f x‖^2 ∂fermionConfigMeasure D.S D.N

end CountWindow

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} (w : CalibratedWindow d M β)

/-- **The postselected energy through the IMS identity.** It is finite, and
`β/p` times the Gibbs-weighted kinetic plus Coulomb energy of the gated levels,
minus the free energy. -/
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
  set pg := ((B.radialGateLaw D.gate) univ).toReal
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  have pe : pg = D.p := B.gateMass_eq _ D.gate.continuous.measurable
  have finite : (B.radialGateLaw D.gate) univ ≠ ⊤ :=
    ((B.radialGateLaw_le D.gate_le univ).trans_lt (measure_lt_top _ _)).ne
  have ppos : 0 < pg := ENNReal.toReal_pos w.hp finite
  set v := D.level
  let e := fun n => B.levels.energy n - F
  let cost := fun n => (1/2 : ℝ)*∑ i, ∑ a, ‖GateKinetic.mult D.S (w.J.d i a) (B.ψ n)‖^2
  let a := fun n => c n / pg * (e n * ‖v n‖^2)
  let b := fun n => c n / pg * cost n
  have he n : 0 ≤ e n := energy_free_nonneg B n
  have hc n : 0 ≤ c n := (canonicalGibbs_pos _ n).le
  have ha n : 0 ≤ a n := mul_nonneg (div_nonneg (hc n) ppos.le) (mul_nonneg (he n) (sq_nonneg _))
  have hb n : 0 ≤ b n := mul_nonneg (div_nonneg (hc n) ppos.le) (by positivity)
  have sa : Summable a := by
    refine Summable.of_nonneg_of_le ha (fun n => ?_) (B.free_energy_summable.div_const pg)
    have v1 : ‖v n‖^2 ≤ 1 := by
      have h : ‖v n‖ ≤ 1 := B.radialGatedKet_norm_le D.gate D.gate.continuous.measurable D.gate_le n
      nlinarith [norm_nonneg (v n)]
    calc a n ≤ c n / pg * (e n * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v1 (he n)) (div_nonneg (hc n) ppos.le)
      _ = c n * e n / pg := by ring
  have hbs := B.radialGate_mean_cost D.gate w.J
  have sb : Summable b := hbs.summable
  have sel : (∑' j, ENNReal.ofReal ((B.levels.energy j - F) * (inner ℂ (B.ψ j) (D.T (B.ψ j))).re)) =
      (∑' n, ENNReal.ofReal (a n)) + ∑' n, ENNReal.ofReal (b n) := by
    have h := B.radialSelected_energy D.gate w.J D.gate_le w.sym w.hp
    exact h
  have post : D.postEnergy = ENNReal.ofReal (β * ((∑' n, a n) + ∑' n, b n)) := by
    change ENNReal.ofReal β * (∑' j, ENNReal.ofReal ((B.levels.energy j - F) *
      (inner ℂ (B.ψ j) (D.T (B.ψ j))).re)) = _
    rw [sel, ← ENNReal.ofReal_tsum_of_nonneg ha sa, ← ENNReal.ofReal_tsum_of_nonneg hb sb,
      ← ENNReal.ofReal_add (tsum_nonneg ha) (tsum_nonneg hb), ← ENNReal.ofReal_mul hβ.le]
  have level n : c n * (D.kinForm (v n) + D.coulForm (v n)) = pg * (a n + b n) + F * (c n * ‖v n‖^2) := by
    have h := (B.level_gated_form D.gate w.J D.gate_le n).2
    change D.kinForm (v n) + D.coulForm (v n) = B.levels.energy n * ‖v n‖^2 + cost n at h
    rw [h]
    simp only [a, b, e]
    field_simp
    ring
  have trace := B.radialKetTrace D.gate D.gate.continuous.measurable D.gate_le w.hp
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

/-- **Finite gated kinetic energy.** The Gibbs-weighted kinetic energy of the
gated levels is summable: by the product rule each is at most `3 N D²` plus
twice the level kinetic energy, which is Gibbs-summable
(`physical_mean_kinetic`). -/
theorem level_kinetic_summable :
    Summable (fun n => canonicalGibbs w.D.B.levels n * w.D.kinForm (w.D.level n)) := by
  set D := w.D
  have hβ : 0 < β := D.B.temperature ▸ D.B.levels.beta_pos
  obtain ⟨_, hk⟩ := physical_mean_kinetic M hβ newtonEnclosedMassLaw euclidean_newton_poisson
    euclidean_harmonic_weyl (fun _ _ => 0)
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
      have hp := (GateKinetic.directional_product D.S w.J (D.B.ψ n) (D.B.graph n) i j).1
      have eq : hardySectorGradient D.S (D.level n) i j =
          GateKinetic.mult D.S (w.J.d i j) (D.B.ψ n) + GateKinetic.mult D.S D.gate h := by
        simp only [CountWindow.level]
        rw [w.gatedKet_eq_mult]
        exact hp
      rw [eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · apply Lp.norm_le_norm_of_ae_le
        filter_upwards [GateKinetic.mult_ae D.S (w.J.d i j) (D.B.ψ n),
          Lp.coeFn_smul (Db:ℂ) (D.B.ψ n)] with x h1 h2
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg Db0]
        exact mul_le_mul_of_nonneg_right (hD i j x) (norm_nonneg _)
      · apply Lp.norm_le_norm_of_ae_le
        filter_upwards [GateKinetic.mult_ae D.S D.gate h] with x h1
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (D.gate_le x)
    have n1 : ‖(Db:ℂ) • D.B.ψ n‖ = Db := by
      rw [norm_smul, D.B.ortho.norm_eq_one n, mul_one, Complex.norm_real, Real.norm_of_nonneg Db0]
    rw [n1] at le
    have g0 := norm_nonneg (hardySectorGradient D.S (D.level n) i j)
    nlinarith [sq_nonneg (Db - ‖h‖), norm_nonneg h]
  have tot (n : ℕ) : D.kinForm (D.level n) =
      (1/2:ℝ) * ∑ i, ∑ j, ‖hardySectorGradient D.S (D.level n) i j‖^2 := by
    have h := hardySectorGradient_total D.S (D.level n) (w.gatedKet_memH1 n)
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

/-! ### The three statements and the readout -/

section Readout
variable {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ)

/-- **Graph domain of the trial (open).** At every calibrated window, every
occupied eigenvector of the trial operator is in the H² domain of the
physical kinetic operator, and the physical Hamiltonian maps it into L².
True for the calibrated trial: the prepared kets are smooth blob determinants
times exterior sections of the H² gated levels, with blob widths bounded
below on the accepted lists and Gibbs-summable level H² norms. -/
def CalibratedTrialGraph : Prop :=
  ∀ w : CalibratedWindow d M β, ∀ i, 0 < w.trial.q i →
    ∃ (h2 : sectorMemH2 w.D.S (w.trial.e i)) (H : SpaceSpinL2 w.D.S w.D.N),
      ∀ᵐ x ∂fermionConfigMeasure w.D.S w.D.N,
        H x = sectorKinOp w.D.S (w.trial.e i) h2 x +
          (coulomb M w.D.l w.D.hl w.D.B.green x : ℂ) * w.trial.e i x

/-- **Kinetic readout of the trial (open).** At every calibrated window, the
trial's occupation-weighted kinetic energy is summable, and per accepted mass the
trial kinetic energy is at most the old gated kinetic energy minus its part
carried by the electrons inside the collar sphere plus the blob kinetic
envelope `w.trial.blobKinetic` (the occupied-row bound of the charts). This is
the statement that the trial's actual blob kinetic energy stays below that
envelope, while its exterior kinetic energy is the old exterior one. -/
def CalibratedTrialKinetic : Prop :=
  ∀ w : CalibratedWindow d M β,
    Summable (fun i => w.trial.q i * w.D.kinForm (w.trial.e i)) ∧
    w.D.p * (∑' i, w.trial.q i * w.D.kinForm (w.trial.e i)) ≤
      (∑' n, canonicalGibbs w.D.B.levels n * w.D.kinForm (w.D.level n)) -
        w.D.insideKinetic + w.trial.blobKinetic

/-- **Coulomb readout of the trial (open).** At every calibrated window, the
gated classical Coulomb change is integrable, the trial's occupation-weighted
Coulomb energy is summable, and per accepted mass the trial Coulomb energy
is at most the old gated Coulomb energy plus the integrated gated classical
Coulomb change plus `CE(A,r) K^{3/2}`. The remainder is the signed pair
readout `C n / l` of the prepared determinants (`GibbsIntegratedWindowTrial.Interactions`);
the exterior pairs are unchanged (`GibbsIntegratedWindowTrial.IntegratedExterior`). -/
def CalibratedTrialCoulomb (CE : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β,
    Integrable w.trial.coulomb w.D.ν ∧
    Summable (fun i => w.trial.q i * w.D.coulForm (w.trial.e i)) ∧
    w.D.p * (∑' i, w.trial.q i * w.D.coulForm (w.trial.e i)) ≤
      (∑' n, canonicalGibbs w.D.B.levels n * w.D.coulForm (w.D.level n)) +
        (∫ x, w.trial.coulomb x ∂w.D.ν) + CE w.D.A w.D.r * w.D.K^(3/2:ℝ) * w.D.p

variable {d M β}

end Readout

end ThermalCrystals.PhysicalBoundary

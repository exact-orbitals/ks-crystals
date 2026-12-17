import ThermalCrystals.Ground.GroundFoldedDensity
import ThermalCrystals.SharedTaggedHessianCountAbsorption

/-!
# The ground tagged Hessian from the ground count moment and the ground shell transfer

Ground twins of the warm reduction chain

* `uniformTaggedHessian_of_local_absorption` (via `GibbsCell.absorb_translated_hessian`),
* `taggedHessianLocalAbsorption_of_shellTransfer` (via `GibbsCell.window_moment_bound` and
  `GibbsCell.gibbs_count_energy`),

run with the ground ensemble weights of a `GroundCell`. The window profiles, the collar
window, `WardPilot.count_energy_parameter`, `windowHessian_integral` and
`localHess_le_window` are state-agnostic and are reused unchanged.

The two hypotheses are the ground twins of the warm Props `GibbsCountExpMoment` and
`TaggedShellTransfer`:

* `GroundCountExpMoment M`: the uniform superlinear exponential local count moment of the
  ground law.
* `GroundTaggedShellTransfer M`: the shell transfer estimate for ground ensembles. In the
  warm proof the Gibbs-specific step is the canonical spectral Jensen transfer
  (`GibbsCell.localized_KMS_transfer`, `GibbsCell.shell_anchor_transfer`); for ground
  ensembles it is `GroundCell.ensemble_transfer`, with no heat error.

Main result: `groundUniformH2_of_moment_and_transfer`, i.e. T2 (`GroundUniformH2 M`) from
exactly these two ground estimates.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary RadialCountGate TaggedHessian

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-! ## Observables of the ground law -/

theorem GroundCell.lintegral_observable (E : GroundCell M l hl)
    (F : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂E.configurationLaw) =
      ∑' n, ENNReal.ofReal (E.weight n) *
        ∫⁻ x, ENNReal.ofReal (‖E.cell.ψ n x‖^2) * F x ∂fermionConfigMeasure (Λ.supercell l hl) _ := by
  rw [GroundCell.configurationLaw, lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul₀
    ((Lp.aestronglyMeasurable (E.cell.ψ n)).norm.pow 2).aemeasurable.ennreal_ofReal hF.aemeasurable

/-- A bounded nonnegative configuration observable has a summable sequence
of ground orbital expectations. The computed sum equals its joint-law
expectation, including for a volume-dependent finite particle cap. -/
theorem GroundCell.bounded_observable (E : GroundCell M l hl)
    (F : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ) (hF : Measurable F)
    {C : ℝ} (bounds : ∀ x, 0 ≤ F x ∧ F x ≤ C) :
    let term := fun n => E.weight n *
      ∫ x, ‖E.cell.ψ n x‖^2 * F x ∂fermionConfigMeasure (Λ.supercell l hl) _
    Summable term ∧ ∑' n, term n = ∫ x, F x ∂E.configurationLaw := by
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  let D := fun n x => ‖E.cell.ψ n x‖^2
  have hD n : Integrable (D n) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (E.cell.ψ n))).1 (Lp.memLp _)
  have hDF n : Integrable (fun x => D n x * F x) μ := by
    apply ((hD n).mul_const C).mono' ((hD n).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖D n x * F x‖ ≤ D n x * C
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (bounds x).1)]
      exact mul_le_mul_of_nonneg_left (bounds x).2 (sq_nonneg _)
  have hi n : (∫ x, D n x ∂μ) = 1 := by
    have h := E.orbital_mass n
    rw [← ofReal_integral_eq_lintegral_ofReal (hD n) (ae_of_all _ fun _ => sq_nonneg _)] at h
    have hn : 0 ≤ ∫ x, D n x ∂μ := integral_nonneg fun x => sq_nonneg _
    simpa only [ENNReal.toReal_ofReal hn, ENNReal.toReal_one] using congrArg ENNReal.toReal h
  have hpos n : 0 ≤ ∫ x, D n x * F x ∂μ := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (bounds x).1
  have hb n : (∫ x, D n x * F x ∂μ) ≤ C := by
    calc
      _ ≤ ∫ x, D n x * C ∂μ := integral_mono (hDF n) ((hD n).mul_const _)
        fun x => mul_le_mul_of_nonneg_left (bounds x).2 (sq_nonneg _)
      _ = C := by rw [integral_mul_const, hi, one_mul]
  have hw n := E.weight_nonneg n
  have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (hpos n))
    (fun n => mul_le_mul_of_nonneg_left (hb n) (hw n)) (E.weight_sum.summable.mul_right C)
  refine ⟨hs, ?_⟩
  have hIF : Integrable F E.configurationLaw := (integrable_const C).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (bounds x).1).trans_le (bounds x).2)
  have he := E.lintegral_observable (fun x => ENNReal.ofReal (F x)) hF.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal hIF (ae_of_all _ fun x => (bounds x).1)] at he
  have hterm n : (∫⁻ x, ENNReal.ofReal (D n x) * ENNReal.ofReal (F x) ∂μ) =
      ENNReal.ofReal (∫ x, D n x * F x ∂μ) := by
    have eqn x := ENNReal.ofReal_mul (q := F x) (show 0 ≤ D n x from sq_nonneg _)
    simp_rw [← eqn]
    exact (ofReal_integral_eq_lintegral_ofReal (hDF n)
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (bounds x).1)).symm
  change ENNReal.ofReal _ = ∑' n, ENNReal.ofReal _ *
    (∫⁻ x, ENNReal.ofReal (D n x) * ENNReal.ofReal (F x) ∂μ) at he
  simp_rw [hterm, ← ENNReal.ofReal_mul (hw _)] at he
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw n) (hpos n)) hs] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (bounds x).1)
    (tsum_nonneg fun n => mul_nonneg (hw n) (hpos n))).1 he |>.symm

/-! ## The ground count moment -/

/-- **Ground count moment (open).** The uniform superlinear exponential local count moment
of every physical ground ensemble: ground twin of `GibbsCountExpMoment`, with the same
exponent `5/4` and the same tail and integrated forms. -/
def GroundCountExpMoment (M : NeutralMotif Λ) : Prop :=
  ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ),
    ∀ {l : ℕ} {hl : 1 ≤ l} (state : GroundCell M l hl) (z : Phys),
      let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
      (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
      (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
        D / (1 - Real.exp (-c / 2))

/-- The ground average of a pure local count moment on any window inside the
moment ball is bounded by the exponential moment. -/
theorem GroundCell.window_moment_bound (E : GroundCell M l hl) (m : ℕ) {U : Set Cell}
    (hU : MeasurableSet U) {y : Phys} {r b Eb : ℝ} (hb : 0 < b)
    (sub : U ⊆ radialCoreBall (Λ.supercell l hl) y r)
    (hE : (∫ x, Real.exp (b * (taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) y r) x)^(5/4:ℝ))
      ∂E.configurationLaw) ≤ Eb) :
    Summable (fun t => E.weight t * WardPilot.moment (Λ.supercell l hl) U m (E.cell.ψ t)) ∧
    (∑' t, E.weight t * WardPilot.moment (Λ.supercell l hl) U m (E.cell.ψ t)) ≤
      (m.factorial * Real.exp (2*b) / b^m) * Eb := by
  classical
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let small := taggedCount (N := N) (radialCoreBall S y r)
  let F := fun q : SectorConfig N => (1 + taggedCount (N := N) U q)^m
  have cnt (V : Set Cell) (q : SectorConfig N) : 0 ≤ taggedCount (N := N) V q ∧
      taggedCount (N := N) V q ≤ N := by
    unfold taggedCount regionTagCount
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)⟩
  have mono (q : SectorConfig N) : taggedCount (N := N) U q ≤ small q := by
    unfold small taggedCount regionTagCount
    exact_mod_cast Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, sub hi.2⟩)
  have hF : Measurable F := ((measurable_taggedCount hU).const_add 1).pow_const m
  have obs := E.bounded_observable F hF (C := (1+N)^m) fun q =>
    ⟨by have := (cnt U q).1; positivity, pow_le_pow_left₀ (by linarith [(cnt U q).1]) (by linarith [(cnt U q).2]) m⟩
  have eq (t : ℕ) : E.weight t * WardPilot.moment S U m (E.cell.ψ t) =
      E.weight t * ∫ x, ‖E.cell.ψ t x‖^2 * F x ∂fermionConfigMeasure S N := by
    congr 1
    unfold WardPilot.moment WardPilot.patchN
    exact integral_congr_ae (.of_forall fun q => mul_comm _ _)
  refine ⟨obs.1.congr fun t => (eq t).symm, ?_⟩
  rw [tsum_congr eq, obs.2]
  let Cm := (m.factorial * Real.exp (2*b) / b^m)
  have hsm : Measurable small := measurable_taggedCount (measurableSet_radialCoreBall S y r)
  have hG : Integrable (fun x => Real.exp (b * (small x)^(5/4:ℝ))) E.configurationLaw := by
    apply Integrable.of_bound (C := Real.exp (b * (N:ℝ)^(5/4:ℝ)))
    · exact (Real.measurable_exp.comp ((hsm.pow_const _).const_mul b)).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      gcongr
      · exact (cnt _ x).1
      · exact (cnt _ x).2
  have hFi : Integrable F E.configurationLaw := by
    apply Integrable.of_bound (C := (1+N:ℝ)^m) hF.aestronglyMeasurable
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by have := (cnt U x).1; positivity)]
    exact pow_le_pow_left₀ (by linarith [(cnt U x).1]) (by linarith [(cnt U x).2]) m
  calc (∫ x, F x ∂E.configurationLaw)
      ≤ ∫ x, Cm * Real.exp (b * (small x)^(5/4:ℝ)) ∂E.configurationLaw := by
        apply integral_mono hFi (hG.const_mul Cm)
        intro x
        exact (pow_le_pow_left₀ (by linarith [(cnt U x).1]) (by linarith [mono x]) m).trans
          (pow_le_exp_rpow m hb (cnt _ x).1)
    _ = Cm * ∫ x, Real.exp (b * (small x)^(5/4:ℝ)) ∂E.configurationLaw := integral_const_mul _ _
    _ ≤ Cm * Eb := mul_le_mul_of_nonneg_left hE (by positivity)

/-! ## Integration by parts summed over the ground columns -/

/-- `WardPilot.count_energy_parameter` summed over finitely many ground columns
at one common Young parameter. -/
theorem GroundCell.ground_count_energy (E : GroundCell M l hl) {U : Set Cell} {Bd : ℝ}
    (P : WardPilot.LocalProfiles (Λ.supercell l hl) U Bd) (k : ℕ) (J : Finset ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    2*τ*(∑ t ∈ J, E.weight t *
        WardPilot.weightedKinetic (Λ.supercell l hl) P.η.val P.χ.val k (E.cell.ψ t)) ≤
      3*(τ*WardPilot.cutoffCost k Bd + τ^2) *
        (∑ t ∈ J, E.weight t * WardPilot.moment (Λ.supercell l hl) U (2*(k+2)+1) (E.cell.ψ t)) +
      ∑ t ∈ J, E.weight t * WardPilot.localHess (Λ.supercell l hl) U (E.cell.ψ t) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h := WardPilot.count_energy_parameter P k (E.cell.ψ t) (E.cell.graph t) τ hτ
  have hp := E.weight_nonneg t
  nlinarith [mul_le_mul_of_nonneg_left h hp]



/-! ## Absorption gives the uniform tagged Hessian -/

/-- The localized absorption inequality for ground ensembles (ground twin of
`TaggedHessianLocalAbsorption`). -/
def GroundTaggedHessianLocalAbsorption (M : NeutralMotif Λ) : Prop :=
  ∃ m d A D : ℝ, 0 < m ∧ 0 < d ∧ 0 ≤ D ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
    ∃ core collar : Cell → ℝ, Measurable core ∧ Measurable collar ∧
      (∀ x, core x ∈ Set.Icc (0:ℝ) 1) ∧ (∀ x, collar x ∈ Set.Icc (0:ℝ) 1) ∧
      m ≤ (∫ z, core z ∂cellMeasure (Λ.supercell l hl)) ∧
      (∫ z, collar z ∂cellMeasure (Λ.supercell l hl)) ≤ d ∧
      ∀ J, ∀ᵐ z ∂cellMeasure (Λ.supercell l hl),
        TaggedHessian.windowHessian (Λ.supercell l hl) (Finset.range J) E.weight E.cell.ψ core z ≤
          A + D*Real.sqrt (TaggedHessian.windowHessian (Λ.supercell l hl) (Finset.range J)
            E.weight E.cell.ψ collar z)

/-- Absorption in the intensive ground trace (ground twin of
`GibbsCell.absorb_translated_hessian`). -/
theorem GroundCell.absorb_translated_hessian (E : GroundCell M l hl)
    (core collar : Cell → ℝ) (mc : Measurable core) (md : Measurable collar)
    (cval : ∀ x,core x∈Set.Icc (0:ℝ) 1) (dval : ∀ x,collar x∈Set.Icc (0:ℝ) 1)
    {m d A D : ℝ} (hm : 0 < m) (hd : 0 < d) (hD : 0≤D)
    (small : m ≤ ∫ z,core z ∂cellMeasure (Λ.supercell l hl)) (large : (∫ z,collar z ∂cellMeasure (Λ.supercell l hl)) ≤ d)
    (paid : ∀ J,∀ᵐ z ∂cellMeasure (Λ.supercell l hl),
      windowHessian (Λ.supercell l hl) (Finset.range J) (E.weight) E.cell.ψ core z ≤
      A + D*Real.sqrt (windowHessian (Λ.supercell l hl) (Finset.range J) (E.weight) E.cell.ψ collar z)) :
    Summable E.tagHessianCost ∧ ∑' t,E.tagHessianCost t ≤
      2*Λ.vol/m*(A+D^2*d/(2*m)) := by
  let ε := m/(2*d)
  have he : 0 < ε := by dsimp [ε]; positivity
  let C := A + D^2*d/(2*m)
  let H t := ∑ i,∑ a,‖WardPilot.second (Λ.supercell l hl) (E.cell.ψ t) i a‖^2
  have pos (i) : 0 ≤ E.weight i * H i :=
    mul_nonneg (E.weight_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have bounded (J : ℕ) : (∑ t∈Finset.range J,E.tagHessianCost t) ≤ 2*Λ.vol/m*C := by
    let Q := ∑ t∈Finset.range J,E.weight t * H t
    have hQ : 0≤Q := Finset.sum_nonneg fun i _ => pos i
    let h W := windowHessian (Λ.supercell l hl) (Finset.range J) (E.weight) E.cell.ψ W
    have im (W : Cell → ℝ) (mm : Measurable W) (bd : ∀ x,W x∈Set.Icc (0:ℝ) 1) :
        Integrable (h W) (cellMeasure (Λ.supercell l hl)) ∧ (∫ z,h W z ∂cellMeasure (Λ.supercell l hl))=(∫ z,W z ∂cellMeasure (Λ.supercell l hl))*Q :=
      windowHessian_integral (Λ.supercell l hl) _ _ _ _ mm (fun x => (Real.norm_of_nonneg (bd x).1).le.trans (bd x).2)
    obtain ⟨ic,hc⟩ := im core mc cval
    obtain ⟨id,hh⟩ := im collar md dval
    have p (z) : 0≤h collar z := Finset.sum_nonneg fun t _ => mul_nonneg (E.weight_nonneg _)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => integral_nonneg fun q =>
        mul_nonneg (dval _).1 (sq_nonneg _))
    have major : h core ≤ᵐ[cellMeasure (Λ.supercell l hl)] fun z => C+ε*h collar z := by
      filter_upwards [paid J] with z hz
      have sq := sq_nonneg (Real.sqrt (h collar z) - D/(2*ε))
      have iden : D^2*d/(2*m) = D^2/(4*ε) := by dsimp [ε]; field_simp; ring
      change h core z ≤ A+D*Real.sqrt (h collar z) at hz
      apply hz.trans
      dsimp only [C]
      rw [iden]
      field_simp [he.ne'] at sq ⊢
      nlinarith [Real.sq_sqrt (p z)]
    have est : (∫ z, h core z ∂cellMeasure (Λ.supercell l hl)) ≤ ∫ z, (C + ε*h collar z) ∂cellMeasure (Λ.supercell l hl) :=
      integral_mono_ae ic ((integrable_const C).add (id.const_mul ε)) major
    rw [hc,integral_add (integrable_const C) (id.const_mul ε),integral_const,integral_const_mul,hh] at est
    have mass : (cellMeasure (Λ.supercell l hl)).real Set.univ = Λ.vol*(l:ℝ)^3 := by
      rw [Measure.real,cellMeasure_univ,ENNReal.toReal_ofReal (vol_pos _).le,supercell_volume]
      ring
    rw [mass,smul_eq_mul] at est
    have cut := mul_le_mul_of_nonneg_right small hQ
    have outer := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right large hQ) he.le
    have ratio : ε*d = m/2 := by dsimp [ε]; field_simp
    have imp : m*Q ≤ 2*(Λ.vol*(l:ℝ)^3*C) := by
      nlinarith only [cut,est,outer,congrArg (· * Q) ratio]
    change (∑ t∈Finset.range J,((l:ℝ)^3)⁻¹ * E.weight t * H t) ≤ _
    simp_rw [mul_assoc,←Finset.mul_sum]
    change ((l:ℝ)^3)⁻¹ * Q ≤ _
    have lpos : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
    rw [←div_eq_inv_mul,div_le_iff₀ (pow_pos lpos 3)]
    calc
      Q ≤ 2*(Λ.vol*(l:ℝ)^3*C)/m := (le_div_iff₀ hm).mpr (by linarith)
      _ = _ := by ring
  have npos t : 0 ≤ E.tagHessianCost t := by
    change 0 ≤ ((l:ℝ)^3)⁻¹ * E.weight t * H t
    rw [mul_assoc]; exact mul_nonneg (by positivity) (pos t)
  exact ⟨summable_of_sum_range_le npos bounded,Real.tsum_le_of_sum_range_le npos bounded⟩


/-- Local absorption gives the intensive ground tagged Hessian bound. -/
theorem groundUniformTaggedHessian_of_local_absorption {M : NeutralMotif Λ}
    (absorb : GroundTaggedHessianLocalAbsorption M) : GroundUniformTaggedHessian M := by
  obtain ⟨m,d,A,D,hm,hd,hD,ev⟩ := absorb
  refine ⟨2*Λ.vol/m*(A+D^2*d/(2*m)), ev.mono fun l h hl E => ?_⟩
  obtain ⟨core,collar,mc,md,cv,dv,small,large,paid⟩ := h hl E
  exact E.absorb_translated_hessian core collar mc md cv dv hm hd hD small large paid

/-! ## The ground shell transfer and the reduction -/

/-- **Ground shell transfer estimate (open).** Ground twin of `TaggedShellTransfer`: on a
core window of positive mass, the core window Hessian of every finite truncation of the
ground columns is at most a constant plus a constant times the count-weighted tagged
kinetic energy and the pure count moment on the window of radius `2a`, uniformly in the
supercell, the ensemble, the centre and the truncation. -/
def GroundTaggedShellTransfer (M : NeutralMotif Λ) : Prop :=
  ∃ k : ℕ, ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∃ m A₀ C₀ : ℝ, 0 < m ∧ 0 ≤ C₀ ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
      ∃ core : Cell → ℝ, Measurable core ∧ (∀ x, core x ∈ Icc (0:ℝ) 1) ∧
        m ≤ (∫ z, core z ∂cellMeasure (Λ.supercell l hl)) ∧
        ∀ (J : ℕ) (y : Phys),
          TaggedHessian.windowHessian (Λ.supercell l hl) (Finset.range J) E.weight E.cell.ψ
              core (greenProjection (Λ.supercell l hl) y) ≤
            A₀ + C₀ * ∑ t ∈ Finset.range J, E.weight t *
              (WardPilot.weightedKinetic (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
                  (physicalCountProfile (Λ.supercell l hl) y ha).val k (E.cell.ψ t) +
                WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y a) (2*(k+2)+1) (E.cell.ψ t))

/-- **Ground absorption from the shell transfer** (ground twin of
`taggedHessianLocalAbsorption_of_shellTransfer`). The count moment pays the pure moments and
the finite-volume integration by parts pays the count-weighted kinetic energy by the collar
Hessian, giving `A ≤ C(1+√A)` on each window. -/
theorem groundTaggedHessianLocalAbsorption_of_shellTransfer {M : NeutralMotif Λ}
    (moment : GroundCountExpMoment M) (transfer : GroundTaggedShellTransfer M) :
    GroundTaggedHessianLocalAbsorption M := by
  obtain ⟨r, hr, c, hc, D, hD, mom⟩ := moment
  obtain ⟨k, a₀, ha₀, transfer⟩ := transfer
  let a := min a₀ (r/2)
  have ha : 0 < a := lt_min ha₀ (by linarith)
  have ar : 2*a ≤ r := by have := min_le_right a₀ (r/2); dsimp only [a] at this ⊢; linarith
  obtain ⟨m, A₀, C₀, hm, hC₀, ev⟩ := transfer a ha (min_le_left _ _)
  obtain ⟨Bd, hBd, bound⟩ := ballCount_derivative_bound ha
  have hden : 0 < 1 - Real.exp (-c/2) := by
    have : Real.exp (-c/2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let E := D / (1 - Real.exp (-c/2))
  have hE : 0 ≤ E := div_nonneg hD.le hden.le
  let b := c/2
  have hb : 0 < b := by positivity
  let mk := 2*(k+2)+1
  let Mb := (mk.factorial * Real.exp (2*b) / b^mk) * E
  have hMb : 0 ≤ Mb := by positivity
  let cc := WardPilot.cutoffCost k Bd
  have hcc : 0 ≤ cc := by dsimp only [cc, WardPilot.cutoffCost]; have := hBd; positivity
  let d := (∫ x, ballCount (0:Phys) (2*a) x) + 1
  have hd : 0 < d := by
    have : 0 ≤ ∫ x, ballCount (0:Phys) (2*a) x := integral_nonneg fun x => (ballCount_range _ _ _).1
    dsimp only [d]; linarith
  refine ⟨m, d, A₀ + C₀*((3/2)*(cc+1)*Mb + Mb + 1/2), C₀*((3/2)*Mb + 1/2), hm, hd,
    by positivity, ?_⟩
  have inj := (greenInjectivityRadius_spec Λ).1
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (4*a / greenInjectivityRadius Λ)
  filter_upwards [ev, eventually_ge_atTop L₀] with l hev hlL hl E
  obtain ⟨core, mc, cv, cm, hcore⟩ := hev hl E
  let S := Λ.supercell l hl
  have fit : 2*(2*a) < greenInjectivityRadius S := by
    change 2*(2*a) < greenInjectivityRadius (Λ.supercell l hl)
    rw [BlobBudget.window_supercell_injectivity]
    have := (div_lt_iff₀ inj).mp (hL₀.trans_le (Nat.cast_le.mpr hlL))
    linarith
  have fit' : 2*a < greenInjectivityRadius S := by linarith
  obtain ⟨mcol, rcol, icol, dcol⟩ := collarWindow_props S ha fit
  refine ⟨core, collarWindow S a, mc, mcol, cv, rcol, cm, by rw [icol]; dsimp only [d]; linarith, ?_⟩
  intro J
  refine .of_forall fun z => ?_
  obtain ⟨y, rfl⟩ := greenProjection_surjective S z
  let P := windowProfiles S y ha hBd (bound y) fit'
  let U := countWindow S y a
  let p := E.weight
  let WK := ∑ t ∈ Finset.range J, p t *
    WardPilot.weightedKinetic S (physicalCountProfile S y ha).val (physicalCountProfile S y ha).val k (E.cell.ψ t)
  let Mo := ∑ t ∈ Finset.range J, p t * WardPilot.moment S U mk (E.cell.ψ t)
  let H := ∑ t ∈ Finset.range J, p t * WardPilot.localHess S U (E.cell.ψ t)
  let Hc := TaggedHessian.windowHessian S (Finset.range J) p E.cell.ψ (collarWindow S a) (greenProjection S y)
  have core_bd : TaggedHessian.windowHessian S (Finset.range J) p E.cell.ψ core (greenProjection S y) ≤
      A₀ + C₀*(WK + Mo) := by
    have h := hcore J y
    rw [Finset.sum_congr rfl (fun t _ => mul_add (p t) _ _), Finset.sum_add_distrib] at h
    exact h
  -- integration by parts at the common parameter τ
  have hH : 0 ≤ H := Finset.sum_nonneg fun t _ => mul_nonneg (E.weight_nonneg _)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun q => by
      classical
      show 0 ≤ (if (q i).1 ∈ U then (1:ℝ) else 0) * _
      split_ifs <;> positivity)
  have HHc : H ≤ Hc := by
    apply Finset.sum_le_sum; intro t _
    exact mul_le_mul_of_nonneg_left (localHess_le_window S (E.cell.ψ t) U _ mcol rcol _ (dcol y))
      (E.weight_nonneg _)
  have hMo : 0 ≤ Mo := Finset.sum_nonneg fun t _ => mul_nonneg (E.weight_nonneg _)
    (integral_nonneg fun q => by
      have : 0 ≤ WardPilot.patchN U q := Nat.cast_nonneg _
      positivity)
  have MoMb : Mo ≤ Mb := by
    have sub : U ⊆ radialCoreBall S y r := image_mono (closedBall_subset_closedBall ar)
    obtain ⟨sm, tb⟩ := E.window_moment_bound mk (measurableSet_radialCoreBall S y (2*a)) hb sub (mom E y).2
    refine le_trans ?_ tb
    exact Summable.sum_le_tsum _ (fun t _ => mul_nonneg (E.weight_nonneg _)
      (integral_nonneg fun q => by
        have : 0 ≤ WardPilot.patchN U q := Nat.cast_nonneg _
        positivity)) sm
  let τ := 1 + Real.sqrt Hc
  have hHc : 0 ≤ Hc := hH.trans HHc
  have hτ : 1 ≤ τ := by dsimp only [τ]; linarith [Real.sqrt_nonneg Hc]
  have hτsq : Hc ≤ τ^2 := by
    dsimp only [τ]; nlinarith [Real.sq_sqrt hHc, Real.sqrt_nonneg Hc]
  have ibp := E.ground_count_energy P k (Finset.range J) τ (by linarith)
  change 2*τ*WK ≤ 3*(τ*cc + τ^2)*Mo + H at ibp
  have WKb : WK ≤ (3/2)*(cc+τ)*Mb + τ/2 := by
    have h1 : 3*(τ*cc + τ^2)*Mo ≤ 3*(τ*cc + τ^2)*Mb :=
      mul_le_mul_of_nonneg_left MoMb (by positivity)
    have h2 : 2*τ*WK ≤ 2*τ*((3/2)*(cc+τ)*Mb + τ/2) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  calc _ ≤ A₀ + C₀*(WK + Mo) := core_bd
    _ ≤ A₀ + C₀*(((3/2)*(cc+τ)*Mb + τ/2) + Mb) := by gcongr
    _ = _ := by dsimp only [τ]; ring


/-- **The uniform `H²` premise from the two ground estimates.** The uniform `H²` premise of the zero-temperature statement follows
from the ground count moment and the ground shell transfer. -/
theorem groundUniformH2_of_moment_and_transfer (M : NeutralMotif Λ)
    (moment : GroundCountExpMoment M) (transfer : GroundTaggedShellTransfer M) :
    GroundUniformH2 M :=
  groundUniformH2_of_tagHessian M (groundUniformTaggedHessian_of_local_absorption
    (groundTaggedHessianLocalAbsorption_of_shellTransfer moment transfer))

end ThermalCrystals.Ground

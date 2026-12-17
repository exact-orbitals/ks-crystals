import ThermalCrystals.SharedWardStressOfHessian
import ThermalCrystals.SharedCountPhysicalGate
import ThermalCrystals.LocalBlobGatedWindow

/-! # Count-weighted absorption of the tagged Hessian

The finite-volume integration by parts `WardPilot.count_energy_parameter`
bounds the count-weighted tagged kinetic energy of each physical column by
its local tagged Hessian and a pure local count moment. Here it is applied
to the actual Gibbs columns of a supercell, on windows centred at every
physical point, with smooth count profiles whose derivative bounds do not
depend on the supercell or the centre. The count moment is supplied by the
uniform exponential count moment of the physical Gibbs law.

The result reduces `TaggedHessianLocalAbsorption` to the canonical shell
transfer estimate `TaggedShellTransfer`: the core window Hessian is at most
a constant plus the count-weighted collar kinetic energy and count moment.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate

/-! ## Uniform derivative bounds for the translated ball count -/

private abbrev axisVec (j : Fin 3) : Phys := EuclideanSpace.single j 1

theorem ballCount_translate (y : Phys) (a : ℝ) :
    ballCount y a = fun x => ballCount 0 a (x - y) := by
  funext x
  unfold ballCount
  congr 2
  show a⁻¹ • (x - y) = a⁻¹ • (x - y - 0)
  rw [sub_zero]

/-- One axis derivative of a smooth function. -/
def axisDeriv (g : Phys → ℝ) (j : Fin 3) (x : Phys) : ℝ := fderiv ℝ g x (axisVec j)

theorem axisDeriv_translate (g : Phys → ℝ) (y : Phys) (j : Fin 3) :
    axisDeriv (fun x => g (x - y)) j = fun x => axisDeriv g j (x - y) := by
  funext x
  simp only [axisDeriv, fderiv_comp_sub]

theorem axisDeriv_smooth {g : Phys → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin 3) :
    ContDiff ℝ ∞ (axisDeriv g j) :=
  (hg.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem axisDeriv_compact {g : Phys → ℝ} (hg : HasCompactSupport g) (j : Fin 3) :
    HasCompactSupport (axisDeriv g j) :=
  hg.fderiv_apply ℝ (axisVec j)

theorem axisDeriv_tsupport (g : Phys → ℝ) (j : Fin 3) :
    tsupport (axisDeriv g j) ⊆ tsupport g :=
  tsupport_fderiv_apply_subset (f:=g) ℝ (axisVec j)

/-- The first and diagonal second axis derivatives of the ball count of a
fixed radius are bounded independently of its centre. -/
theorem ballCount_derivative_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (y x : Phys) (j : Fin 3),
      |axisDeriv (ballCount y a) j x| ≤ C ∧
      |axisDeriv (axisDeriv (ballCount y a) j) j x| ≤ C := by
  let f := ballCount 0 a
  have sm : ContDiff ℝ ∞ f := ballCount_smooth 0 a
  have cs : HasCompactSupport f :=
    (isCompact_closedBall (0:Phys) (2*a)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support 0 ha)
  have bnd (g : Phys → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      ∃ C, ∀ x, |g x| ≤ C := by
    obtain ⟨C,hC⟩ := hg.continuous.norm.bounded_above_of_compact_support hc.norm
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  choose C₁ hC₁ using fun j => bnd (axisDeriv f j) (axisDeriv_smooth sm j) (axisDeriv_compact cs j)
  choose C₂ hC₂ using fun j => bnd (axisDeriv (axisDeriv f j) j)
    (axisDeriv_smooth (axisDeriv_smooth sm j) j) (axisDeriv_compact (axisDeriv_compact cs j) j)
  refine ⟨1 + ∑ j, (|C₁ j| + |C₂ j|), ?_, ?_⟩
  · have : 0 ≤ ∑ j : Fin 3, (|C₁ j| + |C₂ j|) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  intro y x j
  have one : |C₁ j| + |C₂ j| ≤ ∑ j, (|C₁ j| + |C₂ j|) :=
    Finset.single_le_sum (f := fun j => |C₁ j| + |C₂ j|) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [ballCount_translate, axisDeriv_translate, axisDeriv_translate]
  constructor
  · calc _ ≤ C₁ j := hC₁ j (x-y)
      _ ≤ |C₁ j| := le_abs_self _
      _ ≤ _ := by linarith [abs_nonneg (C₂ j)]
  · calc _ ≤ C₂ j := hC₂ j (x-y)
      _ ≤ |C₂ j| := le_abs_self _
      _ ≤ _ := by linarith [abs_nonneg (C₁ j)]

/-! ## Periodized profiles on one chart -/

/-- On a chart the periodized profile and its two axis derivatives are the
values of the Euclidean function and its derivatives at the lifted point,
and they vanish off the projected support. -/
theorem compactProfile_chart (S : Lattice) {f : Phys → ℝ} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (L : Cell → Phys) {D : Set Phys} (left : ∀ x ∈ D, L (greenProjection S x) = x)
    (supp : tsupport f ⊆ D) (θ : Cell) (j : Fin 3) :
    let F := compactPhysicalProfile S h hc
    F.val θ = (greenProjection S '' D).indicator (fun t => f (L t)) θ ∧
    F.d j θ = (greenProjection S '' D).indicator (fun t => axisDeriv f j (L t)) θ ∧
    F.dd j θ = (greenProjection S '' D).indicator (fun t => axisDeriv (axisDeriv f j) j (L t)) θ := by
  intro F
  have s₁ := (axisDeriv_tsupport f j).trans supp
  have s₂ := (axisDeriv_tsupport (axisDeriv f j) j).trans s₁
  exact ⟨chart_periodized S L left supp θ, chart_periodized S L left s₁ θ,
    chart_periodized S L left s₂ θ⟩

theorem countProfile_chart (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (L : Cell → Phys) (left : ∀ x ∈ closedBall y (2*a), L (greenProjection S x) = x)
    (θ : Cell) (j : Fin 3) :
    let F := physicalCountProfile S y ha
    let V := greenProjection S '' closedBall y (2*a)
    F.val θ = V.indicator (fun t => ballCount y a (L t)) θ ∧
    F.d j θ = V.indicator (fun t => axisDeriv (ballCount y a) j (L t)) θ ∧
    F.dd j θ = V.indicator (fun t => axisDeriv (axisDeriv (ballCount y a) j) j (L t)) θ :=
  compactProfile_chart S (ballCount_smooth y a)
    ((isCompact_closedBall y (2*a)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support y ha))
    L left (ballCount_support y ha) θ j

/-- The physical window of radius `2a` about `y`. -/
abbrev countWindow (S : Lattice) (y : Phys) (a : ℝ) : Set Cell := radialCoreBall S y (2*a)

theorem countWindow_eq (S : Lattice) (y : Phys) (a : ℝ) :
    countWindow S y a = greenProjection S '' closedBall y (2*a) := rfl

/-- The local count profiles about any physical centre, with a derivative
bound independent of the supercell and the centre. -/
def windowProfiles (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 1 ≤ B)
    (bound : ∀ (x : Phys) (j : Fin 3),
      |axisDeriv (ballCount y a) j x| ≤ B ∧ |axisDeriv (axisDeriv (ballCount y a) j) j x| ≤ B)
    (fit : 2*a < greenInjectivityRadius S) :
    WardPilot.LocalProfiles S (countWindow S y a) B :=
  have lift := BlobBudget.windowGate_lift S y (by linarith : 0 ≤ 2*a) fit
  have L := lift.2.choose_spec
  have val (θ : Cell) (j : Fin 3) := countProfile_chart S y ha lift.2.choose L.2.1 θ j
  { η := physicalCountProfile S y ha
    χ := physicalCountProfile S y ha
    hU := measurableSet_radialCoreBall S y (2*a)
    hB := hB
    range_η := fun θ => by
      rw [(val θ 0).1]
      by_cases m : θ ∈ greenProjection S '' closedBall y (2*a)
      · rw [indicator_of_mem m]; exact ballCount_range _ _ _
      · rw [indicator_of_notMem m]; exact ⟨le_rfl, zero_le_one⟩
    range_χ := fun θ => by
      rw [(val θ 0).1]
      by_cases m : θ ∈ greenProjection S '' closedBall y (2*a)
      · rw [indicator_of_mem m]; exact ballCount_range _ _ _
      · rw [indicator_of_notMem m]; exact ⟨le_rfl, zero_le_one⟩
    bound := fun j θ => by
      have b₁ : |(physicalCountProfile S y ha).d j θ| ≤ B := by
        rw [(val θ j).2.1]
        by_cases m : θ ∈ greenProjection S '' closedBall y (2*a)
        · rw [indicator_of_mem m]; exact (bound _ j).1
        · rw [indicator_of_notMem m, abs_zero]; linarith
      have b₂ : |(physicalCountProfile S y ha).dd j θ| ≤ B := by
        rw [(val θ j).2.2]
        by_cases m : θ ∈ greenProjection S '' closedBall y (2*a)
        · rw [indicator_of_mem m]; exact (bound _ j).2
        · rw [indicator_of_notMem m, abs_zero]; linarith
      exact ⟨b₁, b₂, b₁, b₂⟩
    outside := fun θ out => by
      have z (j : Fin 3) := val θ j
      simp only [countWindow_eq] at out
      refine ⟨by rw [(z 0).1, indicator_of_notMem out], by rw [(z 0).1, indicator_of_notMem out],
        fun j => ⟨by rw [(z j).2.1, indicator_of_notMem out], by rw [(z j).2.2, indicator_of_notMem out]⟩⟩ }


/-! ## The uniform count moment -/

/-- The uniform exponential local count moment of the physical Gibbs law. -/
def GibbsCountExpMoment (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ),
    ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys),
      let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
      (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
      (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
        D / (1 - Real.exp (-c / 2))

/-- A polynomial count weight is dominated by the superlinear exponential. -/
theorem pow_le_exp_rpow (m : ℕ) {b : ℝ} (hb : 0 < b) {n : ℝ} (hn : 0 ≤ n) :
    (1+n)^m ≤ (m.factorial * Real.exp (2*b) / b^m) * Real.exp (b * n^(5/4:ℝ)) := by
  have low : n - 1 ≤ n^(5/4:ℝ) := by
    by_cases h : 1 ≤ n
    · have := Real.rpow_le_rpow_of_exponent_le h (show (1:ℝ) ≤ 5/4 by norm_num)
      rw [Real.rpow_one] at this; linarith
    · linarith [Real.rpow_nonneg hn (5/4:ℝ)]
  have e := Real.pow_div_factorial_le_exp (b*(1+n)) (by positivity) m
  have e2 : Real.exp (b*(1+n)) ≤ Real.exp (2*b) * Real.exp (b * n^(5/4:ℝ)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf, mul_pow] at e
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb m)]
  nlinarith [mul_le_mul_of_nonneg_left e2 hf.le]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The Gibbs average of a pure local count moment on any window inside the
moment ball is bounded by the exponential moment. -/
theorem GibbsCell.window_moment_bound (B : GibbsCell M β l hl) (m : ℕ) {U : Set Cell}
    (hU : MeasurableSet U) {y : Phys} {r b E : ℝ} (hb : 0 < b)
    (sub : U ⊆ radialCoreBall (Λ.supercell l hl) y r)
    (hE : (∫ x, Real.exp (b * (taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) y r) x)^(5/4:ℝ))
      ∂B.configurationLaw) ≤ E) :
    Summable (fun t => canonicalGibbs B.levels t * WardPilot.moment (Λ.supercell l hl) U m (B.ψ t)) ∧
    (∑' t, canonicalGibbs B.levels t * WardPilot.moment (Λ.supercell l hl) U m (B.ψ t)) ≤
      (m.factorial * Real.exp (2*b) / b^m) * E := by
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
  have obs := B.bounded_observable F hF (C := (1+N)^m) fun q =>
    ⟨by have := (cnt U q).1; positivity, pow_le_pow_left₀ (by linarith [(cnt U q).1]) (by linarith [(cnt U q).2]) m⟩
  have eq (t : ℕ) : canonicalGibbs B.levels t * WardPilot.moment S U m (B.ψ t) =
      canonicalGibbs B.levels t * ∫ x, ‖B.ψ t x‖^2 * F x ∂fermionConfigMeasure S N := by
    congr 1
    unfold WardPilot.moment WardPilot.patchN
    exact integral_congr_ae (.of_forall fun q => mul_comm _ _)
  refine ⟨obs.1.congr fun t => (eq t).symm, ?_⟩
  rw [tsum_congr eq, obs.2]
  let Cm := (m.factorial * Real.exp (2*b) / b^m)
  have hsm : Measurable small := measurable_taggedCount (measurableSet_radialCoreBall S y r)
  have hG : Integrable (fun x => Real.exp (b * (small x)^(5/4:ℝ))) B.configurationLaw := by
    apply Integrable.of_bound (C := Real.exp (b * (N:ℝ)^(5/4:ℝ)))
    · exact (Real.measurable_exp.comp ((hsm.pow_const _).const_mul b)).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      gcongr
      · exact (cnt _ x).1
      · exact (cnt _ x).2
  have hFi : Integrable F B.configurationLaw := by
    apply Integrable.of_bound (C := (1+N:ℝ)^m) hF.aestronglyMeasurable
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (by have := (cnt U x).1; positivity)]
    exact pow_le_pow_left₀ (by linarith [(cnt U x).1]) (by linarith [(cnt U x).2]) m
  calc (∫ x, F x ∂B.configurationLaw)
      ≤ ∫ x, Cm * Real.exp (b * (small x)^(5/4:ℝ)) ∂B.configurationLaw := by
        apply integral_mono hFi (hG.const_mul Cm)
        intro x
        exact (pow_le_pow_left₀ (by linarith [(cnt U x).1]) (by linarith [mono x]) m).trans
          (pow_le_exp_rpow m hb (cnt _ x).1)
    _ = Cm * ∫ x, Real.exp (b * (small x)^(5/4:ℝ)) ∂B.configurationLaw := integral_const_mul _ _
    _ ≤ Cm * E := mul_le_mul_of_nonneg_left hE (by positivity)

/-! ## Integration by parts summed over the Gibbs columns -/

/-- `WardPilot.count_energy_parameter` summed over finitely many Gibbs columns
at one common Young parameter. -/
theorem GibbsCell.gibbs_count_energy (B : GibbsCell M β l hl) {U : Set Cell} {Bd : ℝ}
    (P : WardPilot.LocalProfiles (Λ.supercell l hl) U Bd) (k : ℕ) (J : Finset ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    2*τ*(∑ t ∈ J, canonicalGibbs B.levels t *
        WardPilot.weightedKinetic (Λ.supercell l hl) P.η.val P.χ.val k (B.ψ t)) ≤
      3*(τ*WardPilot.cutoffCost k Bd + τ^2) *
        (∑ t ∈ J, canonicalGibbs B.levels t * WardPilot.moment (Λ.supercell l hl) U (2*(k+2)+1) (B.ψ t)) +
      ∑ t ∈ J, canonicalGibbs B.levels t * WardPilot.localHess (Λ.supercell l hl) U (B.ψ t) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h := WardPilot.count_energy_parameter P k (B.ψ t) (B.graph t) τ hτ
  have hp := (canonicalGibbs_pos B.levels t).le
  nlinarith [mul_le_mul_of_nonneg_left h hp]


/-! ## The collar window -/

theorem greenProjection_surjective (S : Lattice) : Function.Surjective (greenProjection S) := by
  intro θ
  obtain ⟨v,rfl⟩ := (IsOpenQuotientMap.piMap fun _ : Fin 3 =>
    (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective θ
  refine ⟨fromCoord S v, ?_⟩
  change toCell (toCoord S (fromCoord S v)) = toCell v
  rw [toCoord_fromCoord]

theorem greenProjection_sub (S : Lattice) (x y : Phys) :
    greenProjection S (x - y) = greenProjection S x - greenProjection S y := by
  have h := projection_sum S (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The collar profile: the periodized ball count of radius `2a` about the origin. -/
def collarWindow (S : Lattice) (a : ℝ) (w : Cell) : ℝ := periodizedSmear S (ballCount 0 (2*a)) w

theorem collarWindow_props (S : Lattice) {a : ℝ} (ha : 0 < a) (fit : 2*(2*a) < greenInjectivityRadius S) :
    Measurable (collarWindow S a) ∧ (∀ w, collarWindow S a w ∈ Icc (0:ℝ) 1) ∧
    (∫ w, collarWindow S a w ∂cellMeasure S) = ∫ x, ballCount 0 (2*a) x ∧
    ∀ (y : Phys), ∀ θ ∈ countWindow S y a, collarWindow S a (greenProjection S y - θ) = 1 := by
  have h2a : 0 < 2*a := by linarith
  have sm := ballCount_smooth (0:Phys) (2*a)
  have supp := ballCount_support (0:Phys) h2a
  have cs : HasCompactSupport (ballCount (0:Phys) (2*a)) :=
    (isCompact_closedBall (0:Phys) (2*(2*a))).of_isClosed_subset (isClosed_tsupport _) supp
  obtain ⟨_, L, _, left, _⟩ := BlobBudget.windowGate_lift S 0 (by linarith : 0 ≤ 2*(2*a)) fit
  have val (w : Cell) := chart_periodized S L left supp w
  refine ⟨(continuous_of_isSmoothCell (periodizedSmear_smooth S sm cs)).measurable, fun w => ?_,
    periodizedSmear_mass S sm cs, fun y θ hθ => ?_⟩
  · change periodizedSmear S _ w ∈ _
    rw [val w]
    by_cases mem : w ∈ greenProjection S '' closedBall 0 (2*(2*a))
    · rw [indicator_of_mem mem]; exact ballCount_range _ _ _
    · rw [indicator_of_notMem mem]; exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨p, hp, rfl⟩ := hθ
    have near : y - p ∈ closedBall (0:Phys) (2*a) := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]; exact hp
    have far : y - p ∈ closedBall (0:Phys) (2*(2*a)) := closedBall_subset_closedBall (by linarith) near
    change periodizedSmear S _ (greenProjection S y - greenProjection S p) = 1
    rw [← greenProjection_sub, val, indicator_of_mem (mem_image_of_mem _ far), left _ far,
      ballCount_plateau 0 h2a near]

/-- The sharp local tagged Hessian of a column is dominated by the window
Hessian of any `[0,1]` profile equal to one on the reflected window. -/
theorem localHess_le_window (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) (U : Set Cell)
    (W : Cell → ℝ) (mW : Measurable W) (hW : ∀ w, W w ∈ Icc (0:ℝ) 1) (z : Cell)
    (dom : ∀ θ ∈ U, W (z - θ) = 1) :
    WardPilot.localHess S U u ≤ ∑ i, ∑ a, ∫ q, W (z - (q i).1) * ‖WardPilot.second S u i a q‖^2
      ∂fermionConfigMeasure S N := by
  classical
  show ∑ i, ∑ a, ∫ q, (if (q i).1 ∈ U then (1:ℝ) else 0) * ‖WardPilot.second S u i a q‖^2
    ∂fermionConfigMeasure S N ≤ _
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro a _
  have hx : Integrable (fun q => ‖WardPilot.second S u i a q‖^2) (fermionConfigMeasure S N) :=
    (Lp.memLp _).norm.integrable_sq
  have meas : Measurable (fun q : SectorConfig N => W (z - (q i).1)) :=
    mW.comp (measurable_const.sub (measurable_fst.comp (measurable_pi_apply i)))
  have hr : Integrable (fun q => W (z - (q i).1) * ‖WardPilot.second S u i a q‖^2)
      (fermionConfigMeasure S N) :=
    hx.bdd_mul meas.aestronglyMeasurable (c := 1) (.of_forall fun q => by
      rw [Real.norm_of_nonneg (hW _).1]; exact (hW _).2)
  apply integral_mono_of_nonneg (.of_forall fun q => by positivity) hr (.of_forall fun q => ?_)
  by_cases h : (q i).1 ∈ U
  · simp only [h, ite_true, dom _ h, le_refl]
  · simp only [h, ite_false, zero_mul]; exact mul_nonneg (hW _).1 (sq_nonneg _)

/-! ## The canonical shell transfer estimate and the reduction -/

/-- **Canonical shell transfer estimate (open).** On a fixed physical core
window of positive mass, the core window Hessian of every finite truncation
of the actual Gibbs columns is at most a constant plus a constant times the
count-weighted tagged kinetic energy `η(xᵢ)(1+Σχ)^(k+2)|∇ᵢΨ|²` and the pure
count moment `(1+N)^(2k+5)` on the window of radius `2a` about the same
centre, uniformly in the supercell, the centre and the truncation.

This is the output of the canonical transfer of the localized tag to
same-spin anchors on padded dyadic count shells (vacancy, Hardy,
short-range and field-difference costs), with the count shell `K` paid by
`(1+N)^(k+2)`. It is required at one
arbitrarily small window scale `a`. -/
def TaggedShellTransfer (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∃ k : ℕ, ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∃ m A₀ C₀ : ℝ, 0 < m ∧ 0 ≤ C₀ ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      ∃ core : Cell → ℝ, Measurable core ∧ (∀ x, core x ∈ Icc (0:ℝ) 1) ∧
        m ≤ (∫ z, core z ∂cellMeasure (Λ.supercell l hl)) ∧
        ∀ (J : ℕ) (y : Phys),
          TaggedHessian.windowHessian (Λ.supercell l hl) (Finset.range J) (canonicalGibbs B.levels) B.ψ
              core (greenProjection (Λ.supercell l hl) y) ≤
            A₀ + C₀ * ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
              (WardPilot.weightedKinetic (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
                  (physicalCountProfile (Λ.supercell l hl) y ha).val k (B.ψ t) +
                WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y a) (2*(k+2)+1) (B.ψ t))

/-- **Item (a) from the shell transfer.** The canonical shell transfer
estimate and the uniform exponential count moment give the localized
absorption inequality `A ≤ C(1+√A)` of the tagged Hessian. The square root
comes from the finite-volume integration by parts of the count-weighted
kinetic energy against the collar Hessian. -/
theorem taggedHessianLocalAbsorption_of_shellTransfer {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (moment : GibbsCountExpMoment Λ M β) (transfer : TaggedShellTransfer Λ M β) :
    TaggedHessianLocalAbsorption Λ M β := by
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
  filter_upwards [ev, eventually_ge_atTop L₀] with l hev hlL hl B
  obtain ⟨core, mc, cv, cm, hcore⟩ := hev hl B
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
  let p := canonicalGibbs B.levels
  let WK := ∑ t ∈ Finset.range J, p t *
    WardPilot.weightedKinetic S (physicalCountProfile S y ha).val (physicalCountProfile S y ha).val k (B.ψ t)
  let Mo := ∑ t ∈ Finset.range J, p t * WardPilot.moment S U mk (B.ψ t)
  let H := ∑ t ∈ Finset.range J, p t * WardPilot.localHess S U (B.ψ t)
  let Hc := TaggedHessian.windowHessian S (Finset.range J) p B.ψ (collarWindow S a) (greenProjection S y)
  have core_bd : TaggedHessian.windowHessian S (Finset.range J) p B.ψ core (greenProjection S y) ≤
      A₀ + C₀*(WK + Mo) := by
    have h := hcore J y
    rw [Finset.sum_congr rfl (fun t _ => mul_add (p t) _ _), Finset.sum_add_distrib] at h
    exact h
  -- integration by parts at the common parameter τ
  have hH : 0 ≤ H := Finset.sum_nonneg fun t _ => mul_nonneg (canonicalGibbs_pos _ _).le
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun q => by
      classical
      show 0 ≤ (if (q i).1 ∈ U then (1:ℝ) else 0) * _
      split_ifs <;> positivity)
  have HHc : H ≤ Hc := by
    apply Finset.sum_le_sum; intro t _
    exact mul_le_mul_of_nonneg_left (localHess_le_window S (B.ψ t) U _ mcol rcol _ (dcol y))
      (canonicalGibbs_pos _ _).le
  have hMo : 0 ≤ Mo := Finset.sum_nonneg fun t _ => mul_nonneg (canonicalGibbs_pos _ _).le
    (integral_nonneg fun q => by
      have : 0 ≤ WardPilot.patchN U q := Nat.cast_nonneg _
      positivity)
  have MoMb : Mo ≤ Mb := by
    have sub : U ⊆ radialCoreBall S y r := image_mono (closedBall_subset_closedBall ar)
    obtain ⟨sm, tb⟩ := B.window_moment_bound mk (measurableSet_radialCoreBall S y (2*a)) hb sub (mom B y).2
    refine le_trans ?_ tb
    exact Summable.sum_le_tsum _ (fun t _ => mul_nonneg (canonicalGibbs_pos _ _).le
      (integral_nonneg fun q => by
        have : 0 ≤ WardPilot.patchN U q := Nat.cast_nonneg _
        positivity)) sm
  let τ := 1 + Real.sqrt Hc
  have hHc : 0 ≤ Hc := hH.trans HHc
  have hτ : 1 ≤ τ := by dsimp only [τ]; linarith [Real.sqrt_nonneg Hc]
  have hτsq : Hc ≤ τ^2 := by
    dsimp only [τ]; nlinarith [Real.sq_sqrt hHc, Real.sqrt_nonneg Hc]
  have ibp := B.gibbs_count_energy P k (Finset.range J) τ (by linarith)
  change 2*τ*WK ≤ 3*(τ*cc + τ^2)*Mo + H at ibp
  have WKb : WK ≤ (3/2)*(cc+τ)*Mb + τ/2 := by
    have h1 : 3*(τ*cc + τ^2)*Mo ≤ 3*(τ*cc + τ^2)*Mb :=
      mul_le_mul_of_nonneg_left MoMb (by positivity)
    have h2 : 2*τ*WK ≤ 2*τ*((3/2)*(cc+τ)*Mb + τ/2) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  calc _ ≤ A₀ + C₀*(WK + Mo) := core_bd
    _ ≤ A₀ + C₀*(((3/2)*(cc+τ)*Mb + τ/2) + Mb) := by gcongr
    _ = _ := by dsimp only [τ]; ring

/-- **Physical Gibbs–Ward passage from the shell transfer.** The floor
readouts, the exponential count moment, the canonical shell transfer
estimate and the folded electronic force give the physical `WardLimit` for
every specified Gibbs limit measure. -/
theorem gibbsWardPassage_of_shellTransfer_and_force {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (floor : EventualSpectatorReadouts Λ M β)
    (moment : GibbsCountExpMoment Λ M β) (transfer : TaggedShellTransfer Λ M β)
    (force : ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      UniformElectronicForce Λ M β (nuclear Λ M G)) :
    GibbsWardPassage Λ M β :=
  gibbsWardPassage_of_absorption_and_force hβ floor
    (taggedHessianLocalAbsorption_of_shellTransfer moment transfer) force

end ThermalCrystals.PhysicalBoundary

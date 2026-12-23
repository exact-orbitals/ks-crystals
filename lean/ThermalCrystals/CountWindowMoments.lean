module

public import ThermalCrystals.TaggedHessianAverage
public import ThermalCrystals.CountCutoffOnBall
public import ThermalCrystals.SupercellInjectivityRadius
public import ThermalCrystals.EuclideanCalculus

/-! # Weighted kinetic energy and tagged Hessian

Integration by parts bounds the kinetic energy of the tagged electron, weighted by a power of the
count near it, by the tagged Hessian in the same ball and a moment of the count. The smooth
functions of the count have derivatives bounded independently of the supercell and the centre, and
the moments are bounded by the exponential moment of the local count. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Interacting
open RadialCountCutoff

/-! ### Derivatives of the smooth ball functions -/

theorem ballCount_translate (y : Phys) (a : ℝ) :
    ballCount y a = fun x => ballCount 0 a (x - y) := by
  funext x
  unfold ballCount
  congr 2
  show a⁻¹ • (x - y) = a⁻¹ • (x - y - 0)
  rw [sub_zero]

/-- The derivative in one coordinate direction. -/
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

/-- The first and second derivatives of the smooth ball function in the coordinate directions are
bounded independently of the centre. -/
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

/-! ### Periodized functions in one chart -/

/-- In a chart the periodized function and its derivatives are those of the function on `ℝ³` at
the lifted point, and they vanish outside the projected support. -/
theorem compactProfile_chart (S : Lattice) {f : Phys → ℝ} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (L : Cell → Phys) {D : Set Phys} (left : ∀ x ∈ D, L (greenProjection S x) = x)
    (supp : tsupport f ⊆ D) (θ : Cell) (j : Fin 3) :
    let F := compactProfilePeriodization S h hc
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
    let F := countProfile_cartesian S y ha
    let V := greenProjection S '' closedBall y (2*a)
    F.val θ = V.indicator (fun t => ballCount y a (L t)) θ ∧
    F.d j θ = V.indicator (fun t => axisDeriv (ballCount y a) j (L t)) θ ∧
    F.dd j θ = V.indicator (fun t => axisDeriv (axisDeriv (ballCount y a) j) j (L t)) θ :=
  compactProfile_chart S (ballCount_smooth y a)
    ((isCompact_closedBall y (2*a)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support y ha))
    L left (ballCount_support y ha) θ j

/-- The ball of radius `2a` about `y` on the torus. -/
abbrev countWindow (S : Lattice) (y : Phys) (a : ℝ) : Set Cell := torusBall S y (2*a)

theorem countWindow_eq (S : Lattice) (y : Phys) (a : ℝ) :
    countWindow S y a = greenProjection S '' closedBall y (2*a) := rfl

/-- The smooth functions of the count about any centre, with bounds of the derivatives that depend
neither on the supercell nor on the centre. -/
def windowProfiles (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 1 ≤ B)
    (bound : ∀ (x : Phys) (j : Fin 3),
      |axisDeriv (ballCount y a) j x| ≤ B ∧ |axisDeriv (axisDeriv (ballCount y a) j) j x| ≤ B)
    (fit : 2*a < greenInjectivityRadius S) :
    WeightedDerivatives.LocalProfiles S (countWindow S y a) B :=
  have lift := Crowding.windowCutoff_lift S y (by linarith : 0 ≤ 2*a) fit
  have L := lift.2.choose_spec
  have val (θ : Cell) (j : Fin 3) := countProfile_chart S y ha lift.2.choose L.2.1 θ j
  { η := countProfile_cartesian S y ha
    χ := countProfile_cartesian S y ha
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
      have b₁ : |(countProfile_cartesian S y ha).d j θ| ≤ B := by
        rw [(val θ j).2.1]
        by_cases m : θ ∈ greenProjection S '' closedBall y (2*a)
        · rw [indicator_of_mem m]; exact (bound _ j).1
        · rw [indicator_of_notMem m, abs_zero]; linarith
      have b₂ : |(countProfile_cartesian S y ha).dd j θ| ≤ B := by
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

/-! ### Moments of the count -/

/-- Finitely many balls of radius `s` cover the ball of radius `ρ`. -/
theorem exists_finset_ball_cover (ρ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ V : Finset Phys, closedBall (0:Phys) ρ ⊆ ⋃ v ∈ V, closedBall v s := by
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0:Phys) ρ).elim_nhds_subcover (fun x => closedBall x s)
    (fun x _ => closedBall_mem_nhds x hs)
  exact ⟨t, ht⟩

theorem mem_shift_of_cover {y p : Phys} {ρ s : ℝ} {V : Finset Phys}
    (hV : closedBall (0:Phys) ρ ⊆ ⋃ v ∈ V, closedBall v s) (hp : p ∈ closedBall y ρ) :
    ∃ v ∈ V, p ∈ closedBall (y + v) s := by
  have h0 : p - y ∈ closedBall (0:Phys) ρ := by
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact mem_closedBall.mp hp
  obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp (hV h0)
  refine ⟨v, hv, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hpv ⊢
  rwa [show p - (y + v) = p - y - v by abel]

/-- The count in a set is at most the sum of the counts in sets that cover it. -/
theorem electronCount_le_sum_cover {ι : Type*} {s : Finset ι} {V : Set Cell}
    {W : ι → Set Cell} (cover : V ⊆ ⋃ j ∈ s, W j) {N : ℕ} (x : Fin N → Cell × Fin 2) :
    electronCount V x ≤ ∑ j ∈ s, electronCount (W j) x := by
  classical
  simp only [electronCount_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases hv : (x i).1 ∈ V
  · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (cover hv)
    refine (show V.indicator (fun _ => (1 : ℝ)) (x i).1 =
      (W j).indicator (fun _ => (1 : ℝ)) (x i).1 by simp [hv, hx]).le.trans ?_
    exact Finset.single_le_sum (fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hj
  · rw [Set.indicator_of_notMem hv]
    exact Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- A power of the count is bounded by the exponential of its power `5/4`. -/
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

/-- **The exponential moment of the count.** For every radius `R` there are `c > 0` and `C` such
that `⟨exp (c N_B^{5/4})⟩ ≤ C` in every state of the family and for every ball `B` of radius `R`. -/
def CountExpMoment (𝒮 : StateFamily M β) : Prop :=
  ∀ R : ℝ, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {l : ℕ} {hl : 1 ≤ l}, ∀ B ∈ 𝒮 l hl, ∀ z : Phys,
    (∫ x, Real.exp (c * (electronCount (N := M.q*l^3) (torusBall (Λ.supercell l hl) z R) x)^(5/4:ℝ))
      ∂B.configurationLaw) ≤ C

theorem integrable_exp_count {N : ℕ} (ν : Measure (SectorConfig N)) [IsFiniteMeasure ν]
    {U : Set Cell} (hU : MeasurableSet U) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x => Real.exp (c * (electronCount (N := N) U x)^(5/4:ℝ))) ν := by
  refine Integrable.of_bound (C := Real.exp (c * (N:ℝ)^(5/4:ℝ)))
    (((measurable_electronCount hU).pow_const _).const_mul _).exp.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (electronCount_nonneg U x)
    (electronCount_le_card U x) (by norm_num)) hc)

/-- An exponential moment of the count in the balls of one radius gives one for every radius,
because a ball of any radius is covered by finitely many of them. -/
theorem countExpMoment_of_radius {𝒮 : StateFamily M β} {r c D : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hD : 0 ≤ D) (bound : ∀ {l : ℕ} {hl : 1 ≤ l}, ∀ B ∈ 𝒮 l hl, ∀ z : Phys,
      (∫ x, Real.exp (c * (electronCount (N := M.q*l^3) (torusBall (Λ.supercell l hl) z r) x)^(5/4:ℝ))
        ∂B.configurationLaw) ≤ D) : CountExpMoment 𝒮 := by
  intro R
  obtain ⟨V₀, hV₀⟩ := exists_finset_ball_cover R hr
  let V := insert (0:Phys) V₀
  have ne : V.Nonempty := Finset.insert_nonempty _ _
  let K : ℝ := V.card
  have hK : 0 < K := Nat.cast_pos.mpr ne.card_pos
  have hKp : 0 < K^(5/4:ℝ) := Real.rpow_pos_of_pos hK _
  refine ⟨c / K^(5/4:ℝ), by positivity, K*D, by positivity, fun {l hl} B hB z => ?_⟩
  let S := Λ.supercell l hl
  let n (v : Phys) (x : SectorConfig (M.q*l^3)) := electronCount (torusBall S (z+v) r) x
  have cover : torusBall S z R ⊆ ⋃ v ∈ V, torusBall S (z+v) r := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v, hv, hpv⟩ := mem_shift_of_cover hV₀ hp
    exact mem_iUnion₂.mpr ⟨v, Finset.mem_insert_of_mem hv, p, hpv, rfl⟩
  have point (x : SectorConfig (M.q*l^3)) :
      Real.exp (c / K^(5/4:ℝ) * (electronCount (torusBall S z R) x)^(5/4:ℝ)) ≤
        ∑ v ∈ V, Real.exp (c * (n v x)^(5/4:ℝ)) := by
    obtain ⟨v, hv, most⟩ := V.exists_max_image (fun v => n v x) ne
    have count : electronCount (torusBall S z R) x ≤ K * n v x := by
      refine (electronCount_le_sum_cover cover x).trans ((Finset.sum_le_sum most).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have power := Real.rpow_le_rpow (electronCount_nonneg _ x) count (by norm_num : (0:ℝ) ≤ 5/4)
    rw [Real.mul_rpow hK.le (electronCount_nonneg _ x)] at power
    refine le_trans (Real.exp_le_exp.mpr ?_)
      (Finset.single_le_sum (f := fun v => Real.exp (c * (n v x)^(5/4:ℝ)))
        (fun _ _ => (Real.exp_pos _).le) hv)
    calc _ ≤ c / K^(5/4:ℝ) * (K^(5/4:ℝ) * (n v x)^(5/4:ℝ)) :=
          mul_le_mul_of_nonneg_left power (by positivity)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hKp.ne']
  have int (v : Phys) := integrable_exp_count B.configurationLaw
    (measurableSet_radialCoreBall S (z+v) r) hc.le
  calc _ ≤ ∫ x, ∑ v ∈ V, Real.exp (c * (n v x)^(5/4:ℝ)) ∂B.configurationLaw :=
        integral_mono (integrable_exp_count _ (measurableSet_radialCoreBall S z R) (by positivity))
          (integrable_finsetSum _ fun v _ => int v) point
    _ = ∑ v ∈ V, ∫ x, Real.exp (c * (n v x)^(5/4:ℝ)) ∂B.configurationLaw :=
        integral_finsetSum _ fun v _ => int v
    _ ≤ ∑ _v ∈ V, D := Finset.sum_le_sum fun v _ => bound B hB (z+v)
    _ = K*D := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The moments of the count.** For every radius and every power, the moment of the count in a
ball is bounded uniformly in the supercell, the state and the centre. -/
theorem CountExpMoment.moment {𝒮 : StateFamily M β} (h : CountExpMoment 𝒮) (R : ℝ) (p : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {l : ℕ} {hl : 1 ≤ l}, ∀ B ∈ 𝒮 l hl, ∀ z : Phys,
      ∫⁻ x, ENNReal.ofReal ((1 + electronCount (torusBall (Λ.supercell l hl) z R) x)^p)
        ∂B.configurationLaw ≤ ENNReal.ofReal C := by
  obtain ⟨c, hc, C, hC, bound⟩ := h R
  let K := p.factorial * Real.exp (2*c) / c^p
  have hK : 0 ≤ K := by positivity
  refine ⟨K*C, by positivity, fun {l hl} B hB z => ?_⟩
  have int := (integrable_exp_count B.configurationLaw
    (measurableSet_radialCoreBall (Λ.supercell l hl) z R) hc.le).const_mul K
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (pow_le_exp_rpow p hc (electronCount_nonneg _ x))).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal int
    (ae_of_all _ fun x => mul_nonneg hK (Real.exp_pos _).le), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (bound B hB z) hK)

/-- The moments of the count, summed over finitely many levels. -/
theorem CountExpMoment.sum_moment {𝒮 : StateFamily M β} (h : CountExpMoment 𝒮) (R : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℕ} {hl : 1 ≤ l}, ∀ B ∈ 𝒮 l hl, ∀ (z : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, B.weight t *
        ∫ x, (1 + electronCount (torusBall (Λ.supercell l hl) z R) x)^p * ‖B.ψ t x‖^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤ C := by
  obtain ⟨C, hC, bound⟩ := h.moment R p
  refine ⟨C, hC, fun {l hl} B hB z J => ?_⟩
  let F (x : SectorConfig (M.q*l^3)) := (1 + electronCount (torusBall (Λ.supercell l hl) z R) x)^p
  have hF : Measurable F :=
    ((measurable_electronCount (measurableSet_radialCoreBall _ z R)).const_add 1).pow_const p
  have F0 (x) : 0 ≤ F x := pow_nonneg (by linarith [electronCount_nonneg (torusBall (Λ.supercell l hl) z R) x]) p
  obtain ⟨sm, eq⟩ := B.bounded_observable F hF (C := (1 + (M.q*l^3:ℕ))^p) fun x =>
    ⟨F0 x, pow_le_pow_left₀ (by linarith [electronCount_nonneg (torusBall (Λ.supercell l hl) z R) x])
      (by linarith [electronCount_le_card (torusBall (Λ.supercell l hl) z R) x]) p⟩
  have total : (∫ x, F x ∂B.configurationLaw) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ F0) hF.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC (bound B hB z)
  refine le_trans (le_of_eq ?_) ((sm.sum_le_tsum (Finset.range J) fun t _ => mul_nonneg
    (B.weight_nonneg t) (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (F0 x))).trans
      (eq.trans_le total))
  exact Finset.sum_congr rfl fun t _ => by simp only [F, mul_comm]

/-! ### Integration by parts, summed over the levels -/

/-- **Integration by parts.** The weighted kinetic energy of finitely many levels is bounded by
their tagged Hessian in the ball and a moment of the count, with a parameter `τ`. -/
theorem StateMixture.count_energy (B : StateMixture M β l hl) {U : Set Cell} {Bd : ℝ}
    (P : WeightedDerivatives.LocalProfiles (Λ.supercell l hl) U Bd) (k : ℕ) (J : Finset ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    2*τ*(∑ t ∈ J, B.weight t *
        WeightedDerivatives.weightedKinetic (Λ.supercell l hl) P.η.val P.χ.val k (B.ψ t)) ≤
      3*(τ*WeightedDerivatives.cutoffCost k Bd + τ^2) *
        (∑ t ∈ J, B.weight t * WeightedDerivatives.moment (Λ.supercell l hl) U (2*(k+2)+1) (B.ψ t)) +
      ∑ t ∈ J, B.weight t * WeightedDerivatives.localHess (Λ.supercell l hl) U (B.ψ t) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have h := WeightedDerivatives.count_energy_parameter P k (B.ψ t) (B.graph t) τ hτ
  have hp := (B.weight_nonneg t)
  nlinarith [mul_le_mul_of_nonneg_left h hp]

/-! ### The larger ball -/

/-- The periodized smooth function of the ball of radius `2a` about the origin. -/
def collarWindow (S : Lattice) (a : ℝ) (w : Cell) : ℝ := periodizedSmear S (ballCount 0 (2*a)) w

theorem collarWindow_props (S : Lattice) {a : ℝ} (ha : 0 < a) (fit : 2*(2*a) < greenInjectivityRadius S) :
    Measurable (collarWindow S a) ∧ (∀ w, collarWindow S a w ∈ Icc (0:ℝ) 1) ∧
    (∫ w, collarWindow S a w ∂cellMeasure S) = ∫ x, ballCount 0 (2*a) x := by
  have h2a : 0 < 2*a := by linarith
  have sm := ballCount_smooth (0:Phys) (2*a)
  have supp := ballCount_support (0:Phys) h2a
  have cs : HasCompactSupport (ballCount (0:Phys) (2*a)) :=
    (isCompact_closedBall (0:Phys) (2*(2*a))).of_isClosed_subset (isClosed_tsupport _) supp
  obtain ⟨_, L, _, left, _⟩ := Crowding.windowCutoff_lift S 0 (by linarith : 0 ≤ 2*(2*a)) fit
  have val (w : Cell) := chart_periodized S L left supp w
  refine ⟨(continuous_of_isSmoothCell (periodizedSmear_smooth S sm cs)).measurable, fun w => ?_,
    periodizedSmear_mass S sm cs⟩
  · change periodizedSmear S _ w ∈ _
    rw [val w]
    by_cases mem : w ∈ greenProjection S '' closedBall 0 (2*(2*a))
    · rw [indicator_of_mem mem]; exact ballCount_range _ _ _
    · rw [indicator_of_notMem mem]; exact ⟨le_rfl, zero_le_one⟩

end ThermalCrystals.Interacting

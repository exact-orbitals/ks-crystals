import ThermalCrystals.PhysicalSpectatorLocalDonorCollarMollifier

/-! # The physical chart of one spin row of the supercell mode space

A closed physical ball `closedBall 0 A` with `A` below the injectivity radius
projects injectively onto the supercell. The fixed measurable section
`chartSection S A` inverts the projection on the ball. The pushforward of the
physical volume on the ball is exactly the supercell measure on its image.

`chartMode S A s g` inserts a square-integrable Euclidean function `g` on the
ball into spin row `s` of the actual one-electron mode space. It is an
isometry, and its inner product with any mode `F` is the physical integral of
`conj g` against the pullback `x ↦ F (greenProjection S x, s)`. The pullback of
every mode is square integrable on the ball, with norm at most the mode norm.
These are the identities that move the adjoint readout `T* P T w`
into the Euclidean chart, where the interior elliptic estimate
and Gagliardo–Nirenberg act.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

open Classical in
/-- A fixed measurable section of the projection, inverse to it on the
physical ball of radius `A` when `A` is below the injectivity radius. -/
def chartSection (S : Lattice) (A : ℝ) : Cell → Phys :=
  if h : 0 ≤ A ∧ A < greenInjectivityRadius S then
    Classical.choose (physical_collar_lift S h.1 h.2) else fun _ => 0

theorem chartSection_spec (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S) :
    Measurable (chartSection S A) ∧ (∀ θ, greenProjection S (chartSection S A θ) = θ) ∧
      (∀ y ∈ closedBall 0 A, chartSection S A (greenProjection S y) = y) ∧
      ∀ (f : Phys → ℝ), tsupport f ⊆ closedBall 0 A → ∀ θ,
        periodizedSmear S f θ = f (chartSection S A θ) := by
  have h : 0 ≤ A ∧ A < greenInjectivityRadius S := ⟨hA, fit⟩
  unfold chartSection
  rw [dite_cond_eq_true (eq_true h)]
  exact Classical.choose_spec (physical_collar_lift S h.1 h.2)

theorem measurable_greenProjection (S : Lattice) : Measurable (greenProjection S) :=
  measurable_liftId S

private theorem cellMeasure_ne_top (S : Lattice) (E : Set Cell) : cellMeasure S E ≠ ∞ := by
  have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  rw [cellMeasure, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- The section pushes the supercell measure forward to the physical volume
on the ball. -/
theorem chart_restrict_volume (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S) :
    (Measure.map (chartSection S A) (cellMeasure S)).restrict (closedBall 0 A) =
      volume.restrict (closedBall 0 A) := by
  obtain ⟨pm, _, _, eval⟩ := chartSection_spec S hA fit
  ext E hE
  have hF : MeasurableSet (E ∩ closedBall (0:Phys) A) := hE.inter measurableSet_closedBall
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE, Measure.map_apply pm hF]
  set F := E ∩ closedBall (0:Phys) A
  let η : Phys → ℝ := F.indicator 1
  have supp : tsupport η ⊆ closedBall 0 A :=
    closure_minimal (Set.support_indicator_subset.trans inter_subset_right) isClosed_closedBall
  have per : periodizedSmear S η = (chartSection S A ⁻¹' F).indicator 1 := by
    funext θ
    rw [eval η supp θ]
    rfl
  have hFfin : volume F ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  have hi : Integrable η volume := (integrable_indicator_iff hF).2 (integrableOn_const hFfin)
  have hc : HasCompactSupport η :=
    (isCompact_closedBall (0:Phys) A).of_isClosed_subset (isClosed_tsupport _) supp
  have hmeas : AEStronglyMeasurable (periodizedSmear S η) μcell := by
    rw [per]
    exact (measurable_const.indicator (pm hF)).aestronglyMeasurable
  have key := integral_periodized_of_integrable S hi hc hmeas
  rw [per, integral_indicator_one (pm hF), integral_indicator_one hF] at key
  exact (ENNReal.toReal_eq_toReal_iff' (cellMeasure_ne_top S _) hFfin).1 key

/-- The image of the ball, as the preimage of the ball under the section. -/
def chartImage (S : Lattice) (A : ℝ) : Set Cell := chartSection S A ⁻¹' closedBall 0 A

theorem measurableSet_chartImage (S : Lattice) {A : ℝ} (hA : 0 ≤ A)
    (fit : A < greenInjectivityRadius S) : MeasurableSet (chartImage S A) :=
  (chartSection_spec S hA fit).1 measurableSet_closedBall

private theorem measurable_spinPoint (S : Lattice) (s : Fin 2) :
    Measurable (fun x : Phys => (greenProjection S x, s)) :=
  (measurable_greenProjection S).prodMk measurable_const

/-- **Chart identity in one spin row.** The physical volume on the ball, moved
to spin row `s`, is the space-spin measure on the image of the ball in that row. -/
theorem chart_spin_map (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) :
    Measure.map (fun x => (greenProjection S x, s)) (volume.restrict (closedBall 0 A)) =
      (spaceSpinMeasure S).restrict (chartImage S A ×ˢ {s}) := by
  obtain ⟨pm, right, _, _⟩ := chartSection_spec S hA fit
  have hV := measurableSet_chartImage S hA fit
  ext E hE
  let Es : Set Cell := (fun θ => (θ, s)) ⁻¹' E
  have hEs : MeasurableSet Es := measurable_prodMk_right hE
  rw [Measure.map_apply (measurable_spinPoint S s) hE, Measure.restrict_apply hE]
  have hpre : (fun x => (greenProjection S x, s)) ⁻¹' E = greenProjection S ⁻¹' Es := rfl
  have hset : E ∩ chartImage S A ×ˢ {s} = (Es ∩ chartImage S A) ×ˢ {s} := by
    ext ⟨θ, k⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_preimage, Es]
    constructor
    · rintro ⟨h1, h2, rfl⟩; exact ⟨⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2, rfl⟩
  rw [hpre, hset, Measure.prod_prod, Measure.count_singleton, mul_one]
  have hmes : MeasurableSet (greenProjection S ⁻¹' Es) := measurable_greenProjection S hEs
  rw [Measure.restrict_apply hmes, ← Measure.restrict_apply hmes, ← chart_restrict_volume S hA fit,
    Measure.restrict_apply hmes, Measure.map_apply pm (hmes.inter measurableSet_closedBall)]
  congr 1
  ext θ
  simp only [Set.mem_preimage, Set.mem_inter_iff, chartImage, right θ]

theorem chart_spin_map_le (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) :
    Measure.map (fun x => (greenProjection S x, s)) (volume.restrict (closedBall 0 A)) ≤
      spaceSpinMeasure S := by
  rw [chart_spin_map S hA fit s]
  exact Measure.restrict_le_self

/-- A space-spin integrand supported in the chart image of row `s` is
integrated in the physical chart. -/
theorem chart_pull_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Lattice)
    {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S) (s : Fin 2) {k : Cell × Fin 2 → E}
    (hk : AEStronglyMeasurable k (spaceSpinMeasure S))
    (zero : ∀ t, t ∉ chartImage S A ×ˢ {s} → k t = 0) :
    (∫ t, k t ∂spaceSpinMeasure S) = ∫ x in closedBall 0 A, k (greenProjection S x, s) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero, ← chart_spin_map S hA fit s,
    integral_map (measurable_spinPoint S s).aemeasurable
      (hk.mono_measure (chart_spin_map_le S hA fit s))]

/-- The spin-row pullback of a mode is square integrable on the ball, with
norm at most the norm of the mode. -/
theorem chart_pull_memLp (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) (F : Mode S) :
    MemLp (fun x => F (greenProjection S x, s)) 2 (volume.restrict (closedBall 0 A)) ∧
      eLpNorm (fun x => F (greenProjection S x, s)) 2 (volume.restrict (closedBall 0 A)) ≤
        eLpNorm F 2 (spaceSpinMeasure S) := by
  have hF := (Lp.memLp F).aestronglyMeasurable
  have eq : eLpNorm (fun x => F (greenProjection S x, s)) 2 (volume.restrict (closedBall 0 A)) =
      eLpNorm F 2 (Measure.map (fun x => (greenProjection S x, s))
        (volume.restrict (closedBall 0 A))) :=
    (eLpNorm_map_measure (hF.mono_measure (chart_spin_map_le S hA fit s))
      (measurable_spinPoint S s).aemeasurable).symm
  have le : eLpNorm (fun x => F (greenProjection S x, s)) 2 (volume.restrict (closedBall 0 A)) ≤
      eLpNorm F 2 (spaceSpinMeasure S) :=
    eq.trans_le (eLpNorm_mono_measure _ (chart_spin_map_le S hA fit s))
  exact ⟨le.trans_lt (Lp.eLpNorm_lt_top F), le⟩

/-! ## The chart embedding of a spin row -/

/-- Values of the chart embedding: the function on the ball, read through the
section, in spin row `s`, and zero elsewhere. -/
def chartFun (S : Lattice) (A : ℝ) (s : Fin 2) (g : Phys → ℂ) (t : Cell × Fin 2) : ℂ :=
  if t.2 = s then (closedBall (0:Phys) A).indicator g (chartSection S A t.1) else 0

theorem chartFun_zero (S : Lattice) (A : ℝ) (s : Fin 2) (g : Phys → ℂ) (t : Cell × Fin 2)
    (ht : t ∉ chartImage S A ×ˢ {s}) : chartFun S A s g t = 0 := by
  unfold chartFun
  split_ifs with h
  · apply Set.indicator_of_notMem
    intro hm
    exact ht ⟨hm, h⟩
  · rfl

theorem chartFun_pull (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) (g : Phys → ℂ) {x : Phys} (hx : x ∈ closedBall 0 A) :
    chartFun S A s g (greenProjection S x, s) = g x := by
  obtain ⟨_, _, left, _⟩ := chartSection_spec S hA fit
  simp only [chartFun, if_true, left x hx, Set.indicator_of_mem hx]

theorem chartFun_add (S : Lattice) (A : ℝ) (s : Fin 2) (g₁ g₂ : Phys → ℂ) :
    chartFun S A s (g₁ + g₂) = chartFun S A s g₁ + chartFun S A s g₂ := by
  funext t
  unfold chartFun
  by_cases h : t.2 = s
  · simp only [h, if_true, Pi.add_apply]
    by_cases hx : chartSection S A t.1 ∈ closedBall (0:Phys) A
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · simp [h]

theorem chartFun_smul (S : Lattice) (A : ℝ) (s : Fin 2) (c : ℂ) (g : Phys → ℂ) :
    chartFun S A s (c • g) = c • chartFun S A s g := by
  funext t
  unfold chartFun
  by_cases h : t.2 = s
  · simp only [h, if_true, Pi.smul_apply]
    by_cases hx : chartSection S A t.1 ∈ closedBall (0:Phys) A
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · simp [h]

theorem chartFun_aestronglyMeasurable (S : Lattice) {A : ℝ} (hA : 0 ≤ A)
    (fit : A < greenInjectivityRadius S) (s : Fin 2) {g : Phys → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (closedBall 0 A))) :
    AEStronglyMeasurable (chartFun S A s g) (spaceSpinMeasure S) := by
  obtain ⟨pm, -, -, -⟩ := chartSection_spec S hA fit
  have hm : AEStronglyMeasurable ((closedBall (0:Phys) A).indicator g)
      (Measure.map (chartSection S A) (cellMeasure S)) :=
    (aestronglyMeasurable_indicator_iff measurableSet_closedBall).2
      (by rw [chart_restrict_volume S hA fit]; exact hg)
  have hG : AEStronglyMeasurable (fun θ => (closedBall (0:Phys) A).indicator g (chartSection S A θ))
      (cellMeasure S) := hm.comp_aemeasurable pm.aemeasurable
  have hrow : Measurable (fun t : Cell × Fin 2 => if t.2 = s then (1:ℂ) else 0) :=
    (measurable_of_countable (fun k : Fin 2 => if k = s then (1:ℂ) else 0)).comp measurable_snd
  have eq : chartFun S A s g = fun t => (if t.2 = s then (1:ℂ) else 0) *
      (closedBall (0:Phys) A).indicator g (chartSection S A t.1) := by
    funext t
    unfold chartFun
    split_ifs <;> simp
  rw [eq]
  exact hrow.aestronglyMeasurable.mul hG.comp_fst

theorem chartFun_memLp (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) {g : Phys → ℂ} (hg : MemLp g 2 (volume.restrict (closedBall 0 A))) :
    MemLp (chartFun S A s g) 2 (spaceSpinMeasure S) ∧
      eLpNorm (chartFun S A s g) 2 (spaceSpinMeasure S) =
        eLpNorm g 2 (volume.restrict (closedBall 0 A)) := by
  have hk := chartFun_aestronglyMeasurable S hA fit s hg.aestronglyMeasurable
  have hV := measurableSet_chartImage S hA fit
  have supp : Function.support (chartFun S A s g) ⊆ chartImage S A ×ˢ {s} := by
    intro t ht
    by_contra h
    exact ht (chartFun_zero S A s g t h)
  have eq : eLpNorm (chartFun S A s g) 2 (spaceSpinMeasure S) =
      eLpNorm g 2 (volume.restrict (closedBall 0 A)) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hk supp, ← chart_spin_map S hA fit s,
      eLpNorm_map_measure (hk.mono_measure (chart_spin_map_le S hA fit s))
        (measurable_spinPoint S s).aemeasurable]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact chartFun_pull S hA fit s g hx
  have hm : MemLp (chartFun S A s g) 2 (spaceSpinMeasure S) := by
    rw [memLp_iff, eq]; exact hg
  exact ⟨hm, eq⟩

open Classical in
/-- **The chart embedding of spin row `s`.** -/
def chartMode (S : Lattice) (A : ℝ) (s : Fin 2) (g : Phys → ℂ) : Mode S :=
  if h : MemLp (chartFun S A s g) 2 (spaceSpinMeasure S) then h.toLp _ else 0

theorem chartMode_ae (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) {g : Phys → ℂ} (hg : MemLp g 2 (volume.restrict (closedBall 0 A))) :
    (chartMode S A s g : Cell × Fin 2 → ℂ) =ᵐ[spaceSpinMeasure S] chartFun S A s g := by
  have h := (chartFun_memLp S hA fit s hg).1
  unfold chartMode
  rw [dite_cond_eq_true (eq_true h)]
  exact MemLp.coeFn_toLp h

theorem chartMode_norm (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) {g : Phys → ℂ} (hg : MemLp g 2 (volume.restrict (closedBall 0 A))) :
    ‖chartMode S A s g‖ = (eLpNorm g 2 (volume.restrict (closedBall 0 A))).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (chartMode_ae S hA fit s hg),
    (chartFun_memLp S hA fit s hg).2]

/-- **Chart pairing.** -/
theorem chartMode_inner (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) {g : Phys → ℂ} (hg : MemLp g 2 (volume.restrict (closedBall 0 A))) (F : Mode S) :
    inner ℂ (chartMode S A s g) F =
      ∫ x in closedBall 0 A, conj (g x) * F (greenProjection S x, s) := by
  rw [L2.inner_def]
  have hk : AEStronglyMeasurable (fun t => conj (chartFun S A s g t) * F t) (spaceSpinMeasure S) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (chartFun_aestronglyMeasurable S hA fit s hg.aestronglyMeasurable)).mul
      (Lp.memLp F).aestronglyMeasurable
  calc
    (∫ t, inner ℂ (chartMode S A s g t) (F t) ∂spaceSpinMeasure S) =
        ∫ t, conj (chartFun S A s g t) * F t ∂spaceSpinMeasure S := by
      apply integral_congr_ae
      filter_upwards [chartMode_ae S hA fit s hg] with t ht
      rw [ht, RCLike.inner_apply, mul_comm]
    _ = ∫ x in closedBall 0 A, conj (chartFun S A s g (greenProjection S x, s)) *
          F (greenProjection S x, s) :=
      chart_pull_integral S hA fit s hk (fun t ht => by rw [chartFun_zero S A s g t ht]; simp)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      simp only [chartFun_pull S hA fit s g hx]

theorem chartMode_add (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) {g₁ g₂ : Phys → ℂ} (h₁ : MemLp g₁ 2 (volume.restrict (closedBall 0 A)))
    (h₂ : MemLp g₂ 2 (volume.restrict (closedBall 0 A))) :
    chartMode S A s (g₁ + g₂) = chartMode S A s g₁ + chartMode S A s g₂ := by
  apply Lp.ext
  filter_upwards [chartMode_ae S hA fit s (h₁.add h₂), chartMode_ae S hA fit s h₁,
    chartMode_ae S hA fit s h₂, Lp.coeFn_add (chartMode S A s g₁) (chartMode S A s g₂)]
    with t e e₁ e₂ e₃
  rw [e, e₃, Pi.add_apply, e₁, e₂, chartFun_add]
  rfl

theorem chartMode_smul (S : Lattice) {A : ℝ} (hA : 0 ≤ A) (fit : A < greenInjectivityRadius S)
    (s : Fin 2) (c : ℂ) {g : Phys → ℂ} (hg : MemLp g 2 (volume.restrict (closedBall 0 A))) :
    chartMode S A s (c • g) = c • chartMode S A s g := by
  apply Lp.ext
  filter_upwards [chartMode_ae S hA fit s (hg.const_smul c), chartMode_ae S hA fit s hg,
    Lp.coeFn_smul c (chartMode S A s g)] with t e e₁ e₂
  rw [e, e₂, Pi.smul_apply, e₁, chartFun_smul]
  rfl

end ThermalCrystals.PhysicalSpectator

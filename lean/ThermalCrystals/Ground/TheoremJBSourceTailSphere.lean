import ThermalCrystals.Ground.TheoremJLocalJetHolder
import ThermalCrystals.Ground.AngularProjection

/-!
# Theorem J (R-inst-B): sphere bounds of the angular tail of the field

`tail_sphere_bounds`: let `Ft(x, y)` be a strongly measurable field and `J x` a local `H²_y` jet
that represents `Ft(x, ·)` on the receiver ball `B_s` for almost every `x` of `B_ρ`, with the sphere
bound `∫_{S²} ‖J(rω)‖²_{H²(B_s)} dσ ≤ D(r)` for almost every `r ∈ (0, ρ/2]` (the shape of the high-degree sphere bound).
Then, by the local jet Hölder embedding (KJL), for almost every such `r`:
* for almost every `y ∈ B_{s/2}`, `∫_{S²} ‖Ft(rω, y)‖ dσ ≤ C √D(r)`;
* for almost every pair `y, y' ∈ B_{s/2}`, `∫_{S²} ‖Ft(rω, y) − Ft(rω, y')‖ dσ ≤ C √D(r) √‖y − y'‖`.

The pointwise-in-`ω` Hölder bounds are moved to almost every `y` by Fubini on
`S² × B_{s/2}` through a measurable modification of `ω ↦ ‖J(rω)‖²_{H²}`; no measurability of the
jet in `x` is needed.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground

/-- `∫ √f ≤ (1 + μ(univ))/2 · √D` when `0 ≤ f` and `∫ f ≤ D`. -/
theorem integral_sqrt_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) {D : ℝ} (hD : ∫ a, f a ∂μ ≤ D) :
    Integrable (fun a => Real.sqrt (f a)) μ ∧
      ∫ a, Real.sqrt (f a) ∂μ ≤ (1 + μ.real univ) / 2 * Real.sqrt D := by
  have hm : AEStronglyMeasurable (fun a => Real.sqrt (f a)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.1
  have hdom : Integrable (fun a => (1 + f a) / 2) μ := ((integrable_const 1).add hf).div_const 2
  have hI : Integrable (fun a => Real.sqrt (f a)) μ := by
    refine hdom.mono' hm ?_
    filter_upwards [hf0] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := Real.sq_sqrt (show 0 ≤ f a from ha)
    nlinarith [sq_nonneg (Real.sqrt (f a) - 1), Real.sqrt_nonneg (f a)]
  refine ⟨hI, ?_⟩
  have hint0 : 0 ≤ ∫ a, f a ∂μ := integral_nonneg_of_ae hf0
  rcases le_or_gt D 0 with hD0 | hD0
  · have hz : ∫ a, f a ∂μ = 0 := le_antisymm (hD.trans hD0) hint0
    have hfz := (integral_eq_zero_iff_of_nonneg_ae hf0 hf).1 hz
    have : ∫ a, Real.sqrt (f a) ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
        filter_upwards [hfz] with a ha; simp [ha])]
      simp
    rw [this, Real.sqrt_eq_zero'.2 hD0, mul_zero]
  · set t := Real.sqrt D with ht
    have htp : 0 < t := Real.sqrt_pos.2 hD0
    have hpt : ∀ᵐ a ∂μ, Real.sqrt (f a) ≤ (f a / t + t) / 2 := by
      filter_upwards [hf0] with a ha
      have h := Real.sq_sqrt (show 0 ≤ f a from ha)
      rw [div_add' _ _ _ htp.ne', div_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.sqrt (f a) - t)]
    have hdom' : Integrable (fun a => (f a / t + t) / 2) μ :=
      ((hf.div_const t).add (integrable_const t)).div_const 2
    calc ∫ a, Real.sqrt (f a) ∂μ ≤ ∫ a, (f a / t + t) / 2 ∂μ := integral_mono_ae hI hdom' hpt
      _ = ((∫ a, f a ∂μ) / t + μ.real univ * t) / 2 := by
          rw [integral_div, integral_add (hf.div_const t) (integrable_const t), integral_div,
            integral_const, smul_eq_mul]
      _ ≤ (D / t + μ.real univ * t) / 2 := by gcongr
      _ = (1 + μ.real univ) / 2 * t := by
          have : D = t * t := (Real.mul_self_sqrt hD0.le).symm
          rw [this]; field_simp

/-- **Slice bound.** If `G(ω, y)² ≤ a(y) λ(ω)` for almost every `ω` and then almost every `y`,
with `λ ≥ 0` integrable and `∫ λ ≤ D`, then for almost every `y`,
`∫ G(·, y) ≤ √a(y) (1 + σ(S²))/2 √D`. -/
theorem sphere_slice_bound {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {G : sphere (0 : Phys) 1 × Y → ℝ} (hG : Measurable G) (hG0 : ∀ q, 0 ≤ G q)
    {lam : sphere (0 : Phys) 1 → ℝ} (hlam : Measurable lam) (hint : Integrable lam sphMeasure)
    (h0 : 0 ≤ᵐ[sphMeasure] lam) {D : ℝ} (hD : ∫ ω, lam ω ∂sphMeasure ≤ D)
    {a : Y → ℝ} (ha : Measurable a) (ha0 : ∀ y, 0 ≤ a y)
    (hb : ∀ᵐ ω ∂sphMeasure, ∀ᵐ y ∂ν, G (ω, y) ^ 2 ≤ a y * lam ω) :
    ∀ᵐ y ∂ν, Integrable (fun ω => G (ω, y)) sphMeasure ∧
      ∫ ω, G (ω, y) ∂sphMeasure ≤
        Real.sqrt (a y) * ((1 + sphMeasure.real univ) / 2 * Real.sqrt D) := by
  have hS : MeasurableSet {q : sphere (0 : Phys) 1 × Y | G (q.1, q.2) ^ 2 ≤ a q.2 * lam q.1} :=
    measurableSet_le (hG.pow_const 2) ((ha.comp measurable_snd).mul (hlam.comp measurable_fst))
  have hb' := (Measure.ae_ae_comm (μ := sphMeasure) (ν := ν)
    (p := fun ω y => G (ω, y) ^ 2 ≤ a y * lam ω) hS).1 hb
  obtain ⟨hsI, hsle⟩ := integral_sqrt_le h0 hint hD
  filter_upwards [hb'] with y hy
  have hpt : ∀ᵐ ω ∂sphMeasure, G (ω, y) ≤ Real.sqrt (a y) * Real.sqrt (lam ω) := by
    filter_upwards [hy] with ω hω
    rw [← Real.sqrt_mul (ha0 y)]
    exact Real.le_sqrt_of_sq_le hω
  have hGm : AEStronglyMeasurable (fun ω => G (ω, y)) sphMeasure :=
    (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hInt : Integrable (fun ω => G (ω, y)) sphMeasure := by
    refine (hsI.const_mul (Real.sqrt (a y))).mono' hGm ?_
    filter_upwards [hpt] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]; exact hω
  refine ⟨hInt, ?_⟩
  calc ∫ ω, G (ω, y) ∂sphMeasure ≤ ∫ ω, Real.sqrt (a y) * Real.sqrt (lam ω) ∂sphMeasure :=
        integral_mono_ae hInt (hsI.const_mul _) hpt
    _ = Real.sqrt (a y) * ∫ ω, Real.sqrt (lam ω) ∂sphMeasure := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsle (Real.sqrt_nonneg _)

/-- **Sphere bounds of the angular tail** (from KJL). -/
theorem tail_sphere_bounds (s : ℝ) (hs : 0 < s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (Ft : Phys × Phys → K), StronglyMeasurable Ft →
      ∀ (J : Phys → List (Fin 3) → Phys → K) (ρ : ℝ) (D : ℝ → ℝ),
      (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 ρ),
        (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), J x [] y = Ft (x, y)) ∧
        IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (J x)) →
      (∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 (ρ / 2)),
        Integrable (fun ω : sphere (0 : Phys) 1 =>
          localJetNormSq (ball (0 : Phys) s) (J (r • (ω : Phys))) 2) sphMeasure ∧
        ∫ ω, localJetNormSq (ball (0 : Phys) s) (J (r • (ω : Phys))) 2 ∂sphMeasure ≤ D r) →
      ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 (ρ / 2)),
        (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 (s / 2)),
          Integrable (fun ω : sphere (0 : Phys) 1 => ‖Ft (r • (ω : Phys), y)‖) sphMeasure ∧
          ∫ ω, ‖Ft (r • (ω : Phys), y)‖ ∂sphMeasure ≤ C * Real.sqrt (D r)) ∧
        (∀ᵐ p ∂((volume : Measure Phys).restrict (ball 0 (s / 2))).prod
            ((volume : Measure Phys).restrict (ball 0 (s / 2))),
          Integrable (fun ω : sphere (0 : Phys) 1 =>
            ‖Ft (r • (ω : Phys), p.1) - Ft (r • (ω : Phys), p.2)‖) sphMeasure ∧
          ∫ ω, ‖Ft (r • (ω : Phys), p.1) - Ft (r • (ω : Phys), p.2)‖ ∂sphMeasure ≤
            C * Real.sqrt (D r) * Real.sqrt ‖p.1 - p.2‖) := by
  obtain ⟨Cl, hCl, hKJL⟩ := local_jet_holder s hs
  set c₀ := (1 + sphMeasure.real (univ : Set (sphere (0 : Phys) 1))) / 2 with hc₀
  refine ⟨Real.sqrt Cl * c₀, mul_nonneg (Real.sqrt_nonneg _) (by
    have := (measureReal_nonneg : 0 ≤ sphMeasure.real (univ : Set (sphere (0 : Phys) 1)))
    rw [hc₀]; linarith), ?_⟩
  intro K _ _ _ _ _ Ft hFt J ρ D h1 h2
  have h1' : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball (0 : Phys) ρ →
      ((∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), J x [] y = Ft (x, y)) ∧
        IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (J x)) :=
    (ae_restrict_iff' measurableSet_ball).1 h1
  have h1s := ae_restrict_of_ae_restrict_of_subset (show Ioc (0 : ℝ) (ρ / 2) ⊆ Ioi 0 from fun x hx => hx.1) (ae_sphere_of_ae h1')
  filter_upwards [h1s, h2, ae_restrict_mem measurableSet_Ioc] with r hr1 hr2 hrmem
  obtain ⟨hint, hle⟩ := hr2
  have hrρ : r < ρ := by have := hrmem.1; have := hrmem.2; linarith
  let ν := (volume : Measure Phys).restrict (ball 0 (s / 2))
  have hsub : ball (0 : Phys) (s / 2) ⊆ ball 0 s := ball_subset_ball (by linarith)
  -- a measurable modification of the sphere norms
  let lam0 : sphere (0 : Phys) 1 → ℝ := fun ω =>
    localJetNormSq (ball (0 : Phys) s) (J (r • (ω : Phys))) 2
  have hlm := hint.aestronglyMeasurable
  let lam := hlm.mk lam0
  have hlam : Measurable lam := hlm.stronglyMeasurable_mk.measurable
  have hleq : lam0 =ᵐ[sphMeasure] lam := hlm.ae_eq_mk
  have hlint : Integrable lam sphMeasure := hint.congr hleq
  have hl0 : 0 ≤ᵐ[sphMeasure] lam := by
    filter_upwards [hleq] with ω h
    rw [← h]; exact LocalJetHolder.localJetNormSq_nonneg' _ _ _
  have hlD : ∫ ω, lam ω ∂sphMeasure ≤ D r := by rw [← integral_congr_ae hleq]; exact hle
  -- pointwise bounds on almost every sphere point, from KJL
  have hω : ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
      (∀ᵐ y ∂ν, ‖Ft (r • (ω : Phys), y)‖ ^ 2 ≤ Cl * lam ω) ∧
      (∀ᵐ p ∂ν.prod ν, ‖Ft (r • (ω : Phys), p.1) - Ft (r • (ω : Phys), p.2)‖ ^ 2 ≤
        Cl * ‖p.1 - p.2‖ * lam ω) := by
    filter_upwards [hr1, hleq] with ω hω heq
    have hx : r • (ω : Phys) ∈ ball (0 : Phys) ρ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hrmem.1,
        norm_eq_of_mem_sphere ω, mul_one]
      exact hrρ
    obtain ⟨hae, hJ⟩ := hω hx
    obtain ⟨v, -, hvae, hvb⟩ := hKJL K (J (r • (ω : Phys))) hJ
    have hyy : ∀ᵐ y ∂ν, v y = Ft (r • (ω : Phys), y) ∧ y ∈ ball (0 : Phys) (s / 2) := by
      have hae' := ae_restrict_of_ae_restrict_of_subset hsub hae
      filter_upwards [hvae, hae', ae_restrict_mem measurableSet_ball] with y h1 h2 h3
      exact ⟨h1.trans h2, h3⟩
    constructor
    · filter_upwards [hyy] with y hy
      rw [← hy.1, ← heq]
      exact (hvb y hy.2 y hy.2).1
    · have hp1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hyy
      have hp2 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hyy
      filter_upwards [hp1, hp2] with p hp1 hp2
      rw [← hp1.1, ← hp2.1, ← heq]
      exact (hvb p.1 hp1.2 p.2 hp2.2).2
  have hFm : ∀ {Y : Type} [MeasurableSpace Y] (f : Y → Phys) (hf : Measurable f),
      Measurable fun q : sphere (0 : Phys) 1 × Y => ‖Ft (r • (q.1 : Phys), f q.2)‖ := by
    intro Y _ f hf
    have m : Measurable fun q : sphere (0 : Phys) 1 × Y => ((r • (q.1 : Phys), f q.2) : Phys × Phys) :=
      ((measurable_subtype_coe.comp measurable_fst).const_smul r).prodMk (hf.comp measurable_snd)
    exact (hFt.comp_measurable m).norm.measurable
  constructor
  · have := sphere_slice_bound ν (G := fun q => ‖Ft (r • (q.1 : Phys), q.2)‖)
      (hFm id measurable_id) (fun _ => norm_nonneg _) hlam hlint hl0 hlD
      (a := fun _ => Cl) measurable_const (fun _ => hCl)
      (hω.mono fun ω h => h.1)
    filter_upwards [this] with y hy
    refine ⟨hy.1, hy.2.trans (le_of_eq ?_)⟩
    ring
  · have hGm : Measurable fun q : sphere (0 : Phys) 1 × (Phys × Phys) =>
        ‖Ft (r • (q.1 : Phys), q.2.1) - Ft (r • (q.1 : Phys), q.2.2)‖ := by
      have m1 : Measurable fun q : sphere (0 : Phys) 1 × (Phys × Phys) =>
          ((r • (q.1 : Phys), q.2.1) : Phys × Phys) :=
        ((measurable_subtype_coe.comp measurable_fst).const_smul r).prodMk measurable_snd.fst
      have m2 : Measurable fun q : sphere (0 : Phys) 1 × (Phys × Phys) =>
          ((r • (q.1 : Phys), q.2.2) : Phys × Phys) :=
        ((measurable_subtype_coe.comp measurable_fst).const_smul r).prodMk measurable_snd.snd
      exact ((hFt.comp_measurable m1).sub (hFt.comp_measurable m2)).norm.measurable
    have := sphere_slice_bound (ν.prod ν)
      (G := fun q => ‖Ft (r • (q.1 : Phys), q.2.1) - Ft (r • (q.1 : Phys), q.2.2)‖)
      hGm (fun _ => norm_nonneg _) hlam hlint hl0 hlD
      (a := fun p => Cl * ‖p.1 - p.2‖) (measurable_const.mul (measurable_fst.sub measurable_snd).norm)
      (fun _ => mul_nonneg hCl (norm_nonneg _))
      (hω.mono fun ω h => h.2)
    filter_upwards [this] with p hp
    refine ⟨hp.1, hp.2.trans (le_of_eq ?_)⟩
    rw [Real.sqrt_mul hCl]
    ring

end ThermalCrystals.Ground

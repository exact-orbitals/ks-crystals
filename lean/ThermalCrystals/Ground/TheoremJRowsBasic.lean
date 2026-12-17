import ThermalCrystals.Ground.TheoremJLemmaA
import ThermalCrystals.Ground.AxisBootstrapNeighborhood

/-!
# Theorem J: rows 1, 2, 5, the norming and the scalar assembly

Proofs of `theoremJ_row1_statement`, `theoremJ_row2_statement`, `theoremJ_row5_statement`,
`theoremJ_norming_statement` and `theoremJ_assembly_statement` (TheoremJStatements.lean), with
the chart helpers they share: radius comparisons, the gain `T^p = o(T^q)` for `p > q`, and the
facts that `Π₁` sees a function only on the `y`-sphere through the point (so it is local on
the product chart ball) and is additive on functions whose sphere slices are integrable.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-! ## Radius comparisons and power gains -/

theorem theoremJ_fst_le_radius (z : Chart d) : ‖z.1‖ ≤ radius z := by
  have h := Real.abs_le_sqrt (show ‖z.1‖^2 ≤ ‖z.1‖^2 + ‖z.2‖^2 by nlinarith [sq_nonneg ‖z.2‖])
  rwa [abs_of_nonneg (norm_nonneg _)] at h

theorem theoremJ_snd_le_radius (z : Chart d) : ‖z.2‖ ≤ radius z := by
  have h := Real.abs_le_sqrt (show ‖z.2‖^2 ≤ ‖z.1‖^2 + ‖z.2‖^2 by nlinarith [sq_nonneg ‖z.1‖])
  rwa [abs_of_nonneg (norm_nonneg _)] at h

theorem theoremJ_continuous_radius : Continuous (radius : Chart d → ℝ) := by
  unfold radius; fun_prop

theorem theoremJ_radius_zero : radius (0 : Chart d) = 0 := by
  simp [radius]

/-- `T^p → 0` at the origin for `p > 0`. -/
theorem theoremJ_tendsto_radius_rpow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun z : Chart d => radius z ^ p) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun z : Chart d => radius z ^ p) :=
    theoremJ_continuous_radius.rpow_const fun _ => Or.inr hp.le
  have := h.tendsto 0
  simpa [theoremJ_radius_zero, Real.zero_rpow hp.ne'] using this

/-- **Power gain**: `T^p = o(T^q)` at the origin for `0 ≤ q < p`. -/
theorem theoremJ_radius_rpow_isLittleO {p q : ℝ} (hq : 0 ≤ q) (hpq : q < p) :
    (fun z : Chart d => radius z ^ p) =o[𝓝 0] fun z => radius z ^ q := by
  have h1 : (fun z : Chart d => radius z ^ (p - q)) =o[𝓝 0] (fun _ => (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (theoremJ_tendsto_radius_rpow (by linarith))
  have h2 := h1.mul_isBigO (Asymptotics.isBigO_refl (fun z : Chart d => radius z ^ q) (𝓝 0))
  refine (h2.congr_left fun z => ?_).congr_right fun z => by simp
  rw [← Real.rpow_add' (radius_nonneg z) (by linarith)]
  ring_nf

/-- The mixed weight `r^a s^b` is bounded by `T^{a+b}`. -/
theorem theoremJ_mixed_le_radius (z : Chart d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖z.1‖ ^ a * ‖z.2‖ ^ b ≤ radius z ^ (a + b) := by
  by_cases h0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp
  rw [Real.rpow_add' (radius_nonneg z) h0]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (theoremJ_fst_le_radius z) ha)
    (Real.rpow_le_rpow (norm_nonneg _) (theoremJ_snd_le_radius z) hb)
    (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (radius_nonneg z) _)

/-- A mixed weight `r^a s^b` with `a + b > 4` is `o(T⁴)`. -/
theorem theoremJ_mixed_isLittleO {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 4 < a + b) :
    (fun z : Chart d => ‖z.1‖ ^ a * ‖z.2‖ ^ b) =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (theoremJ_radius_rpow_isLittleO (by norm_num) hab)
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
  rw [one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
  exact theoremJ_mixed_le_radius z ha hb

/-! ## Π₁ is local on the chart ball and additive on integrable slices -/

theorem theoremJ_sphere_point_mem_ball {L : ℝ} {z : Chart d} (hz : z ∈ ball (0 : Chart d) L)
    (ω : sphere (0 : Phys) 1) : ((z.1, ‖z.2‖ • (ω : Phys)) : Chart d) ∈ ball (0 : Chart d) L := by
  rw [mem_ball_zero_iff, chart_norm_sphere_point]
  exact mem_ball_zero_iff.mp hz

/-- `Π₁` only reads the `y`-sphere through the point, which stays in the product ball. -/
theorem chartPi1_congr_ball {L : ℝ} {f g : Chart d → ℂ}
    (h : ∀ z ∈ ball (0 : Chart d) L, f z = g z) {z : Chart d} (hz : z ∈ ball (0 : Chart d) L) :
    chartPi1 f z = chartPi1 g z := by
  unfold chartPi1
  exact partialWave_congr_sphere 1 fun ω => h _ (theoremJ_sphere_point_mem_ball hz ω)

/-- Continuous functions on the chart ball have integrable sphere slices there. -/
theorem theoremJ_slice_integrable_of_continuousOn {L : ℝ} {f : Chart d → ℂ}
    (hf : ContinuousOn f (ball 0 L)) {z : Chart d} (hz : z ∈ ball (0 : Chart d) L) :
    Integrable (fun ω : sphere (0 : Phys) 1 => f (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure := by
  have hc : Continuous (fun ω : sphere (0 : Phys) 1 => f (z.1, ‖z.2‖ • (ω : Phys))) := by
    refine hf.comp_continuous (by fun_prop) fun ω => theoremJ_sphere_point_mem_ball hz ω
  have : CompactSpace (sphere (0 : Phys) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

theorem theoremJ_slice_integrable_of_sphereSlice {L : ℝ} {f : Chart d → ℂ}
    (hf : SphereSliceIntegrable f L) {z : Chart d} (hz : z ∈ ball (0 : Chart d) L) :
    Integrable (fun ω : sphere (0 : Phys) 1 => f (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure := by
  have hz' := mem_ball_zero_iff.mp hz
  rw [Prod.norm_def] at hz'
  exact hf z.1 (lt_of_le_of_lt (le_max_left _ _) hz') ‖z.2‖ (norm_nonneg _)
    (lt_of_le_of_lt (le_max_right _ _) hz')

/-- Additivity of `Π₁` at a point whose sphere slices are integrable. -/
theorem chartPi1_add_at {f g : Chart d → ℂ} {z : Chart d}
    (hf : Integrable (fun ω : sphere (0 : Phys) 1 => f (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure)
    (hg : Integrable (fun ω : sphere (0 : Phys) 1 => g (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure) :
    chartPi1 (fun z' => f z' + g z') z = chartPi1 f z + chartPi1 g z := by
  unfold chartPi1
  exact partialWave_add_of_integrable 1 (u := fun y => f (z.1, y)) (v := fun y => g (z.1, y)) hf hg

/-- A little-o statement near the origin only depends on values in a ball around it. -/
theorem theoremJ_isLittleO_congr_ball {E : Type*} [NormedAddCommGroup E] {L : ℝ} (hL : 0 < L)
    {f g : Chart d → E} {G : Chart d → ℝ} (h : ∀ z ∈ ball (0 : Chart d) L, f z = g z)
    (hg : g =o[𝓝 0] G) : f =o[𝓝 0] G :=
  hg.congr' (Filter.eventuallyEq_of_mem (ball_mem_nhds 0 hL) fun z hz => (h z hz).symm)
    EventuallyEq.rfl

theorem theoremJ_isBigO_congr_ball {E : Type*} [NormedAddCommGroup E] {L : ℝ} (hL : 0 < L)
    {f g : Chart d → E} {G : Chart d → ℝ} (h : ∀ z ∈ ball (0 : Chart d) L, f z = g z)
    (hg : g =O[𝓝 0] G) : f =O[𝓝 0] G :=
  hg.congr' (Filter.eventuallyEq_of_mem (ball_mem_nhds 0 hL) fun z hz => (h z hz).symm)
    EventuallyEq.rfl

/-! ## Rows 1, 2, 5 -/

theorem theoremJ_row1 : theoremJ_row1_statement := by
  intro k Z ζ L C aΞ gΞ hA
  have h : chartPi1 (fun z : Chart k => C * aΞ z) = fun z => C * chartPi1 aΞ z :=
    chartPi1_mul_left (fun _ => C) aΞ
  rw [h]
  exact hA.projected.const_mul_left C

theorem theoremJ_row2 : theoremJ_row2_statement := by
  intro k Z ζ L aA gA hA
  rw [chartPi1_neg]
  exact hA.projected.neg_left

theorem theoremJ_row5 : theoremJ_row5_statement := by
  intro k f ε hε0 hε hO
  refine hO.trans_isLittleO (theoremJ_mixed_isLittleO (by linarith) (by norm_num) (by linarith))

/-! ## Norming -/

theorem theoremJ_norming : theoremJ_norming_statement := by
  intro Hn xn H x i δ₀ hH hx hev
  have ht : Tendsto (fun n => (∑ j : Fin 3, (Hn n i j : ℂ) * xn n j).re) atTop
      (𝓝 ((∑ j : Fin 3, (H i j : ℂ) * x j).re)) := by
    refine (Complex.continuous_re.tendsto _).comp ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp (hH i j)).mul (hx j)
  exact ge_of_tendsto ht hev

/-! ## Assembly -/

theorem theoremJ_forcing_continuous (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) :
    Continuous (cornerParent_forcing k Z ζ α u) := by
  unfold cornerParent_forcing; fun_prop

theorem theoremJ_assembly : theoremJ_assembly_statement := by
  intro hW hC hI k Z ζ L aΞ gΞ α u i δ₀ hZ hζ hA hR hu
  have hO := theoremJ_lemmaA hW hC hI k Z ζ L aΞ gΞ hA
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, hsplit, hcont, h5, h1, h2, h3, h4, h5o, h6⟩ := hR.split
  have hc : ∀ f ∈ ({f₁, f₂, f₃, f₄, f₆} : Set (Chart k → ℂ)), ∀ z ∈ ball (0 : Chart k) L,
      Integrable (fun ω : sphere (0 : Phys) 1 => f (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure :=
    fun f hf z hz => theoremJ_slice_integrable_of_continuousOn (hcont f hf) hz
  have mem : ∀ {f}, f ∈ ({f₁, f₂, f₃, f₄, f₆} : Set (Chart k → ℂ)) → _ := fun hf => hc _ hf
  -- Π₁ of the split source, on the ball
  have hsum : ∀ z ∈ ball (0 : Chart k) L, chartPi1 gΞ z - cornerParent_forcing k Z ζ α u z =
      chartPi1 f₁ z + chartPi1 f₂ z + chartPi1 f₃ z + chartPi1 f₄ z + chartPi1 f₅ z +
        (chartPi1 f₆ z - cornerParent_forcing k Z ζ α u z) := by
    intro z hz
    have i1 := mem (f := f₁) (by simp) z hz
    have i2 := mem (f := f₂) (by simp) z hz
    have i3 := mem (f := f₃) (by simp) z hz
    have i4 := mem (f := f₄) (by simp) z hz
    have i6 := mem (f := f₆) (by simp) z hz
    have i5 := theoremJ_slice_integrable_of_sphereSlice h5 hz
    rw [chartPi1_congr_ball (g := fun z => f₁ z + f₂ z + f₃ z + f₄ z + f₅ z + f₆ z) hsplit hz]
    rw [chartPi1_add_at (((((i1.add i2).add i3).add i4).add i5)) i6,
      chartPi1_add_at ((((i1.add i2).add i3).add i4)) i5,
      chartPi1_add_at (((i1.add i2).add i3)) i4,
      chartPi1_add_at ((i1.add i2)) i3, chartPi1_add_at i1 i2]
    ring
  have hρ : (fun z => chartPi1 gΞ z - cornerParent_forcing k Z ζ α u z)
      =o[𝓝 0] fun z => radius z ^ (4 : ℝ) :=
    theoremJ_isLittleO_congr_ball hA.pos hsum (((((h1.add h2).add h3).add h4).add h5o).add h6)
  refine ⟨hZ, hζ, hA.pos, hO.cont, hO.radial, hO.odd, hO.axis, hO.projected, ?_, hρ, ?_, hu⟩
  · exact (hI k L gΞ hA.pos hA.srcInt).sub
      ((theoremJ_forcing_continuous k Z ζ α u).continuousOn.locallyIntegrableOn
        measurableSet_ball)
  · have : (fun z => cornerParent_forcing k Z ζ α u z +
        (chartPi1 gΞ z - cornerParent_forcing k Z ζ α u z)) = chartPi1 gΞ := by
      funext z; ring
    rw [this]
    exact hO.eqn

end ThermalCrystals.Ground

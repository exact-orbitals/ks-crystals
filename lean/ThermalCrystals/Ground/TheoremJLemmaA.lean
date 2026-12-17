import ThermalCrystals.Ground.TheoremJPi1Basic
import ThermalCrystals.Ground.AxisBootstrapPhysicalExpansion

/-!
# Theorem J: Lemma A, the axis bootstrap of a tested scalar

`theoremJ_lemmaA : theoremJ_lemmaA_statement`. From `TheoremJLemmaAInput`:
the noncritical axis bootstrap `3/2 → 12/5 → 13/4` with zero axial trace gives
`a = o(T^{13/4})`; then Π₁a is continuous, `X`-radial, odd, zero on the axis, solves the
projected equation, and the critical case `ℓ = 4` gives `Π₁a = o(T⁴)`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

private theorem pole_fst_measurable' :
    Measurable (fun z : Chart d => pole (2*d+1) z.1) := by
  unfold pole; fun_prop

private theorem pole_snd_measurable' :
    Measurable (fun z : Chart d => pole 1 z.2) := by
  unfold pole; fun_prop

/-- The physical source of a continuous scalar with a locally integrable remainder is
a.e.-strongly measurable on the chart ball. -/
theorem physicalSource_aestronglyMeasurable {Z ζ L : ℝ} {u g : Chart d → ℂ}
    (hu : ContinuousOn u (ball 0 L)) (hg : LocallyIntegrableOn g (ball 0 L)) :
    AEStronglyMeasurable (physicalSource Z ζ u g 0) (volume.restrict (ball 0 L)) := by
  unfold physicalSource
  refine ((((pole_fst_measurable'.const_mul Z).add
    (pole_snd_measurable'.const_mul ζ)).aestronglyMeasurable).smul
    (hu.aestronglyMeasurable measurableSet_ball)).add hg.aestronglyMeasurable |>.add ?_
  exact aestronglyMeasurable_const

/-- A scalar vanishing on the axis inside the ball has an axial trace `O(‖y‖^α)` for every `α`. -/
theorem axis_isBigO_of_zero {u : Chart d → ℂ} {L : ℝ} (hL : 0 < L)
    (h : ∀ y : Dim 1, ‖y‖ < L → u (0, y) = 0) (α : ℝ) :
    (fun y : Dim 1 => u (0, y)) =O[𝓝 0] fun y => ‖y‖ ^ α := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [ball_mem_nhds (0 : Dim 1) hL] with y hy
  rw [h y (mem_ball_zero_iff.mp hy)]
  simp

theorem chartPi1_radial {u : Chart d → ℂ} {L : ℝ} (hu : TagRadialOn u (ball 0 L)) :
    TagRadialOn (chartPi1 u) (ball 0 L) := by
  intro x x' y hxy hx
  unfold chartPi1
  refine partialWave_congr_sphere 1 fun ω => ?_
  have hmem : ((x, ‖y‖ • (ω : Phys)) : Chart d) ∈ ball (0 : Chart d) L := by
    rw [mem_ball_zero_iff, chart_norm_sphere_point (x, y) ω]
    exact mem_ball_zero_iff.mp hxy
  exact hu x x' _ hmem hx

theorem chartPi1_odd {u : Chart d → ℂ} {L : ℝ} (hu : TagRadialOn u (ball 0 L)) :
    ∀ z ∈ ball (0 : Chart d) L, chartPi1 u (-z) = -chartPi1 u z := by
  intro z hz
  unfold chartPi1
  rw [Prod.fst_neg, Prod.snd_neg, partialWave_one_neg]
  congr 1
  refine partialWave_congr_sphere 1 fun ω => ?_
  have hmem : ((-z.1, ‖z.2‖ • (ω : Phys)) : Chart d) ∈ ball (0 : Chart d) L := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    have := chart_norm_sphere_point z ω
    rw [Prod.norm_def] at this
    simpa [norm_neg, this] using mem_ball_zero_iff.mp hz
  exact hu (-z.1) z.1 _ hmem (norm_neg _)

theorem chartPi1_axis {u : Chart d → ℂ} {L : ℝ}
    (h : ∀ y : Dim 1, ‖y‖ < L → u (0, y) = 0) :
    ∀ y : Dim 1, ‖y‖ < L → chartPi1 u (0, y) = 0 := by
  intro y hy
  unfold chartPi1
  rw [partialWave_congr_sphere (v := fun _ => (0 : ℂ)) 1 fun ω => ?_]
  · exact partialWave_one_eq_zero_of_even _ (fun _ => rfl) _
  · exact h _ (by simpa [norm_smul, norm_eq_of_mem_sphere ω] using hy)

private theorem rpow_cast_four : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num

/-- **Lemma A.** -/
theorem theoremJ_lemmaA : theoremJ_lemmaA_statement := by
  intro hP hC hI d Z ζ L a g hA
  have hL := hA.pos
  have meas := physicalSource_aestronglyMeasurable (Z := Z) (ζ := ζ) hA.cont hA.srcInt
  have h0 : (0 : Chart d → ℂ) =O[𝓝 0] fun z => radius z ^ (10:ℝ) * poles z :=
    Asymptotics.isBigO_zero _ _
  -- step 1: 3/2 → 12/5
  obtain ⟨P₁, hP₁⟩ := physical_noncritical (u := a) (g := g) (W := 0) (β := 12/5) (q := 3/2)
    (p := 3/2) (h := 10) Z ζ hL 2 (by norm_num) (by norm_num) hA.eqn hA.cont hA.radial meas
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hA.bound hA.srcBound h0
  have a1 : a =o[𝓝 0] fun z => radius z ^ (12/5:ℝ) :=
    (hP₁.axial le_rfl (axis_isBigO_of_zero hL hA.axis _)).2
  -- step 2: 12/5 → 13/4
  obtain ⟨P₂, hP₂⟩ := physical_noncritical (u := a) (g := g) (W := 0) (β := 13/4) (q := 12/5)
    (p := 3/2) (h := 10) Z ζ hL 3 (by norm_num) (by norm_num) hA.eqn hA.cont hA.radial meas
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    a1.isBigO hA.srcBound h0
  have a2 : a =o[𝓝 0] fun z => radius z ^ (13/4:ℝ) :=
    (hP₂.axial le_rfl (axis_isBigO_of_zero hL hA.axis _)).2
  -- the projected scalar
  have pcont := hC d L a hL hA.cont
  have prad := chartPi1_radial hA.radial
  have podd := chartPi1_odd (L := L) hA.radial
  have paxis := chartPi1_axis hA.axis
  have peqn := hP d Z ζ L a g hL hA.cont hA.srcInt hA.eqn
  have pint := hI d L g hL hA.srcInt
  have pmeas := physicalSource_aestronglyMeasurable (Z := Z) (ζ := ζ) pcont pint
  have pbound : chartPi1 a =O[𝓝 0] fun z => radius z ^ (13/4:ℝ) :=
    chartPi1_isBigO (ySpherical_radius_rpow _) a2.isBigO
  have pgain : chartPi1 g =o[𝓝 0] fun z => radius z ^ (((4:ℕ):ℝ) - 2) := by
    have : ((4:ℕ):ℝ) - 2 = 2 := by norm_num
    rw [this]; exact hA.srcGain
  -- step 3: critical ℓ = 4
  obtain ⟨P₃, hP₃, -⟩ := physical_critical (u := chartPi1 a) (g := chartPi1 g) (W := 0)
    (q := 13/4) (h := 10) Z ζ hL 4 (by norm_num) (by decide) peqn pcont prad podd pmeas
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) pbound pgain h0
  have p4 := (hP₃.axial le_rfl (axis_isBigO_of_zero hL paxis _)).2
  rw [rpow_cast_four] at p4
  exact ⟨a2.isBigO, p4, pcont, prad, podd, paxis, peqn⟩

end ThermalCrystals.Ground

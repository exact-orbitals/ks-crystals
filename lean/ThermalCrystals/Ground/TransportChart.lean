import ThermalCrystals.Ground.TransportObjects

/-!
# Signed transport: the torus map induced by a Euclidean map supported in one chart ball

A map `f : Phys → Phys` that is the identity outside a ball about `c` induces a map of the
supercell torus through the fundamental chart region centred at `c`.

* `cellPoint S x`: the projection of physical space onto the torus.
* `ChartFits S ρ`: the closed ball of radius `ρ` has reduced coordinates below `1/4`.
* `chartPoint S c θ`: the representative of `θ` in the fundamental region centred at `c`.
* `cellPush S c f = cellPoint S ∘ f ∘ chartPoint S c`, `configPush` its action on configurations
  and `configPull` the induced isometry of sector vectors.

Results:

* `chartFits_supercell` (C0), `chartFits_mono`, `chartFits_gap` (C2): every radius fits all large
  supercells; fitting is monotone; nonzero lattice vectors are longer than `4ρ`.
* `mem_chartRegion_iff`, `closedBall_subset_chartRegion`, `chartPoint_cellPoint_of_mem`,
  `chartPoint_cellPoint_of_le_two_mul`, `chartPoint_cellPoint` (C1): the chart inverts the
  projection on the region, which contains the closed ball of radius `2ρ` about `c`.
* `mem_radialCoreBall_iff_chartPoint`: the projected ball in chart terms.
* `cellPush_contDiff` (C7): the displacement read in reduced coordinates is `C¹`, and the induced
  map is the torus translation by it.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

section Push

variable {n : ℕ}

/-! ## Definitions -/

/-- The projection of physical space onto the supercell torus. -/
def cellPoint (S : Lattice) (x : Phys) : Cell := toCell (toCoord S x)

/-- The closed physical ball of radius `ρ` has reduced coordinates below `1/4`. Then every ball
of radius `ρ` lies inside the fundamental chart region centred at its centre, the projection is
injective on it, and every nonzero lattice vector is longer than `2ρ`. -/
def ChartFits (S : Lattice) (ρ : ℝ) : Prop :=
  ∀ v : Phys, ‖v‖ ≤ ρ → ∀ d, |toCoord S v d| < 1 / 4

/-- Lower corner of the unit cube of reduced coordinates centred at `c`. -/
def centredChart (S : Lattice) (c : Phys) : Fin 3 → ℝ := fun d => toCoord S c d - 1 / 2

/-- The representative of a torus point in the fundamental chart region centred at `c`. -/
def chartPoint (S : Lattice) (c : Phys) (θ : Cell) : Phys :=
  hardyChartPosition S (centredChart S c) θ

/-- The torus map induced by `f : Phys → Phys` through the chart centred at `c`. It is meant for
`f` equal to the identity outside a ball about `c` that fits in the chart. -/
def cellPush (S : Lattice) (c : Phys) (f : Phys → Phys) (θ : Cell) : Cell :=
  cellPoint S (f (chartPoint S c θ))

/-- Simultaneous transport of all positions, spins kept. -/
def configPush (S : Lattice) (c : Phys) (f : Phys → Phys) (q : Fin n → Cell × Fin 2) :
    Fin n → Cell × Fin 2 :=
  fun i => (cellPush S c f (q i).1, (q i).2)

/-- Pullback of sector vectors along a measure-preserving configuration transport. The unitary
`U_φ` of (P11) is `configPull S c (φ (-t))`: its density is the push-forward by `φ t`. -/
def configPull (S : Lattice) (c : Phys) (f : Phys → Phys)
    (h : MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n)) : SpaceSpinL2 S n →ₗᵢ[ℂ] SpaceSpinL2 S n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ h

/-! ## The projection and the chart -/

theorem cellPoint_chartPoint (S : Lattice) (c : Phys) (θ : Cell) :
    cellPoint S (chartPoint S c θ) = θ :=
  hardyChartPosition_project S (centredChart S c) θ

/-- Outside the projected ball the induced map is the identity. No size condition is needed. -/
theorem cellPush_eq_self (S : Lattice) (c : Phys) {R : ℝ} {f : Phys → Phys}
    (hf : ∀ x, R < ‖x - c‖ → f x = x) {θ : Cell} (hθ : θ ∉ radialCoreBall S c R) :
    cellPush S c f θ = θ := by
  have hx : R < ‖chartPoint S c θ - c‖ := by
    by_contra h
    exact hθ ⟨chartPoint S c θ, mem_closedBall_iff_norm.mpr (not_lt.mp h),
      cellPoint_chartPoint S c θ⟩
  rw [cellPush, hf _ hx, cellPoint_chartPoint]

/-- The configuration transport preserves the configuration measure when the one-body map
preserves the cell measure. -/
theorem configPush_measurePreserving (S : Lattice) (c : Phys) (f : Phys → Phys)
    (h : MeasurePreserving (cellPush S c f) (cellMeasure S) (cellMeasure S)) :
    MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n) := by
  apply measurePreserving_pi (f := fun _ (p : Cell × Fin 2) => (cellPush S c f p.1, p.2))
    (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
  intro _
  exact h.prod (MeasurePreserving.id (Measure.count : Measure (Fin 2)))

/-! ### Reduced coordinates are linear -/

private theorem toCoord_add' (S : Lattice) (x y : Phys) :
    toCoord S (x + y) = toCoord S x + toCoord S y := by
  unfold toCoord
  exact Matrix.mulVec_add _ _ _

private theorem toCoord_sub' (S : Lattice) (x y : Phys) :
    toCoord S (x - y) = toCoord S x - toCoord S y := by
  unfold toCoord
  exact Matrix.mulVec_sub _ _ _

private theorem toCoord_smul' (S : Lattice) (a : ℝ) (x : Phys) :
    toCoord S (a • x) = a • toCoord S x := by
  unfold toCoord
  exact Matrix.mulVec_smul _ _ _

/-- The projection is additive. -/
theorem cellPoint_add (S : Lattice) (x y : Phys) :
    cellPoint S (x + y) = cellPoint S x + cellPoint S y := by
  unfold cellPoint
  rw [toCoord_add']
  funext k
  exact AddCircle.coe_add _ _ _

/-- The projection is measurable. -/
theorem measurable_cellPoint (S : Lattice) : Measurable (cellPoint S) :=
  measurable_liftId S

/-- The chart section is measurable. -/
theorem measurable_chartPoint (S : Lattice) (c : Phys) : Measurable (chartPoint S c) :=
  (measurePreserving_hardyChartPosition S (centredChart S c)).measurable

/-! ## Fitting radii -/

/-- **(a)** A smaller radius fits when a larger one does. -/
theorem chartFits_mono {S : Lattice} {ρ ρ' : ℝ} (h : ChartFits S ρ) (hρ : ρ' ≤ ρ) :
    ChartFits S ρ' :=
  fun v hv => h v (hv.trans hρ)

/-- Under `ChartFits S ρ` the reduced coordinates of a vector of length at most `2ρ` are below
`1/2` in absolute value, with strict inequality. -/
theorem chartFits_abs_lt_half {S : Lattice} {ρ : ℝ} (h : ChartFits S ρ) {v : Phys}
    (hv : ‖v‖ ≤ 2 * ρ) (d : Fin 3) : |toCoord S v d| < 1 / 2 := by
  have h1 : ‖(1 / 2 : ℝ) • v‖ ≤ ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h2 := h _ h1 d
  rw [toCoord_smul', Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  linarith

/-- **(C0)** Every fixed radius fits all large supercells. -/
theorem chartFits_supercell (Λ : Lattice) (ρ : ℝ) :
    ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ChartFits (Λ.supercell l hl) ρ := by
  obtain ⟨D, -, bd⟩ := WardShell.primitive_chart_radius Λ (le_max_right ρ 0)
  refine ⟨⌊16 * D⌋₊ + 1, fun l hl hL v hv d => ?_⟩
  have hvj : ∀ j, |v j| ≤ max ρ 0 := fun j =>
    ((show |v j| ≤ ‖v‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j).trans hv).trans
      (le_max_left _ _)
  have hsize : 16 * D < (l : ℝ) := by
    have h1 := Nat.lt_floor_add_one (16 * D)
    have h2 : ((⌊16 * D⌋₊ + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast hL
    push_cast at h2
    linarith
  have h3 := WardShell.fits_supercell Λ hl v D (bd v hvj) hsize d
  linarith

/-- **(C2)** Nonzero lattice vectors are longer than four times a fitting radius. -/
theorem chartFits_gap (S : Lattice) (ρ : ℝ) (h : ChartFits S ρ) (m : Fin 3 → ℤ) (hm : m ≠ 0) :
    4 * ρ < ‖fromCoord S fun i => (m i : ℝ)‖ := by
  by_contra hcon
  rw [not_lt] at hcon
  apply hm
  funext d
  have h1 : ‖(1 / 4 : ℝ) • fromCoord S (fun i => (m i : ℝ))‖ ≤ ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h2 := h _ h1 d
  rw [toCoord_smul', toCoord_fromCoord, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h2
  have h3 : |(m d : ℝ)| < 1 := by linarith
  have h4 : |m d| < 1 := by exact_mod_cast h3
  exact Int.abs_lt_one_iff.mp h4

/-! ## The chart region -/

private theorem mem_region_iff (S : Lattice) (b : Fin 3 → ℝ) (x : Phys) :
    x ∈ hardyChartRegion S b ↔ ∀ k, toCoord S x k ∈ Ioc (b k) (b k + 1) := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [toCoord_fromCoord]
    exact hθ
  · exact fun h => ⟨toCoord S x, h, fromCoord_toCoord S x⟩

/-- The fundamental chart region centred at `c` in reduced coordinates of the displacement. -/
theorem mem_chartRegion_iff (S : Lattice) (c x : Phys) :
    x ∈ hardyChartRegion S (centredChart S c) ↔
      ∀ d, toCoord S (x - c) d ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) := by
  rw [mem_region_iff]
  refine forall_congr' fun d => ?_
  rw [toCoord_sub', Pi.sub_apply]
  simp only [centredChart, mem_Ioc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The chart section takes values in the fundamental chart region. -/
theorem chartPoint_mem_chartRegion (S : Lattice) (c : Phys) (θ : Cell) :
    chartPoint S c θ ∈ hardyChartRegion S (centredChart S c) :=
  hardyChartPosition_mem S (centredChart S c) θ

/-- The fundamental chart region is measurable. -/
theorem measurableSet_chartRegion (S : Lattice) (c : Phys) :
    MeasurableSet (hardyChartRegion S (centredChart S c)) := by
  have h : hardyChartRegion S (centredChart S c) =
      toCoord S ⁻¹' {θ | ∀ k, θ k ∈ Ioc (centredChart S c k) (centredChart S c k + 1)} :=
    Set.ext fun x => mem_region_iff S _ x
  rw [h]
  exact (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc).preimage (measurable_toCoord S)

/-- **(b), region form.** Under `ChartFits S ρ` the closed ball of radius `2ρ` about `c` lies in
the fundamental chart region centred at `c`. -/
theorem closedBall_subset_chartRegion {S : Lattice} {ρ : ℝ} (h : ChartFits S ρ) (c : Phys) :
    closedBall c (2 * ρ) ⊆ hardyChartRegion S (centredChart S c) := by
  intro x hx
  rw [mem_chartRegion_iff]
  intro d
  have h1 := chartFits_abs_lt_half h (mem_closedBall_iff_norm.mp hx) d
  rw [abs_lt] at h1
  exact ⟨h1.1, h1.2.le⟩

/-- On the fundamental chart region the chart inverts the projection. -/
theorem chartPoint_cellPoint_of_mem (S : Lattice) (c : Phys) {x : Phys}
    (hx : x ∈ hardyChartRegion S (centredChart S c)) : chartPoint S c (cellPoint S x) = x := by
  have hx' := (mem_region_iff S _ x).mp hx
  unfold chartPoint hardyChartPosition
  convert fromCoord_toCoord S x using 2
  funext i
  exact AddCircle.equivIoc_coe_of_mem (hx' i)

/-- **(b), inverse form.** Under `ChartFits S ρ` the chart inverts the projection on the closed
ball of radius `2ρ` about `c`, boundary included. -/
theorem chartPoint_cellPoint_of_le_two_mul {S : Lattice} {ρ : ℝ} (h : ChartFits S ρ) {c x : Phys}
    (hx : ‖x - c‖ ≤ 2 * ρ) : chartPoint S c (cellPoint S x) = x :=
  chartPoint_cellPoint_of_mem S c
    (closedBall_subset_chartRegion h c (mem_closedBall_iff_norm.mpr hx))

/-- **(C1)** In a fitting ball the chart inverts the projection. -/
theorem chartPoint_cellPoint (S : Lattice) (c : Phys) (ρ : ℝ) (h : ChartFits S ρ) (x : Phys)
    (hx : ‖x - c‖ ≤ ρ) : chartPoint S c (cellPoint S x) = x :=
  chartPoint_cellPoint_of_le_two_mul h (by linarith [norm_nonneg (x - c)])

/-- **(c)** The projected closed ball in chart terms: for a radius that fits, a torus point lies
in `radialCoreBall S c R` exactly when its chart representative is within `R` of `c`. -/
theorem mem_radialCoreBall_iff_chartPoint {S : Lattice} {ρ R : ℝ} (h : ChartFits S ρ)
    (hR : R ≤ ρ) (c : Phys) (θ : Cell) :
    θ ∈ radialCoreBall S c R ↔ ‖chartPoint S c θ - c‖ ≤ R := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x - c‖ ≤ R := mem_closedBall_iff_norm.mp hx
    have h1 : chartPoint S c (toCell (toCoord S x)) = x :=
      chartPoint_cellPoint S c ρ h x (hx'.trans hR)
    rw [h1]
    exact hx'
  · intro hθ
    exact ⟨chartPoint S c θ, mem_closedBall_iff_norm.mpr hθ, cellPoint_chartPoint S c θ⟩

/-! ## The induced torus map -/

/-- An injective map that is the identity outside the open ball of radius `R` about `c` maps
that open ball into itself. -/
private theorem norm_apply_sub_lt {c : Phys} {R : ℝ} {f : Phys → Phys}
    (hinj : Function.Injective f) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) {x : Phys}
    (hx : ‖x - c‖ < R) : ‖f x - c‖ < R := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : f x = x := hinj (hid _ hcon)
  rw [h1] at hcon
  exact absurd hx (not_lt.mpr hcon)

/-- An injective map that is the identity outside a fitting ball about `c` maps the fundamental
chart region centred at `c` into itself, and the complement of the region into itself. -/
theorem apply_mem_chartRegion_iff (S : Lattice) (c : Phys) (R : ℝ) (f : Phys → Phys)
    (h : ChartFits S R) (hinj : Function.Injective f) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x)
    (x : Phys) :
    f x ∈ hardyChartRegion S (centredChart S c) ↔ x ∈ hardyChartRegion S (centredChart S c) := by
  rcases le_or_gt R ‖x - c‖ with hx | hx
  · rw [hid x hx]
  · have hfx := norm_apply_sub_lt hinj hid hx
    have hR : 0 ≤ R := (norm_nonneg _).trans hx.le
    have in1 : x ∈ hardyChartRegion S (centredChart S c) :=
      closedBall_subset_chartRegion h c (mem_closedBall_iff_norm.mpr (by linarith))
    have in2 : f x ∈ hardyChartRegion S (centredChart S c) :=
      closedBall_subset_chartRegion h c (mem_closedBall_iff_norm.mpr (by linarith))
    exact ⟨fun _ => in1, fun _ => in2⟩

/-- **(C4) Measure preservation on the torus.** A volume-preserving injective map of physical
space that is the identity outside a fitting ball induces a measure-preserving torus map. The
proof composes the chart section, the restriction of `f` to the invariant chart region and the
projection. No periodization is used. -/
theorem cellPush_measurePreserving (S : Lattice) (c : Phys) (R : ℝ) (f : Phys → Phys)
    (h : ChartFits S R) (hf : MeasurePreserving f volume volume) (hinj : Function.Injective f)
    (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) :
    MeasurePreserving (cellPush S c f) (cellMeasure S) (cellMeasure S) := by
  have hchart : MeasurePreserving (chartPoint S c) (cellMeasure S)
      ((volume : Measure Phys).restrict (hardyChartRegion S (centredChart S c))) :=
    measurePreserving_hardyChartPosition S (centredChart S c)
  have hpre : f ⁻¹' hardyChartRegion S (centredChart S c) =
      hardyChartRegion S (centredChart S c) :=
    Set.ext fun x => apply_mem_chartRegion_iff S c R f h hinj hid x
  have hres : MeasurePreserving f
      ((volume : Measure Phys).restrict (hardyChartRegion S (centredChart S c)))
      ((volume : Measure Phys).restrict (hardyChartRegion S (centredChart S c))) := by
    have h1 := hf.restrict_preimage (measurableSet_chartRegion S c)
    rwa [hpre] at h1
  have hproj : MeasurePreserving (cellPoint S)
      ((volume : Measure Phys).restrict (hardyChartRegion S (centredChart S c)))
      (cellMeasure S) := by
    refine ⟨measurable_cellPoint S, ?_⟩
    have hid' : cellPoint S ∘ chartPoint S c = id := funext (cellPoint_chartPoint S c)
    rw [← hchart.map_eq, Measure.map_map (measurable_cellPoint S) hchart.measurable, hid',
      Measure.map_id]
  exact hproj.comp (hres.comp hchart)

/-- **(C5)** Composition: the torus maps induced by two such maps compose. With the group law
of the flow this gives `cellPush (φ (t+s)) = cellPush (φ t) ∘ cellPush (φ s)` and the inverse
`cellPush (φ (-t))`. -/
theorem cellPush_comp (S : Lattice) (c : Phys) (R : ℝ) (f g : Phys → Phys) (h : ChartFits S R)
    (hinj : Function.Injective g) (hid : ∀ x, R ≤ ‖x - c‖ → g x = x) (θ : Cell) :
    cellPush S c f (cellPush S c g θ) = cellPush S c (fun x => f (g x)) θ := by
  have hmem : g (chartPoint S c θ) ∈ hardyChartRegion S (centredChart S c) :=
    (apply_mem_chartRegion_iff S c R g h hinj hid _).mpr (chartPoint_mem_chartRegion S c θ)
  simp only [cellPush]
  rw [chartPoint_cellPoint_of_mem S c hmem]

/-- **(C6) The flow instance.** For the flow of a `LocalFlow` whose support ball fits the chart,
every time-`t` map induces a measure-preserving torus map, with inverse the time-`(-t)` map; it
is the identity outside the projected support ball, and the induced maps obey the group law. -/
theorem cellPush_flow (S : Lattice) (c : Phys) (R V K K₂ : ℝ) (v : Phys → Phys)
    (φ : ℝ → Phys → Phys) (hL : LocalFlow c R V K K₂ v φ) (h : ChartFits S R) (t : ℝ) :
    MeasurePreserving (cellPush S c (φ t)) (cellMeasure S) (cellMeasure S) ∧
    (∀ θ, cellPush S c (φ (-t)) (cellPush S c (φ t) θ) = θ) ∧
    (∀ θ, θ ∉ radialCoreBall S c R → cellPush S c (φ t) θ = θ) ∧
    ∀ s θ, cellPush S c (φ (t + s)) θ = cellPush S c (φ t) (cellPush S c (φ s) θ) := by
  have hfix : ∀ (τ : ℝ) (x : Phys), R ≤ ‖x - c‖ → φ τ x = x := fun τ x hx =>
    hL.isFlow.apply_of_eq_zero hL.isField (hL.support x hx) τ
  have hinj : ∀ τ, Function.Injective (φ τ) := fun τ =>
    (hL.isFlow.bijective hL.isField τ).injective
  refine ⟨?_, fun θ => ?_, fun θ hθ => ?_, fun s θ => ?_⟩
  · exact cellPush_measurePreserving S c R (φ t) h
      (hL.isFlow.measurePreserving hL.isField hL.traceFree t) (hinj t) (hfix t)
  · rw [cellPush_comp S c R (φ (-t)) (φ t) h (hinj t) (hfix t) θ]
    simp only [cellPush, hL.isFlow.neg_apply hL.isField]
    exact cellPoint_chartPoint S c θ
  · exact cellPush_eq_self S c (fun x hx => hfix t x hx.le) hθ
  · rw [cellPush_comp S c R (φ t) (φ s) h (hinj s) (hfix s) θ]
    simp only [cellPush, hL.isFlow.add_apply hL.isField]

/-- The configuration map induced by the time-`t` map of a fitting `LocalFlow` preserves the
configuration measure. -/
theorem configPush_flow_measurePreserving (S : Lattice) (c : Phys) (R V K K₂ : ℝ)
    (v : Phys → Phys) (φ : ℝ → Phys → Phys) (hL : LocalFlow c R V K K₂ v φ)
    (h : ChartFits S R) (t : ℝ) :
    MeasurePreserving (configPush S c (φ t) (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n) :=
  configPush_measurePreserving S c (φ t) (cellPush_flow S c R V K K₂ v φ hL h t).1

/-! ## Regularity of the induced map -/

/-- An integer shift of reduced coordinates does not change the torus point. -/
private theorem toCell_add_intCast (y : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    toCell (fun d => y d + (m d : ℝ)) = toCell y := by
  funext d
  have h0 : (((m d : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m d, by simp⟩
  change (((y d + (m d : ℝ)) : ℝ) : UnitAddCircle) = (y d : UnitAddCircle)
  rw [AddCircle.coe_add, h0, add_zero]

/-- Every point of reduced space has an integer translate in a given half-open unit cube. -/
private theorem exists_int_shift (b y : Fin 3 → ℝ) :
    ∃ m : Fin 3 → ℤ, ∀ d, y d + (m d : ℝ) ∈ Ioc (b d) (b d + 1) := by
  refine ⟨fun d => -toIocDiv (zero_lt_one' ℝ) (b d) (y d), fun d => ?_⟩
  have h := toIocMod_mem_Ioc (zero_lt_one' ℝ) (b d) (y d)
  rw [← self_sub_toIocDiv_zsmul] at h
  have e : y d + ((-toIocDiv (zero_lt_one' ℝ) (b d) (y d) : ℤ) : ℝ) =
      y d - toIocDiv (zero_lt_one' ℝ) (b d) (y d) • (1 : ℝ) := by
    rw [zsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [e]
  exact h

/-- The chart representative of the class of `y` is the image of the integer translate of `y`
that lies in the cube of the chart. -/
private theorem chartPoint_toCell (S : Lattice) (c : Phys) (y : Fin 3 → ℝ) (m : Fin 3 → ℤ)
    (hm : ∀ d, y d + (m d : ℝ) ∈ Ioc (centredChart S c d) (centredChart S c d + 1)) :
    chartPoint S c (toCell y) = fromCoord S fun d => y d + (m d : ℝ) := by
  have hmem : fromCoord S (fun d => y d + (m d : ℝ)) ∈ hardyChartRegion S (centredChart S c) :=
    (mem_region_iff S _ _).mpr (by rw [toCoord_fromCoord]; exact hm)
  have h1 := chartPoint_cellPoint_of_mem S c hmem
  rwa [cellPoint, toCoord_fromCoord, toCell_add_intCast] at h1

private theorem contDiff_fromCoord_shift (S : Lattice) (m : Fin 3 → ℤ) :
    ContDiff ℝ 1 (fun y : Fin 3 → ℝ => fromCoord S fun d => y d + (m d : ℝ)) := by
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin S.A).toContinuousLinearMap
  let toL : (Fin 3 → ℝ) ≃L[ℝ] Phys :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have H : ContDiff ℝ 1 (fromCoord S) := toL.contDiff.comp A.contDiff
  exact H.comp (contDiff_id.add (contDiff_const (c := fun d => (m d : ℝ))))

/-- For a map that is the identity outside a fitting ball, the displacement at the chart
representative of the class of `y` can be computed at any integer translate of `y` whose reduced
coordinates are within `3/4` of those of the centre. If the translate is not the representative,
both displacements vanish. -/
private theorem displacement_chart_eq (S : Lattice) (c : Phys) (R : ℝ) (f : Phys → Phys)
    (h : ChartFits S R) (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) (y : Fin 3 → ℝ) (m : Fin 3 → ℤ)
    (hm : ∀ d, |y d + (m d : ℝ) - toCoord S c d| < 3 / 4) :
    f (chartPoint S c (toCell y)) - chartPoint S c (toCell y) =
      f (fromCoord S fun d => y d + (m d : ℝ)) - fromCoord S fun d => y d + (m d : ℝ) := by
  obtain ⟨m', hm'⟩ := exists_int_shift (centredChart S c) y
  rw [chartPoint_toCell S c y m' hm']
  by_cases hmm : m = m'
  · rw [hmm]
  · have key : ∀ k : Fin 3 → ℤ, (∃ d, 1 / 4 ≤ |y d + (k d : ℝ) - toCoord S c d|) →
        f (fromCoord S fun d => y d + (k d : ℝ)) = fromCoord S fun d => y d + (k d : ℝ) := by
      rintro k ⟨d, hd⟩
      apply hid
      by_contra hcon
      rw [not_le] at hcon
      have h1 := h (fromCoord S (fun d => y d + (k d : ℝ)) - c) hcon.le d
      rw [toCoord_sub', toCoord_fromCoord, Pi.sub_apply] at h1
      linarith
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hmm
    have h1 : (1 : ℝ) ≤ |(m d : ℝ) - (m' d : ℝ)| := by
      have h2 : (1 : ℤ) ≤ |m d - m' d| := Int.one_le_abs (sub_ne_zero.mpr hd)
      exact_mod_cast h2
    have h3 : |(m d : ℝ) - (m' d : ℝ)| ≤
        |y d + (m d : ℝ) - toCoord S c d| + |y d + (m' d : ℝ) - toCoord S c d| := by
      have h4 := abs_sub (y d + (m d : ℝ) - toCoord S c d) (y d + (m' d : ℝ) - toCoord S c d)
      rwa [show y d + (m d : ℝ) - toCoord S c d - (y d + (m' d : ℝ) - toCoord S c d) =
        (m d : ℝ) - (m' d : ℝ) by ring] at h4
    have h5 : |y d + (m' d : ℝ) - toCoord S c d| ≤ 1 / 2 := by
      have h6 := hm' d
      simp only [centredChart, mem_Ioc] at h6
      rw [abs_le]
      constructor <;> linarith [h6.1, h6.2]
    have h7 := hm d
    rw [key m ⟨d, by linarith⟩, key m' ⟨d, by linarith⟩, sub_self, sub_self]

/-- **(C7) The induced map is `C¹` on the torus.** The displacement `θ ↦ f(x_θ) - x_θ` read in
reduced coordinates is `C¹` when `f` is `C¹` and the identity outside a ball strictly inside a
fitting radius, and the induced map is the torus translation by it. -/
theorem cellPush_contDiff (S : Lattice) (c : Phys) (R ρ : ℝ) (f : Phys → Phys)
    (h : ChartFits S ρ) (hR : R < ρ) (hf : ContDiff ℝ 1 f)
    (hid : ∀ x, R ≤ ‖x - c‖ → f x = x) :
    ContDiff ℝ 1 (fun y : Fin 3 → ℝ =>
      f (chartPoint S c (toCell y)) - chartPoint S c (toCell y)) ∧
    ∀ θ, cellPush S c f θ = θ + cellPoint S (f (chartPoint S c θ) - chartPoint S c θ) := by
  have hfit : ChartFits S R := chartFits_mono h hR.le
  refine ⟨?_, fun θ => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y₀
    obtain ⟨m, hm⟩ := exists_int_shift (centredChart S c) y₀
    have hlin := contDiff_fromCoord_shift S m
    have hloc : ContDiff ℝ 1 (fun y : Fin 3 → ℝ =>
        f (fromCoord S fun d => y d + (m d : ℝ)) - fromCoord S fun d => y d + (m d : ℝ)) :=
      (hf.comp hlin).sub hlin
    refine hloc.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {y : Fin 3 → ℝ | ∀ d, |y d - y₀ d| < 1 / 4} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun d =>
        isOpen_lt (((continuous_apply d).sub continuous_const).abs) continuous_const
    filter_upwards [hopen.mem_nhds (by simp)] with y hy
    refine displacement_chart_eq S c R f hfit hid y m fun d => ?_
    have h1 := hm d
    have h2 := hy d
    simp only [centredChart, mem_Ioc] at h1
    rw [abs_lt] at h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := cellPoint_add S (chartPoint S c θ) (f (chartPoint S c θ) - chartPoint S c θ)
    rw [add_sub_cancel, cellPoint_chartPoint] at h1
    exact h1

end Push

end Transport

end ThermalCrystals.Ground

module

public import ThermalCrystals.TaggedHessianShortPole
public import ThermalCrystals.PositiveShortUpper
public import ThermalCrystals.TaggedHessianTagSymmetrize
public import ThermalCrystals.TaggedHessianFibreHardy
public import ThermalCrystals.SpectatorPairTransfer
public import ThermalCrystals.GibbsFarFieldCollar
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.EuclideanCalculus
public import ThermalCrystals.CountReplacementCoulomb

/-! # The short-range potential at the new position

Let `w = positiveShort S η` and `Φ_x(z) = ∑_{i≠0} w(x_i - z) + ∑_R Z_R w(z - R)`, the potential at
`z` of the other electrons and the nuclei. All estimates are in the chart centred at `y`.

* An electron or nucleus contributes at a new position `z` in `U = countWindow y (a/2)` only if it
  lies in `U' = countWindow y a`, since `w` is supported in a ball of radius at most `a/4`.
* Each contribution is at most `1/|p - z|`.
* By the Cauchy–Schwarz inequality `Φ_x(z)² ≤ 2 (n + K) ∑_p c_p |p - z|⁻²`, where `n` is the
  number of electrons in `U'`, `K` the nuclear charge in `U'`, and `∑_p c_p ≤ n + K`.
* For every `p` in `U'` the integral of `|p - z|⁻²` over `U` is at most `∫_{|v| ≤ 3a} |v|⁻²`.

Hence the integral of `Φ_x²` over `U` is at most `C (1 + n)²`. The weight `θ(x₀)²` of the moved
electron is then averaged over all electrons, which gives a moment of the count. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-! ### The short-range kernel -/

section Kernel

theorem shortKernel_zero_nonpos {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    shortKernel η 0 ≤ 0 := by
  have hρ := greenDoubleSmear_data hη
  unfold shortKernel
  have h0 : greenBareCoulomb 0 = 0 := by simp [greenBareCoulomb]
  rw [h0, zero_sub, neg_nonpos, convolution_def]
  refine integral_nonneg fun t => ?_
  simp only [ContinuousLinearMap.mul_apply']
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hρ.nonneg _)

/-- Nonzero lattice vectors are longer than four times a radius whose double is below the
injectivity radius. -/
theorem sep_of_lt_injectivity (S : Lattice) {ρ : ℝ} (h : 2 * ρ < greenInjectivityRadius S) :
    ∀ n : Fin 3 → ℤ, n ≠ 0 → 4 * ρ < ‖fromCoord S (fun i => (n i : ℝ))‖ := fun n hn => by
  have := (greenInjectivityRadius_spec S).2.2 n hn
  change _ < ‖greenLatticeVector S n‖
  linarith

/-- Two vectors shorter than the injectivity radius with the same projection are equal. -/
theorem lift_eq_of_small (S : Lattice) {R : ℝ} (hR : 0 ≤ R) (h : R < greenInjectivityRadius S)
    {v v' : Phys} (hv : ‖v‖ ≤ R) (hv' : ‖v'‖ ≤ R) (e : greenProjection S v = greenProjection S v') :
    v = v' := by
  obtain ⟨_, L, _, left, _⟩ := Crowding.windowCutoff_lift S 0 hR h
  rw [← left v (mem_closedBall_zero_iff.mpr hv), ← left v' (mem_closedBall_zero_iff.mpr hv'), e]

/-- The short-range kernel is at most `1 / |v|` for vectors shorter than the injectivity radius.
At `v = 0` both sides are zero. -/
theorem positiveShort_le_inv_norm (S : Lattice) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    {R : ℝ} (hρR : 2 * ρ ≤ R) (hR : R < greenInjectivityRadius S)
    (v : Phys) (hv : ‖v‖ ≤ R) :
    positiveShort S η (greenProjection S v) ≤ ‖v‖⁻¹ := by
  have hρ := hη.radius_pos
  have hsep := sep_of_lt_injectivity S (show 2 * ρ < greenInjectivityRadius S by linarith)
  by_cases h : ∃ z', greenProjection S z' = greenProjection S v ∧ ‖z'‖ < 2 * ρ
  · obtain ⟨z', hz', hn⟩ := h
    have e : z' = v := lift_eq_of_small S (by linarith) hR (by linarith) hv hz'
    subst e
    by_cases h0 : z' = 0
    · subst h0
      rw [positiveShort_eq_max_shortKernel_of_near_lift S η hη hsep 0 0 rfl hn,
        max_eq_right (shortKernel_zero_nonpos hη)]
      simp
    · obtain ⟨h1, h2⟩ := positiveShort_le_of_near_lift S η hη hsep z' z' rfl hn h0
      exact h1.trans h2
  · push Not at h
    exact (positiveShort_le_zero_of_no_near_lift S η hη v fun z' hz' => not_lt.mpr (h z' hz')).trans
      (inv_nonneg.mpr (norm_nonneg _))

/-- A point where the short-range kernel does not vanish is the projection of a vector in the ball
that contains the support. -/
theorem positiveShort_ne_zero_lift (S : Lattice) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    {θ : Cell} (h : positiveShort S η θ ≠ 0) :
    ∃ z', greenProjection S z' = θ ∧ ‖z'‖ < 2 * ρ := by
  obtain ⟨z, rfl⟩ := greenProjection_surjective S θ
  by_contra hc
  push Not at hc
  exact h (le_antisymm (positiveShort_le_zero_of_no_near_lift S η hη z
    fun z' hz' => not_lt.mpr (hc z' hz')) (positiveShort_nonneg S η _))

/-- At a new position in the ball of radius `a`, only electrons and nuclei in the ball of radius
`2 a` contribute. -/
theorem positiveShort_window (S : Lattice) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    {y : Phys} {a : ℝ} (hρa : 2 * ρ ≤ a) {z p : Cell}
    (hz : z ∈ countWindow S y (a/2)) :
    (positiveShort S η (p - z) ≠ 0 → p ∈ countWindow S y a) ∧
      (positiveShort S η (z - p) ≠ 0 → p ∈ countWindow S y a) := by
  obtain ⟨v, hv, rfl⟩ := hz
  rw [mem_closedBall, show 2*(a/2) = a by ring] at hv
  constructor
  · intro h
    obtain ⟨z', hz', hn⟩ := positiveShort_ne_zero_lift S η hη h
    refine ⟨v + z', ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, show v + z' - y = (v - y) + z' by abel]
      rw [dist_eq_norm] at hv
      linarith [norm_add_le (v - y) z']
    · change greenProjection S (v + z') = p
      rw [greenProjection_add, hz']
      change greenProjection S v + (p - greenProjection S v) = p
      abel
  · intro h
    obtain ⟨z', hz', hn⟩ := positiveShort_ne_zero_lift S η hη h
    refine ⟨v - z', ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, show v - z' - y = (v - y) - z' by abel]
      rw [dist_eq_norm] at hv
      linarith [norm_sub_le (v - y) z']
    · change greenProjection S (v - z') = p
      rw [greenProjection_sub, hz']
      change greenProjection S v - (greenProjection S v - p) = p
      abel

end Kernel

/-! ### The chart centred at `y` -/

section Chart

/-- The corner of the fundamental cell centred at `y`. -/
def windowChartBase (S : Lattice) (y : Phys) : Fin 3 → ℝ := fun k => toCoord S y k - 1/2

theorem windowChart_pos (S : Lattice) (y v : Phys) (h : ∀ k, |toCoord S (v - y) k| < 1/2) :
    chartLift S (windowChartBase S y) (greenProjection S v) = v ∧
      v ∈ hardyChartRegion S (windowChartBase S y) := by
  have hc : toCoord S (v - y) = toCoord S v - toCoord S y := Matrix.mulVec_sub _ _ _
  have mem : v ∈ hardyChartRegion S (windowChartBase S y) := by
    refine ⟨toCoord S v, fun k => ?_, fromCoord_toCoord S v⟩
    have := abs_lt.mp (h k)
    rw [hc] at this
    simp only [Pi.sub_apply] at this
    simp only [windowChartBase, Set.mem_Ioc]
    constructor <;> linarith
  exact ⟨hardyChartPosition_lift S _ mem, mem⟩

/-- The supercell is large enough for balls of radius `2 a` around every centre. -/
structure WindowFit (S : Lattice) (a : ℝ) : Prop where
  fit : 4 * a < greenInjectivityRadius S
  coord : ∀ v : Phys, ‖v‖ ≤ 2 * a → ∀ k, |toCoord S v k| < 1/2

/-- All large supercells are large enough. -/
theorem eventually_windowFit (Λ : Lattice) {a : ℝ} :
    ∀ᶠ l in atTop, ∀ hl : 1 ≤ l, WindowFit (Λ.supercell l hl) a := by
  filter_upwards [eventually_fit Λ, eventually_coord_small Λ (2 * a)]
    with l h1 h2 hl
  exact ⟨h1 hl, fun v hv => h2 hl v hv⟩

variable {S : Lattice} {a : ℝ}

theorem WindowFit.pos (hW : WindowFit S a) (y : Phys) {v : Phys} (hv : v ∈ closedBall y (2 * a)) :
    chartLift S (windowChartBase S y) (greenProjection S v) = v :=
  (windowChart_pos S y v (hW.coord (v - y) (by rwa [mem_closedBall, dist_eq_norm] at hv))).1

/-- A point of `countWindow y c` with `c ≤ a` has its chart position in the ball of radius `2 c`.
-/
theorem WindowFit.pos_mem (hW : WindowFit S a) (y : Phys) {c : ℝ} (hc : c ≤ a) {θ : Cell}
    (hθ : θ ∈ countWindow S y c) :
    chartLift S (windowChartBase S y) θ ∈ closedBall y (2 * c) := by
  obtain ⟨v, hv, rfl⟩ := hθ
  change chartLift S (windowChartBase S y) (greenProjection S v) ∈ _
  rw [hW.pos y (closedBall_subset_closedBall (by linarith) hv)]
  exact hv

/-- The short-range kernel between two points of `countWindow y a` is at most the inverse distance
of their chart positions. -/
theorem WindowFit.positiveShort_le (hW : WindowFit S a) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (hρa : 2 * ρ ≤ a) (ha : 0 < a) (y : Phys)
    {p z : Cell} (hp : p ∈ countWindow S y a) (hz : z ∈ countWindow S y a) :
    positiveShort S η (p - z) ≤
      ‖chartLift S (windowChartBase S y) p - chartLift S (windowChartBase S y) z‖⁻¹ := by
  set P := chartLift S (windowChartBase S y)
  have e : greenProjection S (P p - P z) = p - z := by
    rw [greenProjection_sub]
    change S.lift id (P p) - S.lift id (P z) = p - z
    rw [lift_hardyChartPosition, lift_hardyChartPosition]
  have hpP := hW.pos_mem y le_rfl hp
  have hzP := hW.pos_mem y le_rfl hz
  rw [mem_closedBall, dist_eq_norm] at hpP hzP
  have hn : ‖P p - P z‖ ≤ 4 * a := by
    calc ‖P p - P z‖ = ‖(P p - y) - (P z - y)‖ := by congr 1; abel
      _ ≤ ‖P p - y‖ + ‖P z - y‖ := norm_sub_le _ _
      _ ≤ 4 * a := by linarith
  rw [← e]
  exact positiveShort_le_inv_norm S η hη (by linarith) hW.fit _ hn

end Chart

/-! ### The Cauchy–Schwarz inequality -/

theorem sq_wsum_le {ι : Type*} (s : Finset ι) (c v : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i * v i)^2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, c i * v i^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (c i)) (fun i => Real.sqrt (c i) * v i)
  have e1 : ∑ i ∈ s, Real.sqrt (c i) * (Real.sqrt (c i) * v i) = ∑ i ∈ s, c i * v i :=
    Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hc i hi)]
  have e2 : ∑ i ∈ s, Real.sqrt (c i)^2 = ∑ i ∈ s, c i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hc i hi)
  have e3 : ∑ i ∈ s, (Real.sqrt (c i) * v i)^2 = ∑ i ∈ s, c i * v i^2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hc i hi)]
  rwa [e1, e2, e3] at h

/-- The Cauchy–Schwarz inequality for the sum over the electrons and the nuclei. -/
theorem two_pole_sq_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w c e : ι → ℝ)
    (w' Z c' e' : κ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ c i * e i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hw' : ∀ k ∈ t, 0 ≤ w' k ∧ w' k ≤ c' k * e' k) (hc' : ∀ k ∈ t, 0 ≤ c' k) (hZ : ∀ k ∈ t, 0 ≤ Z k) :
    (∑ i ∈ s, w i + ∑ k ∈ t, Z k * w' k)^2 ≤
      2 * ((∑ i ∈ s, c i) + ∑ k ∈ t, Z k * c' k) *
        ((∑ i ∈ s, c i * e i^2) + ∑ k ∈ t, (Z k * c' k) * e' k^2) := by
  set A := ∑ i ∈ s, w i
  set B := ∑ k ∈ t, Z k * w' k
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i hi => (hw i hi).1
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k hk => mul_nonneg (hZ k hk) (hw' k hk).1
  have hA : A ≤ ∑ i ∈ s, c i * e i := Finset.sum_le_sum fun i hi => (hw i hi).2
  have hB : B ≤ ∑ k ∈ t, (Z k * c' k) * e' k := Finset.sum_le_sum fun k hk => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hw' k hk).2 (hZ k hk)
  have cA := sq_wsum_le s c e hc
  have cB := sq_wsum_le t (fun k => Z k * c' k) e' fun k hk => mul_nonneg (hZ k hk) (hc' k hk)
  have s1 : 0 ≤ ∑ i ∈ s, c i := Finset.sum_nonneg hc
  have s2 : 0 ≤ ∑ k ∈ t, Z k * c' k := Finset.sum_nonneg fun k hk => mul_nonneg (hZ k hk) (hc' k hk)
  have s3 : 0 ≤ ∑ i ∈ s, c i * e i^2 := Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (sq_nonneg _)
  have s4 : 0 ≤ ∑ k ∈ t, (Z k * c' k) * e' k^2 :=
    Finset.sum_nonneg fun k hk => mul_nonneg (mul_nonneg (hZ k hk) (hc' k hk)) (sq_nonneg _)
  have hA2 : A^2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, c i * e i^2 :=
    (pow_le_pow_left₀ hA0 hA 2).trans cA
  have hB2 : B^2 ≤ (∑ k ∈ t, Z k * c' k) * ∑ k ∈ t, (Z k * c' k) * e' k^2 :=
    (pow_le_pow_left₀ hB0 hB 2).trans cB
  nlinarith [sq_nonneg (A - B), mul_nonneg s1 s4, mul_nonneg s2 s3]

/-! ### The integral for one electron or nucleus -/

section PoleMass

/-- The integral of `|v|⁻²` over the ball of radius `3 a`. -/
def poleMass (a : ℝ) : ℝ≥0∞ := ∫⁻ v in closedBall (0:Phys) (3*a), ENNReal.ofReal (‖v‖⁻¹^2)

theorem poleMass_ne_top (a : ℝ) : poleMass a ≠ ⊤ := by
  have hi : IntegrableOn (fun x : Phys => ‖x‖⁻¹ ^ 2) (closedBall 0 (3*a)) volume :=
    locallyIntegrable_inv_norm_sq.integrableOn_isCompact (isCompact_closedBall _ _)
  have h := hi.hasFiniteIntegral
  unfold HasFiniteIntegral at h
  unfold poleMass
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun v => ?_)) h)
  rw [Real.eNorm_eq_ofReal (sq_nonneg _)]

variable {S : Lattice} {a : ℝ}

/-- For a point `A` within `2 a` of the centre, the integral of `|A - z|⁻²` over the new positions
and spins is at most twice the integral over the ball of radius `3 a`. -/
theorem WindowFit.pole_lintegral_le (hW : WindowFit S a) (ha : 0 < a) (y : Phys) {A : Phys}
    (hA : A ∈ closedBall y (2*a)) :
    ∫⁻ r, (Prod.fst ⁻¹' countWindow S y (a/2)).indicator
        (fun r => ENNReal.ofReal (‖A - chartLift S (windowChartBase S y) r.1‖⁻¹^2)) r
        ∂spaceSpinMeasure S ≤ 2 * poleMass a := by
  set P := chartLift S (windowChartBase S y)
  set U := countWindow S y (a/2)
  have hmp := measurePreserving_hardyChartPosition S (windowChartBase S y)
  have hP : Measurable P := hmp.measurable
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  set g : Cell → ℝ≥0∞ := U.indicator (fun z => ENNReal.ofReal (‖A - P z‖⁻¹^2))
  have hg : Measurable g := Measurable.indicator
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub hP).norm.inv.pow_const 2)) hU
  have e1 : (fun r : Cell × Fin 2 => (Prod.fst ⁻¹' U).indicator
      (fun r => ENNReal.ofReal (‖A - P r.1‖⁻¹^2)) r) = fun r => g r.1 := by
    funext r
    by_cases h : r.1 ∈ U
    · rw [Set.indicator_of_mem (show r ∈ Prod.fst ⁻¹' U from h)]; simp only [g, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show r ∉ Prod.fst ⁻¹' U from h)]; simp only [g, Set.indicator_of_notMem h]
  rw [e1]
  change ∫⁻ r, g r.1 ∂(cellMeasure S).prod Measure.count ≤ _
  rw [lintegral_prod (fun r : Cell × Fin 2 => g r.1) (hg.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.count_univ]
  rw [lintegral_mul_const _ hg, mul_comm]
  have hc : ((ENat.card (Fin 2) : ℕ∞) : ℝ≥0∞) = 2 := by simp
  rw [hc]
  gcongr
  set F : Phys → ℝ≥0∞ := (closedBall y a).indicator (fun ζ => ENNReal.ofReal (‖A - ζ‖⁻¹^2))
  have hF : Measurable F := Measurable.indicator
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).norm.inv.pow_const 2))
    measurableSet_closedBall
  have step1 : ∀ z, g z ≤ F (P z) := by
    intro z
    by_cases hz : z ∈ U
    · have hm := hW.pos_mem y (c := a/2) (by linarith) hz
      rw [show 2*(a/2) = a by ring] at hm
      change (chartLift S (windowChartBase S y) z) ∈ closedBall y a at hm
      simp only [g, F, Set.indicator_of_mem hz]
      rw [Set.indicator_of_mem hm]
    · simp only [g, Set.indicator_of_notMem hz]; exact zero_le
  set G : Phys → ℝ≥0∞ := (closedBall (0:Phys) (3*a)).indicator (fun v => ENNReal.ofReal (‖v‖⁻¹^2))
  have step2 : ∀ ζ, F ζ ≤ G (ζ - A) := by
    intro ζ
    by_cases hζ : ζ ∈ closedBall y a
    · have hm : ζ - A ∈ closedBall (0:Phys) (3*a) := by
        rw [mem_closedBall, dist_eq_norm] at hζ hA
        rw [mem_closedBall_zero_iff]
        calc ‖ζ - A‖ = ‖(ζ - y) - (A - y)‖ := by congr 1; abel
          _ ≤ ‖ζ - y‖ + ‖A - y‖ := norm_sub_le _ _
          _ ≤ 3*a := by linarith
      simp only [F, G, Set.indicator_of_mem hζ, Set.indicator_of_mem hm, norm_sub_rev ζ A, le_refl]
    · simp only [F, Set.indicator_of_notMem hζ]; exact zero_le
  calc ∫⁻ z, g z ∂cellMeasure S ≤ ∫⁻ z, F (P z) ∂cellMeasure S := lintegral_mono step1
    _ = ∫⁻ ζ, F ζ ∂(volume.restrict (hardyChartRegion S (windowChartBase S y))) := hmp.lintegral_comp hF
    _ ≤ ∫⁻ ζ, F ζ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ∫⁻ ζ, G (ζ - A) := lintegral_mono step2
    _ = ∫⁻ v, G v := lintegral_sub_right_eq_self G A
    _ = poleMass a := lintegral_indicator measurableSet_closedBall _

end PoleMass

/-! ### The nuclear charge near the ball -/

section Nuclear

variable {Λ : Lattice}

/-- The nuclear charge in a region. -/
def windowNuclearCharge (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (U : Set Cell) : ℝ := by
  classical
  let _ := M.fintypeSite
  exact ∑ j : Fin 3 → Fin l, ∑ b : M.Site, M.charge b * U.indicator 1 (nucleusCell M l hl j b)

theorem windowNuclearCharge_nonneg (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (U : Set Cell) :
    0 ≤ windowNuclearCharge M l hl U := by
  classical
  let _ := M.fintypeSite
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (M.charge_pos b).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- The nuclear charge in a ball of fixed radius is bounded uniformly in the supercell and the
centre. -/
theorem windowNuclearCharge_bound (M : NeutralMotif Λ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Z ≥ (0:ℝ), ∀ l (hl : 1 ≤ l) (y : Phys),
      windowNuclearCharge M l hl (greenProjection (Λ.supercell l hl) '' closedBall y ρ) ≤ Z := by
  classical
  let _ := M.fintypeSite
  obtain ⟨B, J, hJ, hB⟩ := exists_radial_plateau hρ
  obtain ⟨C, hC, hbud⟩ := nuclear_cutoff_bound M B
  refine ⟨J * C, by positivity, fun l hl y => ?_⟩
  let S := Λ.supercell l hl
  have hper (θ : Cell) : 0 ≤ periodizedSmear S B.profile θ := by
    obtain ⟨x, rfl⟩ : ∃ x, toCell x = θ := ⟨_, chart_inputPoint S 0 θ⟩
    rw [periodizedSmear_toCell]
    exact tsum_nonneg fun _ => B.nonneg _
  have hlow (w : Phys) (hw : ‖w‖ ≤ ρ) : 1/J ≤ periodizedSmear S B.profile (greenProjection S w) := by
    rw [greenProjection_eq, periodizedSmear_toCell]
    have hsum := summable_smear_translates S B (toCoord S w)
    have h0 := hsum.le_tsum 0 (fun m _ => B.nonneg _)
    have h1 : B.profile (fromCoord S (toCoord S w + fun i => ((0 : Fin 3 → ℤ) i : ℝ))) = 1/J := by
      rw [show (toCoord S w + fun i => ((0 : Fin 3 → ℤ) i : ℝ)) = toCoord S w by
        funext i; simp, fromCoord_toCoord]
      have := hB w hw
      field_simp; linarith
    rw [← h1]
    exact h0
  have hb := hbud l hl (greenProjection S y)
  unfold shortNuclearPotential at hb
  unfold windowNuclearCharge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hJ.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hz := M.charge_pos b
  by_cases hk : nucleusCell M l hl j b ∈ greenProjection S '' closedBall y ρ
  · rw [Set.indicator_of_mem hk, Pi.one_apply, mul_one]
    obtain ⟨v, hv, hve⟩ := hk
    rw [mem_closedBall, dist_eq_norm] at hv
    have hl' := hlow (y - v) (by rw [norm_sub_rev]; exact hv)
    have e : greenProjection S y - toCell (toCoord S (M.nuclearPosition l j b)) =
        greenProjection S (y - v) := by
      rw [greenProjection_sub]
      change greenProjection S y - nucleusCell M l hl j b = _
      rw [← hve]
    rw [e]
    have : J * (1/J) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl' (mul_pos hJ hz).le]
  · rw [Set.indicator_of_notMem hk, mul_zero]
    exact mul_nonneg hJ.le (mul_nonneg hz.le (hper _))

end Nuclear

theorem lintegral_wsum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (c : ι → ℝ≥0∞) (f : ι → α → ℝ≥0∞) (hf : ∀ k ∈ s, Measurable (f k)) {D : ℝ≥0∞}
    (hD : ∀ k ∈ s, c k ≠ 0 → ∫⁻ x, f k x ∂μ ≤ D) :
    ∫⁻ x, ∑ k ∈ s, c k * f k x ∂μ ≤ (∑ k ∈ s, c k) * D := by
  rw [lintegral_finsetSum s (fun k hk => (hf k hk).const_mul _), Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [lintegral_const_mul _ (hf k hk)]
  by_cases h : c k = 0
  · simp [h]
  · exact mul_le_mul_right (hD k hk h) _

/-! ### The squared potential at the new position -/

section AnchorPole
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The integral over the new position of the squared potential is at most quadratic in the
count. -/
theorem WindowFit.shortAnchorPole_le (hW : WindowFit (Λ.supercell l hl) a) (ha : 0 < a)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (hρa : 2 * ρ ≤ a) (y : Phys) (x : SectorConfig (M.q*l^3)) :
    shortAnchorPole M l hl η (countWindow (Λ.supercell l hl) y (a/2)) x ≤
      ENNReal.ofReal (2 * (electronCount (countWindow (Λ.supercell l hl) y a) x +
        windowNuclearCharge M l hl (countWindow (Λ.supercell l hl) y a))^2) * (2 * poleMass a) := by
  classical
  let _ := M.fintypeSite
  set S := Λ.supercell l hl
  set U := countWindow S y (a/2)
  set U' := countWindow S y a
  set P := chartLift S (windowChartBase S y)
  set w := positiveShort S η
  set i0 : Fin (M.q*l^3) := ⟨0, particles_pos M hl⟩
  have hP : Measurable P := (measurePreserving_hardyChartPosition S _).measurable
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have hUU' : U ⊆ U' := countWindow_mono S y (by linarith)
  let R : (Fin 3 → Fin l) × M.Site → Cell := fun k => nucleusCell M l hl k.1 k.2
  let c : Fin (M.q*l^3) → ℝ := fun i => U'.indicator (fun _ => (1:ℝ)) (x i).1
  let c' : (Fin 3 → Fin l) × M.Site → ℝ := fun k => U'.indicator (fun _ => (1:ℝ)) (R k)
  let Z : (Fin 3 → Fin l) × M.Site → ℝ := fun k => M.charge k.2
  let T : ℝ := (∑ i ∈ Finset.univ.erase i0, c i) + ∑ k, Z k * c' k
  have hc0 (i) : 0 ≤ c i := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hc'0 (k) : 0 ≤ c' k := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hZ0 (k) : 0 ≤ Z k := (M.charge_pos k.2).le
  have hT0 : 0 ≤ T := add_nonneg (Finset.sum_nonneg fun i _ => hc0 i)
    (Finset.sum_nonneg fun k _ => mul_nonneg (hZ0 k) (hc'0 k))
  have hT : T ≤ electronCount U' x + windowNuclearCharge M l hl U' := by
    have h1 : ∑ i ∈ Finset.univ.erase i0, c i ≤ electronCount U' x := by
      rw [electronCount_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => hc0 i
    have h2 : ∑ k, Z k * c' k = windowNuclearCharge M l hl U' := by
      unfold windowNuclearCharge
      rw [← Finset.univ_product_univ, Finset.sum_product]
      rfl
    simp only [T]; linarith
  let f (A : Phys) (r : Cell × Fin 2) : ℝ≥0∞ :=
    (Prod.fst ⁻¹' U).indicator (fun r => ENNReal.ofReal (‖A - P r.1‖⁻¹^2)) r
  have hf (A : Phys) : Measurable (f A) := Measurable.indicator
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub (hP.comp measurable_fst)).norm.inv.pow_const 2))
    (measurable_fst hU)
  -- pointwise
  have point (r : Cell × Fin 2) :
      (Prod.fst ⁻¹' U).indicator (fun r => ENNReal.ofReal
        ((shortPole M l hl w x r.1)^2)) r ≤
      ENNReal.ofReal (2 * T) * ((∑ i ∈ Finset.univ.erase i0, ENNReal.ofReal (c i) * f (P (x i).1) r) +
        ∑ k, ENNReal.ofReal (Z k * c' k) * f (P (R k)) r) := by
    by_cases hr : r ∈ Prod.fst ⁻¹' U
    · have hrU : r.1 ∈ U := hr
      simp only [Set.indicator_of_mem hr, f]
      have bound := two_pole_sq_le (Finset.univ.erase i0) Finset.univ
        (fun i => w ((x i).1 - r.1)) c (fun i => ‖P (x i).1 - P r.1‖⁻¹)
        (fun k => w (r.1 - R k)) Z c' (fun k => ‖P (R k) - P r.1‖⁻¹)
        (fun i _ => by
          refine ⟨positiveShort_nonneg S η _, ?_⟩
          by_cases hi : (x i).1 ∈ U'
          · simp only [c, Set.indicator_of_mem hi, one_mul]
            exact hW.positiveShort_le η hη hρa ha y hi (hUU' hrU)
          · simp only [c, Set.indicator_of_notMem hi, zero_mul]
            by_contra hne
            exact hi ((positiveShort_window S η hη (by linarith) hrU).1
              (fun h0 => hne (le_of_eq h0)))) (fun i _ => hc0 i)
        (fun k _ => by
          refine ⟨positiveShort_nonneg S η _, ?_⟩
          by_cases hk : R k ∈ U'
          · simp only [c', Set.indicator_of_mem hk, one_mul]
            rw [norm_sub_rev]
            exact hW.positiveShort_le η hη hρa ha y (hUU' hrU) hk
          · simp only [c', Set.indicator_of_notMem hk, zero_mul]
            by_contra hne
            exact hk ((positiveShort_window S η hη (by linarith) hrU).2
              (fun h0 => hne (le_of_eq h0)))) (fun k _ => hc'0 k) (fun k _ => hZ0 k)
      have e : shortPole M l hl w x r.1 = ∑ i ∈ Finset.univ.erase i0, w ((x i).1 - r.1) +
          ∑ k, Z k * w (r.1 - R k) := by
        unfold shortPole
        rw [← Finset.univ_product_univ, Finset.sum_product]
      rw [e]
      refine (ENNReal.ofReal_le_ofReal bound).trans (le_of_eq ?_)
      have hs1 : 0 ≤ ∑ i ∈ Finset.univ.erase i0, c i * ‖P (x i).1 - P r.1‖⁻¹^2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (sq_nonneg _)
      have hs2 : 0 ≤ ∑ k, Z k * c' k * ‖P (R k) - P r.1‖⁻¹^2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hZ0 k) (hc'0 k)) (sq_nonneg _)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hs1 hs2,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hc0 i) (sq_nonneg _)),
        ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (mul_nonneg (hZ0 k) (hc'0 k)) (sq_nonneg _))]
      congr 2
      · exact Finset.sum_congr rfl fun i _ => by
          rw [ENNReal.ofReal_mul (hc0 i)]
      · exact Finset.sum_congr rfl fun k _ => by
          rw [ENNReal.ofReal_mul (mul_nonneg (hZ0 k) (hc'0 k))]
    · simp only [Set.indicator_of_notMem hr]; exact zero_le
  have mX : Measurable fun r => ∑ i ∈ Finset.univ.erase i0, ENNReal.ofReal (c i) * f (P (x i).1) r :=
    Finset.measurable_sum _ fun i _ => (hf _).const_mul _
  have mY : Measurable fun r => ∑ k, ENNReal.ofReal (Z k * c' k) * f (P (R k)) r :=
    Finset.measurable_sum _ fun k _ => (hf _).const_mul _
  have I1 := lintegral_wsum_le (μ := spaceSpinMeasure S) (Finset.univ.erase i0)
    (fun i => ENNReal.ofReal (c i)) (fun i => f (P (x i).1)) (fun i _ => hf _) (D := 2 * poleMass a)
    (fun i _ hi => by
      have hm : (x i).1 ∈ U' := by
        by_contra hn
        exact hi (by simp [c, Set.indicator_of_notMem hn])
      exact hW.pole_lintegral_le ha y (hW.pos_mem y le_rfl hm))
  have I2 := lintegral_wsum_le (μ := spaceSpinMeasure S) Finset.univ
    (fun k => ENNReal.ofReal (Z k * c' k)) (fun k => f (P (R k))) (fun k _ => hf _) (D := 2 * poleMass a)
    (fun k _ hk => by
      have hm : R k ∈ U' := by
        by_contra hn
        exact hk (by simp [c', Set.indicator_of_notMem hn])
      exact hW.pole_lintegral_le ha y (hW.pos_mem y le_rfl hm))
  unfold shortAnchorPole
  calc _ ≤ ∫⁻ r, ENNReal.ofReal (2 * T) * ((∑ i ∈ Finset.univ.erase i0, ENNReal.ofReal (c i) * f (P (x i).1) r) +
        ∑ k, ENNReal.ofReal (Z k * c' k) * f (P (R k)) r) ∂spaceSpinMeasure S := lintegral_mono point
    _ = ENNReal.ofReal (2 * T) * ((∫⁻ r, ∑ i ∈ Finset.univ.erase i0, ENNReal.ofReal (c i) * f (P (x i).1) r
          ∂spaceSpinMeasure S) + ∫⁻ r, ∑ k, ENNReal.ofReal (Z k * c' k) * f (P (R k)) r ∂spaceSpinMeasure S) := by
        rw [lintegral_const_mul, lintegral_add_left mX]
        exact mX.add mY
    _ ≤ ENNReal.ofReal (2 * T) * ((∑ i ∈ Finset.univ.erase i0, ENNReal.ofReal (c i)) * (2 * poleMass a) +
          (∑ k, ENNReal.ofReal (Z k * c' k)) * (2 * poleMass a)) := by gcongr
    _ = ENNReal.ofReal (2 * T) * ENNReal.ofReal T * (2 * poleMass a) := by
        rw [← add_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hc0 i),
          ← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hZ0 k) (hc'0 k)),
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => hc0 i)
            (Finset.sum_nonneg fun k _ => mul_nonneg (hZ0 k) (hc'0 k))]
        ring
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        nlinarith [mul_le_mul hT hT hT0 (hT0.trans hT)]

end AnchorPole

/-! ## The cost -/

theorem moment_lintegral_eq {S : Lattice} {n : ℕ} {V : Set Cell} (hV : MeasurableSet V) (m : ℕ)
    (u : SpaceSpinL2 S n) :
    ∫⁻ x, ENNReal.ofReal ((1 + electronCount V x)^m) * ‖u x‖ₑ^2 ∂fermionConfigMeasure S n =
      ENNReal.ofReal (WeightedDerivatives.moment S V m u) := by
  unfold WeightedDerivatives.moment
  rw [ofReal_integral_eq_lintegral_ofReal (WeightedDerivatives.moment_integrable _ hV m u)
    (ae_of_all _ fun q => by have := electronCount_nonneg V q; positivity)]
  refine lintegral_congr fun x => ?_
  have h0 : 0 ≤ electronCount V x := (electronCount_le V x).1
  rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]

end ThermalCrystals.Interacting

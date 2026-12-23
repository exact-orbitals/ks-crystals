module

public import ThermalCrystals.Ground.ColumnChartEquation
public import ThermalCrystals.Ground.ColumnBallMass
public import ThermalCrystals.Ground.ShiftedFormCauchySchwarz
public import ThermalCrystals.Ground.ShiftedFormSupermean

/-!
# Integrability and Cauchy–Schwarz on balls for the tagged column

For a ground cell `E`, a chart-separated centre `c` and the chart column `F(x) = F_E(c + x)`:

* Cauchy–Schwarz on a set of finite measure (`setIntegral_sqrt_le`).
* For almost every `z`, the shifted form `x ↦ W_{c+x}[F(z)]` is integrable on a ball. This comes
  from the supermean inequality (`spectatorForm_add_pole_average_le`) with a smooth smear bounded below on
  `B_{2ρ}(0)`.
* `n/|x|²` is integrable on a ball by `column_chart_hardy` with pole `c` and a cutoff equal to `1`
  on `B_ρ(c)`.
* The count density is integrable on every ball, and a continuous compactly supported function
  times the chart column is integrable.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Laplacian

namespace ThermalCrystals.Ground

open Interacting Spectator ColumnChart

variable {Λ : Lattice}

/-! ## Real inequalities and Cauchy–Schwarz on a set -/

/-- If `X ≤ (t I + t⁻¹ m)/2` for every `t > 0`, then `X ≤ √(m I)`. -/
theorem le_sqrt_mul_of_forall {X I m : ℝ} (hI : 0 ≤ I) (hm : 0 ≤ m)
    (h : ∀ t > (0 : ℝ), X ≤ (t * I + t⁻¹ * m) / 2) : X ≤ Real.sqrt (m * I) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.sqrt_nonneg _)
  rw [Real.le_sqrt hX.le (mul_nonneg hm hI)]
  rcases hI.eq_or_lt with hI0 | hIpos
  · exfalso
    have h1 := h ((m + 1) / X) (div_pos (by linarith) hX)
    rw [← hI0, mul_zero, zero_add, inv_div] at h1
    have h2 : X / (m + 1) * m ≤ X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · have h1 := h (X / I) (div_pos hX hIpos)
    have e1 : X / I * I = X := div_mul_cancel₀ X hIpos.ne'
    have e2 : (X / I)⁻¹ * m = m * I / X := by
      rw [inv_div]
      field_simp
    rw [e1, e2] at h1
    have h3 : X ≤ m * I / X := by linarith
    have h4 := (le_div_iff₀ hX).1 h3
    nlinarith

/-- `√u ≤ (t u + t⁻¹)/2` for `u ≥ 0` and `t > 0`. -/
private theorem sqrt_le_weighted_amgm {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    Real.sqrt u ≤ (t * u + t⁻¹) / 2 := by
  have hs := Real.sq_sqrt hu
  have h0 : 0 ≤ t⁻¹ * (t * Real.sqrt u - 1) ^ 2 :=
    mul_nonneg (inv_nonneg.2 ht.le) (sq_nonneg _)
  have e : t⁻¹ * (t * Real.sqrt u - 1) ^ 2 = t * Real.sqrt u ^ 2 - 2 * Real.sqrt u + t⁻¹ := by
    field_simp
    ring
  rw [e, hs] at h0
  linarith

/-- `√a √b ≤ (a + b)/2` for `a, b ≥ 0`. -/
theorem sqrt_mul_sqrt_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ (a + b) / 2 := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

/-- **Cauchy–Schwarz on a set of finite measure**: for `f ≥ 0` integrable on `s`,
`√f` is integrable on `s` and `∫_s √f ≤ √(|s| ∫_s f)`. -/
theorem setIntegral_sqrt_le {f : Phys → ℝ} {s : Set Phys} (hs : MeasurableSet s)
    (hfin : volume s < ⊤) (hf : IntegrableOn f s) (hf0 : ∀ x ∈ s, 0 ≤ f x) :
    IntegrableOn (fun x => Real.sqrt (f x)) s ∧
      ∫ x in s, Real.sqrt (f x) ≤ Real.sqrt (volume.real s * ∫ x in s, f x) := by
  have hint : IntegrableOn (fun x => Real.sqrt (f x)) s := by
    refine Integrable.mono' (g := fun x => 1 + |f x|)
      ((integrableOn_const (C := (1 : ℝ)) hfin.ne).add hf.abs)
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.1) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (f x), le_abs_self (f x)]
  refine ⟨hint, le_sqrt_mul_of_forall (setIntegral_nonneg hs hf0) measureReal_nonneg
    fun t ht => ?_⟩
  have hg : IntegrableOn (fun x => (t * f x + t⁻¹) / 2) s :=
    ((hf.const_mul t).add (integrableOn_const hfin.ne)).div_const 2
  calc ∫ x in s, Real.sqrt (f x) ≤ ∫ x in s, (t * f x + t⁻¹) / 2 :=
        setIntegral_mono_on hint hg hs fun x hx => sqrt_le_weighted_amgm (hf0 x hx) ht
    _ = (t * (∫ x in s, f x) + t⁻¹ * volume.real s) / 2 := by
        rw [integral_div, integral_add (hf.const_mul t) (integrableOn_const hfin.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real s)]

/-- The volume of a ball about the origin of `ℝ³`: `|B_ρ| = |B_1| ρ³`. -/
theorem volume_real_ball_eq_mul_cube {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball (0 : Phys) ρ) = volume.real (ball (0 : Phys) 1) * ρ ^ 3 := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume (0 : Phys) hρ,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    mul_comm]

/-- A function dominated by the indicator of `s` times an integrable function is integrable,
and the norm of its integral is at most the set integral of the dominating function. -/
theorem norm_integral_le_of_indicator {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : Phys → E'} {g : Phys → ℝ} {s : Set Phys} (hs : MeasurableSet s)
    (hf : AEStronglyMeasurable f volume) (hg : IntegrableOn g s)
    (hfg : ∀ᵐ x, ‖f x‖ ≤ s.indicator g x) :
    Integrable f ∧ ‖∫ x, f x‖ ≤ ∫ x in s, g x := by
  have hgi : Integrable (s.indicator g) := hg.integrable_indicator hs
  refine ⟨hgi.mono' hf hfg, ?_⟩
  calc ‖∫ x, f x‖ ≤ ∫ x, ‖f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, s.indicator g x :=
        integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) hgi hfg
    _ = ∫ x in s, g x := integral_indicator hs

/-- The inner product of a Bochner integral with a fixed vector, in the left argument. -/
theorem inner_setIntegral_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : Phys → H} (hf : Integrable f) (w : H) :
    ⟪∫ x, f x, w⟫_ℂ = ∫ x, ⟪f x, w⟫_ℂ := by
  rw [← inner_conj_symm, ← integral_inner hf w, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun x => inner_conj_symm _ _)

/-! ## A smooth radial smear bounded below on a ball -/

/-- For `R > 0` there is a smooth radial probability density supported in `B_{2R}(0)` that is
at least a positive constant `δ` on the closed ball of radius `R`. -/
private theorem exists_smear_ge_on_ball {R : ℝ} (hR : 0 < R) :
    ∃ η : Phys → ℝ, ∃ δ > (0 : ℝ), GreenSmear (2 * R) η ∧ ∀ t : Phys, ‖t‖ ≤ R → δ ≤ η t := by
  let f : ContDiffBump (0 : ℝ) := ⟨R ^ 2, (2 * R) ^ 2, by positivity, by nlinarith⟩
  let ψ : Phys → ℝ := fun y => f (‖y‖ ^ 2)
  have hψs : ContDiff ℝ ∞ ψ := f.contDiff.comp (contDiff_norm_sq ℝ)
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => f.nonneg
  have hψsupp : Function.support ψ ⊆ ball 0 (2 * R) := by
    intro y hy
    have hmem : ‖y‖ ^ 2 ∈ Function.support f := hy
    rw [f.support_eq, mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hmem
  have hψone : ∀ y : Phys, ‖y‖ ≤ R → ψ y = 1 := by
    intro y hy
    apply f.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg y) hy 2
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      (hψsupp.trans ball_subset_closedBall)
  have hψi : Integrable ψ := hψs.continuous.integrable_of_hasCompactSupport hψc
  have hI : 0 < ∫ y, ψ y := by
    rw [integral_pos_iff_support_of_nonneg (fun y => hψ0 y) hψi]
    refine (measure_ball_pos volume (0 : Phys) hR).trans_le (measure_mono fun y hy => ?_)
    rw [mem_ball_zero_iff] at hy
    rw [Function.mem_support, hψone y hy.le]
    exact one_ne_zero
  refine ⟨fun y => ψ y / ∫ y, ψ y, (∫ y, ψ y)⁻¹, inv_pos.2 hI, ?_, fun t ht => ?_⟩
  · refine ⟨by positivity, hψs.div_const _, fun x y hxy => ?_, fun x => div_nonneg (hψ0 x) hI.le,
      fun y hy => hψsupp fun h0 => hy ?_, ?_⟩
    · simp only [ψ, hxy]
    · simp only [h0, zero_div]
    · rw [integral_div, div_self hI.ne']
  · simp only
    rw [hψone t ht, one_div]

/-! ## Integrability on balls for the tagged column -/

section Column

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- Translation of an almost-everywhere statement: `∀ᵐ y, P y` gives `∀ᵐ x, P (c + x)`. -/
theorem ae_chart_translate (c : Phys) {P : Phys → Prop} (h : ∀ᵐ y : Phys, P y) :
    ∀ᵐ x : Phys, P (c + x) :=
  (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae h

/-- **The shifted form is integrable in the position of the tag.** For almost every `z`, for every
vector `v` in the form domain at `c + z`, the map `x ↦ W^K_{c+x}[v]` is integrable on `B_ρ(0)`
whenever `‖z‖ < ρ` and `5ρ ≤ a`. The supermean inequality (`spectatorForm_add_pole_average_le`) at
`y = c + z` with a smear bounded below by `δ > 0` on `B_{2ρ}(0)` gives the integrability of
`η(x - z) W_{c+x}[v]`; dividing by `η(x - z) ≥ δ` on `B_ρ(0)` keeps it. -/
theorem shiftedForm_integrableOn_ball (E : GroundCell M l hl) (c : Phys) :
    ∀ᵐ z : Phys, ∀ (a K ρ : ℝ), ChartSeparated M c a → 0 < ρ → 5 * ρ ≤ a → ‖z‖ < ρ →
      ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
        SpectatorFormDomain E (greenProjection (Λ.supercell l hl) (c + z)) v →
        IntegrableOn (fun x => E.shiftedForm c a K (c + x) v) (ball (0 : Phys) ρ) := by
  filter_upwards [ae_chart_translate c (spectatorForm_add_pole_average_le E)] with z hz
  intro a K ρ hsep hρ h5 hzρ v hv
  obtain ⟨η, δ, hδ, hη, hηδ⟩ := exists_smear_ge_on_ball (R := 2 * ρ) (by positivity)
  have hya : ‖c + z - c‖ + 2 * (2 * ρ) ≤ a := by
    rw [add_sub_cancel_left]
    linarith
  obtain ⟨hint, -⟩ := hz c a hsep _ η hη hya v hv
  have hint' : Integrable (fun t => η t *
      (E.spectatorForm (greenProjection (Λ.supercell l hl) (c + z + t)) v +
        centreCharge M c / ‖c + z + t - c‖ * ‖v‖ ^ 2)) := hint
  have h1 : Integrable (fun x => η (x - z) *
      (E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
        centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2)) := by
    refine (hint'.comp_sub_right z).congr (ae_of_all _ fun x => ?_)
    have e : c + z + (x - z) = c + x := by abel
    simp only [e]
  have hηm : Measurable fun x => η (x - z) :=
    hη.smooth.continuous.measurable.comp (measurable_sub_const z)
  have hb : ∀ x ∈ ball (0 : Phys) ρ, δ ≤ η (x - z) := fun x hx => by
    apply hηδ
    rw [mem_ball_zero_iff] at hx
    calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 * ρ := by linarith
  have h2 : IntegrableOn (fun x => (η (x - z))⁻¹ * (η (x - z) *
      (E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
        centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2))) (ball (0 : Phys) ρ) := by
    refine Integrable.bdd_mul (c := δ⁻¹) h1.integrableOn hηm.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_inv, Real.norm_of_nonneg (hη.nonneg _)]
    exact inv_anti₀ hδ (hb x hx)
  have h3 : IntegrableOn (fun x =>
      E.spectatorForm (greenProjection (Λ.supercell l hl) (c + x)) v +
        centreCharge M c / ‖c + x - c‖ * ‖v‖ ^ 2) (ball (0 : Phys) ρ) := by
    refine h2.congr_fun (fun x hx => ?_) measurableSet_ball
    have hne : η (x - z) ≠ 0 := (hδ.trans_le (hb x hx)).ne'
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact h3.add (integrableOn_const
    (C := K * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v)
    measure_ball_lt_top.ne)

/-- **Hardy integrability of the pole.** If `B_{4ρ}(c)` lies in one chart of the supercell,
then `‖F(c + x)‖²/|x|²` is integrable on `B_ρ(0)` (`column_chart_hardy` with pole `c` and a
smooth cutoff equal to `1` on `B_ρ(c)`). -/
theorem column_pole_integrableOn_ball (E : GroundCell M l hl) (c : Phys) {ρ : ℝ}
    (hρ : 0 < ρ) (b : Fin 3 → ℝ) (hball : ball c (4 * ρ) ⊆ hardyChartRegion (Λ.supercell l hl) b) :
    IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2) (ball (0 : Phys) ρ) := by
  let χ : ContDiffBump c := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have hin : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (show χ.rOut < 4 * ρ by simp only [χ]; linarith)).trans hball
  have hH := E.column_chart_hardy c b χ χ.contDiff χ.hasCompactSupport hin
  have hgrad : ∀ a : Fin 3, ∫⁻ y, ‖gradient χ y a • (Λ.supercell l hl).lift E.column y +
      χ y • (Λ.supercell l hl).lift (E.columnGrad a) y‖ₑ ^ 2 < ⊤ := by
    intro a
    have hm := E.column_chartGradient_memLp b χ χ.contDiff χ.hasCompactSupport hin a
    have hi := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm).lintegral_lt_top
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) hi
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsum : ∫⁻ y, ∑ a, ‖gradient χ y a • (Λ.supercell l hl).lift E.column y +
      χ y • (Λ.supercell l hl).lift (E.columnGrad a) y‖ₑ ^ 2 < ⊤ := by
    rw [lintegral_finsetSum' _ fun a _ => ((E.column_chartGradient_memLp b χ χ.contDiff
      χ.hasCompactSupport hin a).aestronglyMeasurable.eNorm).pow_const 2]
    exact ENNReal.sum_lt_top.2 fun a _ => hgrad a
  have hlt := hH.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hsum)
  have hmeas : Measurable fun x => ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2 :=
    ((E.chartColumn_stronglyMeasurable c).norm.measurable.pow_const 2).div
      (measurable_norm.pow_const 2)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  show ∫⁻ x in ball (0 : Phys) ρ, ‖‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2‖ₑ < ⊤
  calc ∫⁻ x in ball (0 : Phys) ρ, ‖‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2‖ₑ
      = ∫⁻ x in ball (0 : Phys) ρ, ENNReal.ofReal
          (‖χ (c + x) • (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 / ‖c + x - c‖ ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
        have h1 : χ (c + x) = 1 := by
          apply χ.one_of_mem_closedBall
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          exact (mem_ball_zero_iff.1 hx).le
        rw [h1, one_smul, add_sub_cancel_left, ← ofReal_norm,
          Real.norm_of_nonneg (by positivity)]
        rfl
    _ ≤ ∫⁻ x, ENNReal.ofReal
          (‖χ (c + x) • (Λ.supercell l hl).lift E.column (c + x)‖ ^ 2 / ‖c + x - c‖ ^ 2) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ENNReal.ofReal
          (‖χ y • (Λ.supercell l hl).lift E.column y‖ ^ 2 / ‖y - c‖ ^ 2) :=
        lintegral_add_left_eq_self (fun y => ENNReal.ofReal
          (‖χ y • (Λ.supercell l hl).lift E.column y‖ ^ 2 / ‖y - c‖ ^ 2)) c
    _ < ⊤ := hlt

/-- A continuous compactly supported function against the chart column is integrable. -/
theorem integrable_test_smul_chartColumn (E : GroundCell M l hl) (c : Phys)
    {ψ : Phys → ℂ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => ψ x • E.chartColumn c x) := by
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_ball (0 : Phys)
  obtain ⟨Cψ, hCψ⟩ := hψ.bounded_above_of_compact_support hψc
  have ht : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hn : IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (ball (0 : Phys) (max R 1)) := by
    have h1 := (ball_mass_le_gauss E c 1 (max R 1) ht).1
    rw [one_mul] at h1
    exact h1
  obtain ⟨hsn, -⟩ := setIntegral_sqrt_le measurableSet_ball measure_ball_lt_top hn
    (fun x _ => sq_nonneg _)
  refine (norm_integral_le_of_indicator (f := fun x => ψ x • E.chartColumn c x)
    measurableSet_ball (hψ.aestronglyMeasurable.smul
      (E.chartColumn_stronglyMeasurable c).aestronglyMeasurable)
    (hsn.const_mul Cψ) (ae_of_all _ fun x => ?_)).1
  by_cases hx : x ∈ ball (0 : Phys) (max R 1)
  · rw [indicator_of_mem hx, Real.sqrt_sq (norm_nonneg _), norm_smul]
    exact mul_le_mul_of_nonneg_right (hCψ x) (norm_nonneg _)
  · have hx' : x ∉ tsupport ψ := fun h' => hx (ball_subset_ball (le_max_left _ _) (hR h'))
    rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx', zero_smul, norm_zero]

/-- The count density `C(c + x)` is integrable on every ball `B_ρ(0)`:
`C ≤ (1 + spectators)² n`. -/
theorem chartCount_integrableOn_ball (E : GroundCell M l hl) (c : Phys) (a : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun x => E.chartCount c a (c + x)) (ball (0 : Phys) ρ) := by
  have hn := (ball_mass_le_gauss E c 1 ρ hρ).1
  rw [one_mul] at hn
  have hm : AEMeasurable (fun x => E.chartCount c a (c + x)) :=
    (E.aemeasurable_chartCount c a).comp_quasiMeasurePreserving
      (measurePreserving_add_left volume c).quasiMeasurePreserving
  refine (hn.const_mul ((1 + (spectators M l : ℝ)) ^ 2)).mono'
    hm.aestronglyMeasurable.restrict (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ E.chartCount c a (c + x) from countForm_nonneg _ _)]
  exact countForm_le (measurableSet_radialCoreBall _ _ _) _

end Column

end ThermalCrystals.Ground

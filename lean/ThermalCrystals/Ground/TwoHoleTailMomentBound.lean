module

public import ThermalCrystals.Ground.TwoHoleTailWeightSymbols
public import ThermalCrystals.Ground.TwoTagExteriorFieldBound
public import ThermalCrystals.Ground.TwoHoleTailFieldWeight
public import ThermalCrystals.L2Norm

/-! The weighted chart mass of the two-tag column is bounded by the corresponding moment of the
masked column measure. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting ColumnRegularity SmoothMultiplier Transport

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "X" => Euclid 6
local notation "P" => TwoColumnIndex (N-2)
local notation "ν" => twoTagColumnMeasure S (N-2)

theorem enorm_ofReal_mul_sq (a : ℝ) (z : ℂ) :
    ‖(a:ℂ) * z‖ₑ ^ 2 = ENNReal.ofReal (a^2) * ‖z‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Pointwise in the tag positions, the masked column norm is at most the weighted entry
lintegral. Off the square-integrable slices the column is zero. -/
theorem mult_twoColumn_eNorm_le (Γ : GroundCell M l hl) (hn : 2 ≤ N) (g : Rep (N-2))
    (θ : Cell × Cell) :
    ‖twoHoleColumnMult S g (Γ.twoColumn hn θ)‖ₑ ^ 2 ≤
      ∫⁻ p, ENNReal.ofReal ((g p.2.2.2)^2) * ‖Γ.twoColumnFun hn θ p‖ₑ ^ 2 ∂ν := by
  by_cases hm : MemLp (Γ.twoColumnFun hn θ) 2 ν
  · rw [enorm_sq_Lp]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [twoHoleColumnMult_ae g (Γ.twoColumn hn θ), coeFn_curryL2 (f := Γ.twoColumnFun hn) hm]
      with p h₁ h₂
    change ‖(twoHoleColumnMult S g (Γ.twoColumn hn θ)) p‖ₑ ^ 2 = _
    rw [h₁]
    change ‖(g p.2.2.2 : ℂ) * (curryL2 ν (Γ.twoColumnFun hn) θ) p‖ₑ ^ 2 = _
    rw [h₂]
    exact enorm_ofReal_mul_sq _ _
  · have h0 : Γ.twoColumn hn θ = 0 := curryL2_of_not_memLp hm
    rw [h0, map_zero]
    simp

/-- Weighted chart mass bound. The weighted chart mass of the column on `B_r × B_s` is bounded by
the moment of `w` under the masked column measure, when `g² ≤ J_δ² w` and both tag cutoffs equal one
on the chart balls. -/
theorem twoHole_chart_mass_le_fieldMeasure (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (cut : FieldTagCutoffs S) (c R : Phys) {ρ r s : ℝ}
    (hχ : EqOn cut.χ 1 (closedBall c ρ)) (hη : EqOn cut.η 1 (closedBall R ρ))
    (hr : r ≤ ρ) (hs : s ≤ ρ) (δc : ℝ) (g : Rep (N-2)) (w : SectorConfig (N-2) → ℝ)
    (hw : Measurable w) (hw0 : ∀ q, 0 ≤ w q)
    (bound : ∀ q, (g q)^2 ≤ (twoHoleSmoothRep (N-2) (greenProjection S c) (greenProjection S R) δc q)^2 * w q) :
    ∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) s,
        ‖twoHoleColumnMult S g (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ≤
      ∫⁻ v, ENNReal.ofReal (w v.2.2.2.2) ∂(Γ.twoColumnFieldMeasure hn cut
        (greenProjection S c) (greenProjection S R) δc) := by
  let jt := fun a : X => jointTagCutoff cut.χ cut.η a
  let m := fun q : SectorConfig (N-2) =>
    twoHoleSmoothRep (N-2) (greenProjection S c) (greenProjection S R) δc q
  -- inner entry lintegral at the absolute tag positions
  let I := fun θ : Cell × Cell =>
    ∫⁻ p, ENNReal.ofReal ((g p.2.2.2)^2) * ‖Γ.twoColumnFun hn θ p‖ₑ ^ 2 ∂ν
  let G := fun z : Phys × Phys =>
    ENNReal.ofReal ((cut.χ z.1 * cut.η z.2)^2) * I (greenProjection S z.1, greenProjection S z.2)
  -- step 1: restrict to the chart balls and insert the cutoffs
  have step₁ : ∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) s,
        ‖twoHoleColumnMult S g (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ≤
      ∫⁻ z, G ((c, R) + z) := by
    rw [← lintegral_indicator (measurableSet_ball.prod measurableSet_ball)]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ ball (0:Phys) r ×ˢ ball (0:Phys) s
    · rw [indicator_of_mem hz]
      have h1 : cut.χ (c + z.1) = 1 := hχ (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (le_of_lt (mem_ball_zero_iff.mp hz.1)).trans hr)
      have h2 : cut.η (R + z.2) = 1 := hη (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (le_of_lt (mem_ball_zero_iff.mp hz.2)).trans hs)
      change _ ≤ ENNReal.ofReal ((cut.χ (c + z.1) * cut.η (R + z.2))^2) *
        I (greenProjection S (c + z.1), greenProjection S (R + z.2))
      rw [h1, h2, one_mul, one_pow, ENNReal.ofReal_one, one_mul, greenProjection_add, greenProjection_add]
      exact mult_twoColumn_eNorm_le Γ hn g _
    · rw [indicator_of_notMem hz]
      exact bot_le
  -- step 2: translate to absolute positions
  have step₂ : (∫⁻ z, G ((c, R) + z)) = ∫⁻ z, G z := by
    rw [Measure.volume_eq_prod]
    exact lintegral_add_left_eq_self G (c, R)
  -- step 3: pass to the Cartesian two-tag chart
  have step₃ : (∫⁻ z, G z) = ∫⁻ a : X, G (jointTagCoords a) :=
    (jointTagCoords_preserving.lintegral_comp_emb
      jointTagCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding G).symm
  -- step 4: Tonelli and the density of the field measure
  have hent := Γ.measurable_twoColumnChartEntry hn
  have hjt : Measurable jt :=
    ((cut.sx.continuous.comp (continuous_fst.comp jointTagCoords.continuous)).mul
      (cut.sy.continuous.comp (continuous_snd.comp jointTagCoords.continuous))).measurable
  have hg : Measurable fun v : X × P => g v.2.2.2.2 :=
    g.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hm : Measurable fun v : X × P => m v.2.2.2.2 :=
    (twoHoleSmoothRep (N-2) (greenProjection S c) (greenProjection S R) δc).continuous.measurable.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hwv : Measurable fun v : X × P => w v.2.2.2.2 :=
    hw.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have step₄ : (∫⁻ a : X, G (jointTagCoords a)) =
      ∫⁻ v : X × P, ENNReal.ofReal ((jt v.1)^2) *
        (ENNReal.ofReal ((g v.2.2.2.2)^2) * ‖Γ.twoColumnChartEntry hn v‖ₑ ^ 2) ∂(volume.prod ν) := by
    rw [lintegral_prod]
    · apply lintegral_congr
      intro a
      exact (lintegral_const_mul' (ENNReal.ofReal ((jt a)^2))
        (fun y : P => ENNReal.ofReal ((g y.2.2.2)^2) * ‖Γ.twoColumnChartEntry hn (a, y)‖ₑ ^ 2)
        ENNReal.ofReal_ne_top).symm
    · exact ((ENNReal.measurable_ofReal.comp ((hjt.comp measurable_fst).pow_const 2)).mul
        ((ENNReal.measurable_ofReal.comp (hg.pow_const 2)).mul (hent.eNorm.pow_const 2))).aemeasurable
  have dens : Measurable fun v : X × P =>
      ENNReal.ofReal ((jt v.1 * m v.2.2.2.2)^2 * ‖Γ.twoColumnChartEntry hn v‖^2) :=
    ENNReal.measurable_ofReal.comp ((((hjt.comp measurable_fst).mul hm).pow_const 2).mul
      (hent.norm.pow_const 2))
  have step₅ : (∫⁻ v : X × P, ENNReal.ofReal ((jt v.1)^2) *
        (ENNReal.ofReal ((g v.2.2.2.2)^2) * ‖Γ.twoColumnChartEntry hn v‖ₑ ^ 2) ∂(volume.prod ν)) ≤
      ∫⁻ v, ENNReal.ofReal (w v.2.2.2.2) ∂(Γ.twoColumnFieldMeasure hn cut
        (greenProjection S c) (greenProjection S R) δc) := by
    unfold twoColumnFieldMeasure maskedColumnMeasure
    refine le_of_le_of_eq ?_
      (lintegral_withDensity_eq_lintegral_mul _ dens (ENNReal.measurable_ofReal.comp hwv)).symm
    apply lintegral_mono
    intro v
    simp only [Pi.mul_apply, Function.comp_apply]
    have hwq : 0 ≤ w v.2.2.2.2 := hw0 _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have b := bound v.2.2.2.2
    calc (jt v.1)^2 * ((g v.2.2.2.2)^2 * ‖Γ.twoColumnChartEntry hn v‖^2)
        ≤ (jt v.1)^2 * (((m v.2.2.2.2)^2 * w v.2.2.2.2) * ‖Γ.twoColumnChartEntry hn v‖^2) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := step₁
    _ = _ := step₂
    _ = _ := step₃
    _ = _ := step₄
    _ ≤ _ := step₅

end GroundCell

end ThermalCrystals.Ground

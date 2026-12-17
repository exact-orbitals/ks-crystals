import ThermalCrystals.Ground.TwoHoleTailWeightSymbols
import ThermalCrystals.Ground.GenericTwoTagExteriorFieldBudget
import ThermalCrystals.Ground.TwoHoleTailFieldWeight

/-!
# Weighted chart mass of the column is paid by the field-measure moment

The base stage of the 2B (`twoHole_conormal_tail_2B_statement`) induction is paid by moments of the masked column measure
`twoColumnFieldMeasure` (Lemma W, `twoColumn_fieldAmplitude_moments`). This file proves the
change of variables from the 2B chart (displacements `(x, y)` from the two centres) to that
measure:

`∫_{B_r × B_s} ‖g · F(c + x, R + y)‖² ≤ ∫ w d(twoColumnFieldMeasure)` whenever the spectator
symbol satisfies `g² ≤ J² w`, with `J` the exterior mask of the measure, and both tag cutoffs
equal one on the chart balls.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary ColumnEngine GateKinetic Transport
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "X" => ProductChartSpace 6
local notation "P" => ColumnIndex' (N-2)
local notation "ν" => columnMeasure' S (N-2)

/-- The squared `eNorm` of an `L²` element is its squared lintegral. -/
theorem Lp_eNorm_sq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} (u : Lp ℂ 2 μ) :
    ‖u‖ₑ ^ 2 = ∫⁻ y, ‖u y‖ₑ ^ 2 ∂μ := by
  have h := eNorm_sq_curryL2 (f := fun _ : Unit => ⇑u) (x := ()) (Lp.memLp u)
  have e : curryL2 μ (fun _ : Unit => ⇑u) () = u := by
    rw [curryL2_of_memLp (f := fun _ : Unit => ⇑u) (x := ()) (Lp.memLp u)]
    exact Lp.toLp_coeFn u (Lp.memLp u)
  rwa [e] at h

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
  · rw [Lp_eNorm_sq]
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

/-- **Moment bridge.** The weighted chart mass of the column on `B_r × B_s` is bounded by the
moment of `w` under the masked column measure, when `g² ≤ J_δ² w` and both tag cutoffs equal
one on the chart balls. -/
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

/-- Iterated halving: the mask at scale `δ` lies below the mask at scale `δ/2^k`. -/
theorem twoHoleSmoothRep_le_pow (n : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    (q : SectorConfig n) : twoHoleSmoothRep n c R δ q ≤ twoHoleSmoothRep n c R (δ / 2^k) q := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    have e : δ / 2^(k+1) = δ / 2^k / 2 := by rw [pow_succ, div_div]
    rw [e]
    exact twoHoleSmoothRep_le_half n c R (by positivity) q

/-- **Base-stage cap.** For a fine moment scale `δm` and ladder rung `j`,
one constant bounds the chart mass of the gauge-free column under every gate
`J · 𝔐^p 𝔖^q` with `p ≤ 2`, `2q ≤ B`, whose mask scale is `2^k` times the moment mask
scale, on all chart balls inside the ladder core, uniformly in the cell. -/
theorem twoHole_base_mass_cap {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R)
    (depth : ℕ) : ∃ δ₀ > (0:ℝ), ∀ δm, 0 < δm → δm ≤ δ₀ → ∃ a > (0:ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ (B : ℝ) (j : Fin (depth+1)), 0 ≤ B → (j:ℕ) + 4 ≤ depth → ∀ r_obs : ℝ, r_obs < a →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ l (_ : L ≤ l) (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q*l^3) (_ : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
      (k : ℕ) (p q : ℝ), 0 ≤ p → p ≤ 2 → 0 ≤ q → 2*q ≤ B → ∀ r s : ℝ, r ≤ a/2 → s ≤ a/2 →
      let Z := twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)
      let ζ := twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) R)
      ∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) s,
          ‖twoHoleColumnMult (Λ.supercell l hl) (twoHoleMaskRep (M := M) (hl := hl) c R (2^k * fieldLadderRadius δm j) *
            Γ.twoHoleWeightRep η hη c R Z ζ r_obs p q) (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ≤
        ENNReal.ofReal C := by
  obtain ⟨δ₀, h₀, mom⟩ := twoColumn_fieldAmplitude_moments M hne depth
  refine ⟨δ₀, h₀, ?_⟩
  intro δm hδm small
  obtain ⟨a, ha, A, hA, rest⟩ := mom δm hδm small
  refine ⟨a, ha, ?_⟩
  intro η ρ hη hρ B j hB hj r_obs hro
  obtain ⟨L, lad, cap⟩ := rest η hη hρ
  obtain ⟨C, hC, bnd⟩ := cap B j hj r_obs hro
  refine ⟨C.toReal, ENNReal.toReal_nonneg, L, ?_⟩
  intro l large hl Γ hn green k p q hp0 hp2 hq0 hqB r s hr hs Z ζ
  let cut := (lad l large hl).cut j
  have core := (lad l large hl).core j
  let δc := fieldLadderRadius δm j / (l:ℝ)
  have lpos : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  have δc0 : 0 < δc := div_pos (by unfold fieldLadderRadius; positivity) lpos
  let Mf := fun y : Fin (M.q*l^3-2) → Cell => Γ.twoHoleFieldFn η c R Z ζ r_obs y
  let Sf := fun y : Fin (M.q*l^3-2) → Cell => twoHoleCountFn (hl := hl) c R y
  let w := fun q' : SectorConfig (M.q*l^3-2) => Mf (fun i => (q' i).1) ^ 4 * Sf (fun i => (q' i).1) ^ B
  have hMc : Continuous fun q' : SectorConfig (M.q*l^3-2) => Mf (fun i => (q' i).1) := by
    have h : Continuous fun q' : SectorConfig (M.q*l^3-2) =>
        Γ.twoHoleWeightFn η c R Z ζ r_obs 1 0 (fun k => (q' k).1) :=
      (Γ.twoHoleWeightRep η hη c R Z ζ r_obs 1 0).continuous
    simpa only [twoHoleWeightFn, Real.rpow_one, Real.rpow_zero, mul_one] using h
  have hSc : Continuous fun q' : SectorConfig (M.q*l^3-2) => Sf (fun i => (q' i).1) := by
    have h : Continuous fun q' : SectorConfig (M.q*l^3-2) =>
        Γ.twoHoleWeightFn η c R Z ζ r_obs 0 1 (fun k => (q' k).1) :=
      (Γ.twoHoleWeightRep η hη c R Z ζ r_obs 0 1).continuous
    simpa only [twoHoleWeightFn, Real.rpow_one, Real.rpow_zero, one_mul] using h
  have M1 (q' : SectorConfig (M.q*l^3-2)) : 1 ≤ Mf (fun i => (q' i).1) :=
    Γ.one_le_twoHoleFieldFn η c R Z ζ r_obs _
  have S1 (q' : SectorConfig (M.q*l^3-2)) : 1 ≤ Sf (fun i => (q' i).1) :=
    one_le_twoHoleCountMajorant l _ _ _
  have hw : Measurable w :=
    ((hMc.pow 4).mul (hSc.rpow_const fun q' => Or.inl (zero_lt_one.trans_le (S1 q')).ne')).measurable
  have hw0 (q' : SectorConfig (M.q*l^3-2)) : 0 ≤ w q' :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (M1 q')) 4)
      (Real.rpow_nonneg (zero_le_one.trans (S1 q')) B)
  have bound (q' : SectorConfig (M.q*l^3-2)) :
      ((twoHoleMaskRep (M := M) (hl := hl) c R (2^k * fieldLadderRadius δm j) *
          Γ.twoHoleWeightRep η hη c R Z ζ r_obs p q) q')^2 ≤
        (twoHoleSmoothRep (M.q*l^3-2) (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) δc q')^2 * w q' := by
    set mk := twoHoleSmoothRep (M.q*l^3-2) (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) δc q'
    have mask_le : twoHoleMaskRep (M := M) (hl := hl) c R (2^k * fieldLadderRadius δm j) q' ≤ mk := by
      have e : fieldLadderRadius δm j / (l:ℝ) = (2^k * fieldLadderRadius δm j / (l:ℝ)) / 2^k := by
        field_simp
      change twoHoleSmoothRep _ _ _ (2^k * fieldLadderRadius δm j / (l:ℝ)) q' ≤
        twoHoleSmoothRep _ _ _ (fieldLadderRadius δm j / (l:ℝ)) q'
      rw [e]
      exact twoHoleSmoothRep_le_pow _ _ _ (by unfold fieldLadderRadius; positivity) k q'
    have mask0 := twoHoleSmoothRep_nonneg (M.q*l^3-2) (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
      ((2^k * fieldLadderRadius δm j) / (l:ℝ)) q'
    have Mq := M1 q'
    have Sq := S1 q'
    have wt : (Γ.twoHoleWeightRep η hη c R Z ζ r_obs p q q')^2 ≤ w q' := by
      change (Mf (fun i => (q' i).1) ^ p * Sf (fun i => (q' i).1) ^ q)^2 ≤ _
      have m0 : 0 ≤ Mf (fun i => (q' i).1) := zero_le_one.trans Mq
      have s0 : 0 ≤ Sf (fun i => (q' i).1) := zero_le_one.trans Sq
      rw [mul_pow, ← Real.rpow_natCast (_ ^ p), ← Real.rpow_mul m0, ← Real.rpow_natCast (_ ^ q),
        ← Real.rpow_mul s0]
      apply mul_le_mul _ _ (Real.rpow_nonneg s0 _) (by positivity)
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le Mq (by push_cast; linarith)
      · exact Real.rpow_le_rpow_of_exponent_le Sq (by push_cast; linarith)
    change (twoHoleMaskRep (M := M) (hl := hl) c R (2^k * fieldLadderRadius δm j) q' *
        Γ.twoHoleWeightRep η hη c R Z ζ r_obs p q q')^2 ≤ _
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ mask0 mask_le 2) wt (sq_nonneg _) (sq_nonneg _)
  have br := twoHole_chart_mass_le_fieldMeasure Γ hn cut c R core.1 core.2 hr hs δc _ w hw hw0 bound
  refine br.trans (le_of_eq_of_le ?_ ((bnd l large hl Γ hn green).trans (ENNReal.ofReal_toReal hC.ne).symm.le))
  apply lintegral_congr
  intro v
  change ENNReal.ofReal (Mf _ ^ 4 * Sf _ ^ B) = _
  rw [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans (M1 _)) 4), ENNReal.ofReal_pow
    (zero_le_one.trans (M1 _)), ← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (S1 _)) hB]
  rfl

end GroundCell

end ThermalCrystals.Ground

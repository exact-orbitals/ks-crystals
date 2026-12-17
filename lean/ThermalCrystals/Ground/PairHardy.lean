import ThermalCrystals.Ground.TwoTagCount
import ThermalCrystals.GreenSmearing
import ThermalCrystals.SharedWardPairHardyDomain
import ThermalCrystals.SharedCountCalibratedPoleCore

/-!
# Pair Hardy at fixed volume

The tag–spectator inverse-square pole is integrable against the density of the tagged column of
a ground ensemble, at fixed supercell size and with no constant:

  `∫⁻ z, ∫⁻ p, Σ_k torusInvSq S ρ (z - y_k) ‖F(z) p‖² < ⊤`  (`pair_hardy`).

`torusInvSq S ρ` is the lattice periodization of `1_{|w| < ρ} / |w|²`; `ρ > 0` is arbitrary.

* `GroundCell.lintegral_column_tagJoin`, `GroundCell.lintegral_column_spectators`: the column
  law for functions of the tag and the spectators,
  `∫⁻ z, ∫⁻ p, g z p.2.2 ‖F(z) p‖² = N ∫⁻ g(x_tag, spectators) dP_Γ`. They extend
  `GroundCell.lintegral_column`, whose weight depends on the tag only.
* Route of `pair_hardy`. Every lattice image of `z - y` with norm below a chart radius `δ` is
  the difference of the positions of `z` and `y` in one chart of a fixed finite cover
  (`short_lift_chart`). Longer images contribute at most `1/δ²` each, and only a fixed finite
  number of tiles meet the ball of radius `ρ` (`greenPeriodize_ball`). So the pole is bounded
  by finitely many chart pair poles plus a constant (`abs_greenPeriodize_le`). The column law
  moves the bound to the configuration law; on each level the chart pair pole is integrable by
  the library's two-particle Hardy bound `SharedWard.pair_hardy_domain` (the levels are in
  `H²`, hence in `H¹`), and only finitely many levels carry weight.
* The bound holds for every kernel dominated by `C (1 + 1/|w|²)` on the ball of radius `ρ`
  (`pair_hardy_of_abs_le`).
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology Function
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private greenTileRep greenTileRep_measurable greenTileRep_mem greenPeriodize_finset from
  ThermalCrystals.GreenSmearing
open private hardyChartPosition_lift from ThermalCrystals.GibbsPairsHardy
open private eNorm_sq_columnFun from ThermalCrystals.Ground.TaggedColumn

variable {Λ : Lattice}

/-! ## The periodized pole -/

/-- The periodized inverse-square pole of radius `ρ`. -/
def torusInvSq (S : Lattice) (ρ : ℝ) (θ : Cell) : ℝ :=
  greenPeriodize S (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) θ

/-- The tile representatives of a cell point project back to it. -/
private theorem lift_greenTileRep (S : Lattice) (j : Fin 3 → ℤ) (θ : Cell) :
    S.lift id (greenTileRep S j θ) = θ := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
  change toCell (toCoord S (fromCoord S (e θ).val)) = θ
  rw [toCoord_fromCoord]
  exact (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm.trans (e.symm_apply_apply θ)

private theorem lift_id_sub (S : Lattice) (x y : Phys) :
    S.lift id (x - y) = S.lift id x - S.lift id y := by
  funext i
  simp only [Lattice.lift, id, Pi.sub_apply]
  rw [← AddCircle.coe_sub]
  congr 1
  simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]

/-- One finite set of tiles serves every kernel that vanishes outside the open ball of
radius `ρ`. -/
private theorem greenPeriodize_ball (S : Lattice) (ρ : ℝ) :
    ∃ K : Finset (Fin 3 → ℤ), ∀ f : Phys → ℝ, (∀ w, ρ ≤ ‖w‖ → f w = 0) →
      ∀ θ, greenPeriodize S f θ = ∑ j ∈ K, f (greenTileRep S j θ) := by
  classical
  let h : Phys → ℝ := fun w => if ‖w‖ < ρ then 1 else 0
  have hh : HasCompactSupport h := HasCompactSupport.intro (isCompact_closedBall (0 : Phys) ρ)
    (fun w hw => ite_eq_right fun hlt => hw (mem_closedBall_zero_iff.mpr hlt.le))
  obtain ⟨K, hK, -⟩ := greenPeriodize_finset S hh
  refine ⟨K, fun f hf θ => tsum_eq_sum fun j hj => ?_⟩
  by_contra hne
  have hlt : ‖greenTileRep S j θ‖ < ρ := lt_of_not_ge fun hge => hne (hf _ hge)
  have hsupp : greenTileRep S j θ ∈ Function.support h := by simp [h, hlt]
  obtain ⟨k, hk, hmem⟩ := mem_iUnion₂.mp (hK hsupp)
  exact (pairwiseDisjoint_cellImage S (show j ≠ k by rintro rfl; exact hj hk)).le_bot
    ⟨greenTileRep_mem S j θ, hmem⟩

/-- The periodization of a measurable kernel that vanishes outside a ball is measurable. -/
theorem measurable_greenPeriodize_of_ball (S : Lattice) {f : Phys → ℝ} (hf : Measurable f)
    {ρ : ℝ} (h0 : ∀ w, ρ ≤ ‖w‖ → f w = 0) : Measurable (greenPeriodize S f) := by
  obtain ⟨K, hK⟩ := greenPeriodize_ball S ρ
  rw [show greenPeriodize S f = fun θ => ∑ j ∈ K, f (greenTileRep S j θ) from
    funext (hK f h0)]
  exact Finset.measurable_fun_sum _ fun j _ => hf.comp (greenTileRep_measurable S j)

/-- The periodized inverse-square pole is measurable. -/
theorem measurable_torusInvSq (S : Lattice) (ρ : ℝ) : Measurable (torusInvSq S ρ) :=
  measurable_greenPeriodize_of_ball S
    (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      (measurable_const.div (measurable_norm.pow_const 2)) measurable_const)
    (fun _ hw => ite_eq_right (not_lt.mpr hw))

/-- The periodized inverse-square pole is nonnegative. -/
theorem torusInvSq_nonneg (S : Lattice) (ρ : ℝ) (θ : Cell) : 0 ≤ torusInvSq S ρ θ := by
  unfold torusInvSq greenPeriodize
  exact tsum_nonneg fun j => by dsimp only; split_ifs <;> positivity

/-! ## Charts -/

/-- A finite chart cover of the supercell at a scale `δ`: every cell point has its standard
chart position within `δ` of a centre `a ∈ A`, and the ball of radius `4δ` about every centre
lies in one fundamental chart. -/
private theorem pairChart_cover (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (A : Finset Phys) (b : Phys → Fin 3 → ℝ),
      (∀ θ : Cell, ∃ a ∈ A, hardyChartPosition (Λ.supercell l hl) 0 θ ∈ ball a δ) ∧
      ∀ a, ball a (4 * δ) ⊆ hardyChartRegion (Λ.supercell l hl) (b a) := by
  obtain ⟨ρ₀, hρ₀, hch⟩ := supercell_chart_radius Λ
  choose b hb using hch l hl
  set S := Λ.supercell l hl
  let Q : Set Phys := fromCoord S '' Set.pi univ (fun _ => Icc (0 : ℝ) 1)
  have hQ : IsCompact Q :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (continuous_fromCoord S)
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact hQ (show 0 < ρ₀ / 4 by positivity)
  refine ⟨ρ₀ / 4, by positivity, ht.toFinset, b, fun θ => ?_, fun a => ?_⟩
  · have hmem : hardyChartPosition S 0 θ ∈ Q := by
      obtain ⟨x, hx, hxe⟩ := hardyChartPosition_mem S 0 θ
      refine ⟨x, fun i _ => ?_, hxe⟩
      have hi : x i ∈ Ioc ((0 : Fin 3 → ℝ) i) ((0 : Fin 3 → ℝ) i + 1) := hx i
      simp only [Pi.zero_apply, zero_add] at hi
      exact Ioc_subset_Icc_self hi
    obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp (hcov hmem)
    exact ⟨a, ht.mem_toFinset.mpr ha, h⟩
  · rw [show 4 * (ρ₀ / 4) = ρ₀ by ring]
    exact hb a

/-- A short lattice image `w` of `z - y` is, up to sign, the difference of the chart positions
of `z` and `y` in one chart of the cover, and both positions lie within `2δ` of its centre. -/
private theorem short_lift_chart (S : Lattice) {δ : ℝ} {A : Finset Phys} {b : Phys → Fin 3 → ℝ}
    (hcov : ∀ θ : Cell, ∃ a ∈ A, hardyChartPosition S 0 θ ∈ ball a δ)
    (hreg : ∀ a, ball a (4 * δ) ⊆ hardyChartRegion S (b a))
    {z y : Cell} {w : Phys} (hw : S.lift id w = z - y) (hδ : ‖w‖ < δ) :
    ∃ a ∈ A, hardyChartPosition S (b a) z ∈ ball a (2 * δ) ∧
      hardyChartPosition S (b a) y ∈ ball a (2 * δ) ∧
      ‖hardyChartPosition S (b a) y - hardyChartPosition S (b a) z‖ = ‖w‖ := by
  obtain ⟨a, ha, hx⟩ := hcov z
  set x := hardyChartPosition S 0 z
  have hδ0 : 0 < δ := (norm_nonneg w).trans_lt hδ
  have hxz : S.lift id x = z := lift_hardyChartPosition S 0 z
  have hx2 : x ∈ ball a (2 * δ) := ball_subset_ball (by linarith) hx
  have hPz : hardyChartPosition S (b a) z = x := by
    rw [← hxz]
    exact hardyChartPosition_lift S (b a) (hreg a (ball_subset_ball (by linarith) hx))
  have hxw : x - w ∈ ball a (2 * δ) := by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - w - a‖ = ‖(x - a) - w‖ := by congr 1; abel
      _ ≤ ‖x - a‖ + ‖w‖ := norm_sub_le _ _
      _ < 2 * δ := by linarith
  have hyl : S.lift id (x - w) = y := by
    rw [lift_id_sub, hxz, hw]
    abel
  have hPy : hardyChartPosition S (b a) y = x - w := by
    rw [← hyl]
    exact hardyChartPosition_lift S (b a) (hreg a (ball_subset_ball (by linarith) hxw))
  refine ⟨a, ha, by rw [hPz]; exact hx2, by rw [hPy]; exact hxw, ?_⟩
  rw [hPy, hPz, sub_sub_cancel_left, norm_neg]

open Classical in
/-- The chart pair pole `1/|P y - P z|²` when the chart positions `P z`, `P y` both lie in `U`,
and `0` otherwise. -/
private def chartPole (S : Lattice) (b : Fin 3 → ℝ) (U : Set Phys) (z y : Cell) : ℝ≥0∞ :=
  if hardyChartPosition S b z ∈ U ∧ hardyChartPosition S b y ∈ U then
    ENNReal.ofReal (‖hardyChartPosition S b y - hardyChartPosition S b z‖ ^ 2)⁻¹ else 0

private theorem measurable_chartPole (S : Lattice) (b : Fin 3 → ℝ) {U : Set Phys}
    (hU : MeasurableSet U) {α : Type*} [MeasurableSpace α] {z y : α → Cell} (hz : Measurable z)
    (hy : Measurable y) : Measurable fun x => chartPole S b U (z x) (y x) := by
  classical
  have hP : Measurable (hardyChartPosition S b) :=
    (measurePreserving_hardyChartPosition S b).measurable
  unfold chartPole
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (hU.preimage (hP.comp hz)).inter (hU.preimage (hP.comp hy))
  · exact ((((hP.comp hy).sub (hP.comp hz)).norm.pow_const 2).inv).ennreal_ofReal

/-- A kernel dominated by `C (1 + 1/|w|²)` on the ball of radius `ρ` and by `0` outside it
vanishes outside the ball. -/
private theorem vanish_of_dominated {f : Phys → ℝ} {ρ C : ℝ}
    (hf : ∀ w, |f w| ≤ if ‖w‖ < ρ then C * (1 + 1 / ‖w‖ ^ 2) else 0) :
    ∀ w, ρ ≤ ‖w‖ → f w = 0 := fun w hw =>
  abs_eq_zero.mp (le_antisymm ((hf w).trans (by rw [ite_eq_right (not_lt.mpr hw)]))
    (abs_nonneg _))

/-- **Pointwise pole bound.** The periodization of a kernel dominated by `C (1 + 1/|w|²)` on
the ball of radius `ρ` is at most `#K · C` times a constant plus the chart pair poles of the
cover. -/
private theorem abs_greenPeriodize_le (S : Lattice) {δ ρ C : ℝ} (hδ : 0 < δ)
    {K : Finset (Fin 3 → ℤ)}
    (hK : ∀ f : Phys → ℝ, (∀ w, ρ ≤ ‖w‖ → f w = 0) →
      ∀ θ, greenPeriodize S f θ = ∑ j ∈ K, f (greenTileRep S j θ))
    {A : Finset Phys} {b : Phys → Fin 3 → ℝ}
    (hcov : ∀ θ : Cell, ∃ a ∈ A, hardyChartPosition S 0 θ ∈ ball a δ)
    (hreg : ∀ a, ball a (4 * δ) ⊆ hardyChartRegion S (b a))
    {f : Phys → ℝ} (hf : ∀ w, |f w| ≤ if ‖w‖ < ρ then C * (1 + 1 / ‖w‖ ^ 2) else 0)
    (z y : Cell) :
    ENNReal.ofReal |greenPeriodize S f (z - y)| ≤
      K.card * (ENNReal.ofReal C * (ENNReal.ofReal (1 + 1 / δ ^ 2) +
        ∑ a ∈ A, chartPole S (b a) (ball a (2 * δ)) z y)) := by
  set B := ENNReal.ofReal C * (ENNReal.ofReal (1 + 1 / δ ^ 2) +
    ∑ a ∈ A, chartPole S (b a) (ball a (2 * δ)) z y)
  have hf0 := vanish_of_dominated hf
  have hterm (j : Fin 3 → ℤ) : ENNReal.ofReal |f (greenTileRep S j (z - y))| ≤ B := by
    set w := greenTileRep S j (z - y)
    have hw : S.lift id w = z - y := lift_greenTileRep S j (z - y)
    by_cases hρ : ‖w‖ < ρ
    · have h1 := hf w
      rw [ite_eq_left hρ] at h1
      have hX : 0 ≤ 1 + 1 / ‖w‖ ^ 2 := by positivity
      have key : ENNReal.ofReal (1 + 1 / ‖w‖ ^ 2) ≤ ENNReal.ofReal (1 + 1 / δ ^ 2) +
          ∑ a ∈ A, chartPole S (b a) (ball a (2 * δ)) z y := by
        by_cases hδw : ‖w‖ < δ
        · obtain ⟨a, ha, h1, h2, h3⟩ := short_lift_chart S hcov hreg hw hδw
          have hpole : ENNReal.ofReal (1 / ‖w‖ ^ 2) = chartPole S (b a) (ball a (2 * δ)) z y := by
            unfold chartPole
            rw [ite_eq_left ⟨h1, h2⟩, h3, one_div]
          rw [ENNReal.ofReal_add zero_le_one (by positivity)]
          refine add_le_add (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))) ?_
          rw [hpole]
          exact Finset.single_le_sum (f := fun a => chartPole S (b a) (ball a (2 * δ)) z y)
            (fun _ _ => zero_le) ha
        · have hle : 1 / ‖w‖ ^ 2 ≤ 1 / δ ^ 2 :=
            one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_left₀ hδ.le (not_lt.mp hδw) 2)
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans le_self_add
      calc ENNReal.ofReal |f w| ≤ ENNReal.ofReal (C * (1 + 1 / ‖w‖ ^ 2)) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal C * ENNReal.ofReal (1 + 1 / ‖w‖ ^ 2) := ENNReal.ofReal_mul' hX
        _ ≤ B := mul_le_mul_right key _
    · rw [hf0 w (not_lt.mp hρ), abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  rw [hK f hf0]
  calc ENNReal.ofReal |∑ j ∈ K, f (greenTileRep S j (z - y))|
      ≤ ENNReal.ofReal (∑ j ∈ K, |f (greenTileRep S j (z - y))|) :=
        ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j ∈ K, ENNReal.ofReal |f (greenTileRep S j (z - y))| :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ ∑ _j ∈ K, B := Finset.sum_le_sum fun j _ => hterm j
    _ = K.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The column law for functions of the tag and the spectators -/

/-- The inverse of `tagJoin`: the tag slot and the spectator slots. -/
theorem tagJoin_symm_apply {N n : ℕ} (hN : N = n + 1) (c : Fin N → Cell × Fin 2) :
    (tagJoin hN).symm c = (c (tagSlot hN), fun k => c (Fin.cast hN.symm k.succ)) := by
  subst hN
  apply (tagJoin rfl).injective
  rw [MeasurableEquiv.apply_symm_apply]
  funext i
  rw [tagJoin_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [tagSlot]
  · simp

section ColumnLaw

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- For almost every tag position the column is represented by its entry function. -/
theorem GroundCell.ae_column_eq_columnFun (E : GroundCell M l hl) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl),
      ⇑(E.column z) =ᵐ[columnMeasure (Λ.supercell l hl) (spectators M l)] E.columnFun z := by
  filter_upwards [ae_memLp_slice E.columnFun_stronglyMeasurable
    (by rw [E.lintegral_columnFun_total]; exact ENNReal.natCast_lt_top _)] with z hz
  exact coeFn_curryL2 hz

private theorem inner_columnFun_tagJoin (E : GroundCell M l hl)
    {g : (Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞} (hg : Measurable g)
    (z : Cell) :
    ∫⁻ p, g ((z, p.2.1), p.2.2) * ‖E.columnFun z p‖ₑ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) =
      ∑' k, ENNReal.ofReal (E.weight k) * (M.q * l ^ 3 : ℕ) *
        ∫⁻ s : Fin 2 × (Fin (spectators M l) → Cell × Fin 2),
          g ((z, s.1), s.2) * ‖E.cell.ψ k (tagJoin (particles_succ M hl) ((z, s.1), s.2))‖ₑ ^ 2
          ∂(Measure.count.prod (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))) := by
  have hm : Measurable fun p : ColumnIndex (spectators M l) =>
      g ((z, p.2.1), p.2.2) * ‖E.columnFun z p‖ₑ ^ 2 :=
    (hg.comp ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))).mul
      ((E.columnFun_stronglyMeasurable.measurable.comp measurable_prodMk_left).eNorm.pow_const 2)
  rw [lintegral_prod _ hm.aemeasurable, lintegral_count]
  refine tsum_congr fun k => ?_
  have hk : Measurable fun s : Fin 2 × (Fin (spectators M l) → Cell × Fin 2) =>
      g ((z, s.1), s.2) * ‖E.cell.ψ k (tagJoin (particles_succ M hl) ((z, s.1), s.2))‖ₑ ^ 2 :=
    (hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
      ((((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.eNorm.pow_const 2).comp
        (tagJoin (particles_succ M hl)).measurable).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  rw [← lintegral_const_mul _ hk]
  refine lintegral_congr fun s => ?_
  rw [eNorm_sq_columnFun]
  ring

private theorem lintegral_level_tagJoin (E : GroundCell M l hl)
    {g : (Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞} (hg : Measurable g)
    (k : ℕ) :
    ∫⁻ z, ∫⁻ s : Fin 2 × (Fin (spectators M l) → Cell × Fin 2),
        g ((z, s.1), s.2) * ‖E.cell.ψ k (tagJoin (particles_succ M hl) ((z, s.1), s.2))‖ₑ ^ 2
        ∂(Measure.count.prod (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)))
        ∂cellMeasure (Λ.supercell l hl) =
      ∫⁻ c, g ((tagJoin (particles_succ M hl)).symm c) * ‖E.cell.ψ k c‖ₑ ^ 2
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) := by
  let Φ : (Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞ :=
    fun w => g w * ‖E.cell.ψ k (tagJoin (particles_succ M hl) w)‖ₑ ^ 2
  have hΦ : Measurable Φ :=
    hg.mul (((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.eNorm.pow_const 2).comp
      (tagJoin (particles_succ M hl)).measurable)
  have h1 : ∫⁻ c, g ((tagJoin (particles_succ M hl)).symm c) * ‖E.cell.ψ k c‖ₑ ^ 2
      ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3) =
      ∫⁻ w, Φ w ∂((cellMeasure (Λ.supercell l hl)).prod Measure.count).prod
        (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
    rw [← (measurePreserving_tagJoin (Λ.supercell l hl) (particles_succ M hl)).lintegral_comp_emb
      (tagJoin (particles_succ M hl)).measurableEmbedding]
    simp only [MeasurableEquiv.symm_apply_apply, Φ]
  have h2 : ∫⁻ w, Φ w ∂((cellMeasure (Λ.supercell l hl)).prod Measure.count).prod
        (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) =
      ∫⁻ v, Φ (MeasurableEquiv.prodAssoc.symm v)
        ∂(cellMeasure (Λ.supercell l hl)).prod
          (Measure.count.prod (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))) := by
    rw [← (measurePreserving_prodAssoc (cellMeasure (Λ.supercell l hl)) Measure.count
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))).lintegral_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding]
    simp only [MeasurableEquiv.symm_apply_apply]
  rw [h1, h2, lintegral_prod (fun v => Φ (MeasurableEquiv.prodAssoc.symm v))
    (hΦ.comp MeasurableEquiv.prodAssoc.symm.measurable).aemeasurable]
  exact lintegral_congr fun z => lintegral_congr fun s => rfl

/-- **Column law for functions of the tag and the spectators**, on the entry function:
`∫⁻ z, ∫⁻ p, g((z, σ), q) ‖columnFun z p‖² = N ∫⁻ g((tagJoin hN).symm c) dP_Γ`. -/
theorem GroundCell.lintegral_columnFun_tagJoin (E : GroundCell M l hl)
    {g : (Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, ∫⁻ p, g ((z, p.2.1), p.2.2) * ‖E.columnFun z p‖ₑ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) =
      (M.q * l ^ 3 : ℕ) * ∫⁻ c, g ((tagJoin (particles_succ M hl)).symm c) ∂E.configurationLaw := by
  set hN := particles_succ M hl
  have hI (k : ℕ) : Measurable fun z : Cell =>
      ∫⁻ s : Fin 2 × (Fin (spectators M l) → Cell × Fin 2),
        g ((z, s.1), s.2) * ‖E.cell.ψ k (tagJoin hN ((z, s.1), s.2))‖ₑ ^ 2
        ∂(Measure.count.prod (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))) := by
    have hΦ : Measurable fun w : (Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2) =>
        g w * ‖E.cell.ψ k (tagJoin hN w)‖ₑ ^ 2 :=
      hg.mul (((Lp.stronglyMeasurable (E.cell.ψ k)).measurable.eNorm.pow_const 2).comp
        (tagJoin hN).measurable)
    exact (hΦ.comp MeasurableEquiv.prodAssoc.symm.measurable).lintegral_prod_right'
  simp_rw [inner_columnFun_tagJoin E hg]
  rw [lintegral_tsum (fun k => ((hI k).const_mul _).aemeasurable)]
  simp_rw [lintegral_const_mul _ (hI _), lintegral_level_tagJoin E hg]
  rw [E.lintegral_configurationLaw (G := fun c => g ((tagJoin hN).symm c))
    (hg.comp (tagJoin hN).symm.measurable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hc (c : Fin (M.q * l ^ 3) → Cell × Fin 2) :
      ENNReal.ofReal (‖E.cell.ψ k c‖ ^ 2) * g ((tagJoin hN).symm c) =
        g ((tagJoin hN).symm c) * ‖E.cell.ψ k c‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]
  rw [lintegral_congr hc]
  ring

/-- **Column law for functions of the tag and the spectators.** For jointly measurable
`g ≥ 0` on (tag position, tag spin) and spectators,
`∫⁻ z, ∫⁻ p, g((z, σ), q) ‖F(z) p‖² = N ∫⁻ g((tagJoin hN).symm c) dP_Γ`. -/
theorem GroundCell.lintegral_column_tagJoin (E : GroundCell M l hl)
    {g : (Cell × Fin 2) × (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, ∫⁻ p, g ((z, p.2.1), p.2.2) * ‖E.column z p‖ₑ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) =
      (M.q * l ^ 3 : ℕ) * ∫⁻ c, g ((tagJoin (particles_succ M hl)).symm c) ∂E.configurationLaw := by
  rw [← E.lintegral_columnFun_tagJoin hg]
  refine lintegral_congr_ae ?_
  filter_upwards [E.ae_column_eq_columnFun] with z hz
  refine lintegral_congr_ae ?_
  filter_upwards [hz] with p hp
  rw [hp]

/-- The column law on the entry function, for a weight of the tag position and the
spectators. -/
theorem GroundCell.lintegral_columnFun_spectators (E : GroundCell M l hl)
    {g : Cell → (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞} (hg : Measurable (uncurry g)) :
    ∫⁻ z, ∫⁻ p, g z p.2.2 * ‖E.columnFun z p‖ₑ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) =
      (M.q * l ^ 3 : ℕ) * ∫⁻ c, g (c (tagSlot (particles_succ M hl))).1
        (fun k => c (Fin.cast (particles_succ M hl).symm k.succ)) ∂E.configurationLaw := by
  have h := E.lintegral_columnFun_tagJoin (g := fun w => g w.1.1 w.2)
    (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  simp only [tagJoin_symm_apply] at h
  exact h

/-- **Column law for functions of the tag and the spectators.** For jointly measurable `g ≥ 0`,
`∫⁻ z, ∫⁻ p, g z q ‖F(z) p‖² = N ∫⁻ g(x_tag, spectators) dP_Γ`, where `q = p.2.2` is the
spectator configuration of the column index and the spectators of an `N`-electron
configuration `c` are its slots other than `tagSlot`, in order. -/
theorem GroundCell.lintegral_column_spectators (E : GroundCell M l hl)
    {g : Cell → (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞} (hg : Measurable (uncurry g)) :
    ∫⁻ z, ∫⁻ p, g z p.2.2 * ‖E.column z p‖ₑ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) =
      (M.q * l ^ 3 : ℕ) * ∫⁻ c, g (c (tagSlot (particles_succ M hl))).1
        (fun k => c (Fin.cast (particles_succ M hl).symm k.succ)) ∂E.configurationLaw := by
  have h := E.lintegral_column_tagJoin (g := fun w => g w.1.1 w.2)
    (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  simp only [tagJoin_symm_apply] at h
  exact h

end ColumnLaw

/-! ## Per-level Hardy step and the majorant -/

/-- The chart pair pole between two distinct electrons is integrable against `|u|²` for every
`H¹` sector vector: `SharedWard.pair_hardy_domain`. -/
private theorem level_chartPole_lt_top {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ) {a : Phys}
    {δ : ℝ} (hδ : 0 < δ) (hreg : ball a (4 * δ) ⊆ hardyChartRegion S b)
    (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) {i j : Fin N} (hij : j ≠ i) :
    ∫⁻ c, ENNReal.ofReal (‖u c‖ ^ 2) * chartPole S b (ball a (2 * δ)) (c i).1 (c j).1
      ∂fermionConfigMeasure S N < ⊤ := by
  classical
  let χ : ContDiffBump a := ⟨2 * δ, 3 * δ, by positivity, by linarith⟩
  have hχD : tsupport χ ⊆ hardyChartRegion S b := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by show 3 * δ < 4 * δ; linarith)).trans hreg
  have hUD : ball a (2 * δ) ⊆ hardyChartRegion S b :=
    (ball_subset_ball (by linarith)).trans hreg
  have hone : ∀ y ∈ ball a (2 * δ), χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have h := SharedWard.pair_hardy_domain S b measurableSet_ball hUD χ.contDiff
    χ.hasCompactSupport hχD hone u hu i j hij
  set P := fun q : Fin N → Cell × Fin 2 => fun k => hardyChartPosition S b (q k).1
  set W := {q : Fin N → Cell × Fin 2 | P q i ∈ ball a (2 * δ) ∧ P q j ∈ ball a (2 * δ)}
  rw [memLp_two_iff_lintegral h.aestronglyMeasurable] at h
  refine lt_of_le_of_lt (lintegral_mono fun c => ?_) h
  unfold chartPole
  split_ifs with hW
  · have hcW : c ∈ W := hW
    rw [indicator_of_mem hcW, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs, mul_pow, inv_pow, ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)), mul_comm]
  · rw [mul_zero]
    exact zero_le

/-- The chart pair pole between two distinct electrons has finite expectation under the ground
law. -/
private theorem law_chartPole_lt_top {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) {b : Fin 3 → ℝ} {a : Phys} {δ : ℝ} (hδ : 0 < δ)
    (hreg : ball a (4 * δ) ⊆ hardyChartRegion (Λ.supercell l hl) b)
    {i j : Fin (M.q * l ^ 3)} (hij : j ≠ i) :
    ∫⁻ c, chartPole (Λ.supercell l hl) b (ball a (2 * δ)) (c i).1 (c j).1
      ∂E.configurationLaw < ⊤ := by
  rw [E.lintegral_configurationLaw
    (G := fun c => chartPole (Λ.supercell l hl) b (ball a (2 * δ)) (c i).1 (c j).1)
    (measurable_chartPole _ b measurableSet_ball
      (measurable_fst.comp (measurable_pi_apply i)) (measurable_fst.comp (measurable_pi_apply j)))]
  exact E.tsum_weight_lt_top fun m =>
    level_chartPole_lt_top _ b hδ hreg (E.cell.ψ m) (E.cell.graph m).memH1 hij

/-- A measurable majorant of the pair weight in the tag position and the spectators whose
image under the column law is finite. -/
private theorem pair_majorant {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) {f : Phys → ℝ} {ρ C : ℝ}
    (hf : ∀ w, |f w| ≤ if ‖w‖ < ρ then C * (1 + 1 / ‖w‖ ^ 2) else 0) :
    ∃ g : Cell → (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞, Measurable (uncurry g) ∧
      (∀ z q, ENNReal.ofReal (∑ k, |greenPeriodize (Λ.supercell l hl) f (z - (q k).1)|) ≤
        g z q) ∧
      ∫⁻ c, g (c (tagSlot (particles_succ M hl))).1
        (fun k => c (Fin.cast (particles_succ M hl).symm k.succ)) ∂E.configurationLaw < ⊤ := by
  set S := Λ.supercell l hl
  set hN := particles_succ M hl
  obtain ⟨δ, hδ, A, b, hcov, hreg⟩ := pairChart_cover Λ l hl
  obtain ⟨K, hK⟩ := greenPeriodize_ball S ρ
  set D := ENNReal.ofReal (1 + 1 / δ ^ 2)
  let g : Cell → (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞ := fun z q =>
    ∑ k, (K.card : ℝ≥0∞) * (ENNReal.ofReal C * (D +
      ∑ a ∈ A, chartPole S (b a) (ball a (2 * δ)) z (q k).1))
  refine ⟨g, ?_, fun z q => ?_, ?_⟩
  · refine Finset.measurable_fun_sum _ fun k _ => ?_
    refine ((Measurable.const_add ?_ D).const_mul _).const_mul _
    exact Finset.measurable_fun_sum _ fun a _ => measurable_chartPole S (b a) measurableSet_ball
      measurable_fst (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd))
  · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    exact Finset.sum_le_sum fun k _ => abs_greenPeriodize_le S hδ hK hcov hreg hf z (q k).1
  · have hj (k : Fin (spectators M l)) : Fin.cast hN.symm k.succ ≠ tagSlot hN := fun h =>
      Fin.succ_ne_zero k (Fin.cast_injective _ h)
    have hmeasP (a : Phys) (k : Fin (spectators M l)) :
        Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
          chartPole S (b a) (ball a (2 * δ)) (c (tagSlot hN)).1 (c (Fin.cast hN.symm k.succ)).1 :=
      measurable_chartPole S (b a) measurableSet_ball
        (measurable_fst.comp (measurable_pi_apply _)) (measurable_fst.comp (measurable_pi_apply _))
    have hmeasA (k : Fin (spectators M l)) :
        Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
          ∑ a ∈ A, chartPole S (b a) (ball a (2 * δ)) (c (tagSlot hN)).1
            (c (Fin.cast hN.symm k.succ)).1 :=
      Finset.measurable_fun_sum _ fun a _ => hmeasP a k
    have hC : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hKc : (K.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp only [g]
    rw [lintegral_finsetSum _ fun k _ => (((hmeasA k).const_add D).const_mul _).const_mul _]
    refine ENNReal.sum_lt_top.mpr fun k _ => ?_
    rw [lintegral_const_mul' _ _ hKc, lintegral_const_mul' _ _ hC,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun a _ => hmeasP a k]
    refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.sum_lt_top.mpr fun a _ => ?_⟩))
    exact law_chartPole_lt_top E hδ (hreg a) (hj k)

/-! ## Pair Hardy -/

/-- **Pair Hardy for a dominated kernel.** If `|f w| ≤ C (1 + 1/|w|²)` for `|w| < ρ` and
`f w = 0` otherwise, the periodized pair weight `Σ_k |f̃(z - y_k)|` is integrable against the
column density, at fixed volume. -/
theorem pair_hardy_of_abs_le {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    {f : Phys → ℝ} {ρ C : ℝ}
    (hf : ∀ w, |f w| ≤ if ‖w‖ < ρ then C * (1 + 1 / ‖w‖ ^ 2) else 0) :
    ∫⁻ z, ∫⁻ p, ENNReal.ofReal (∑ k, |greenPeriodize (Λ.supercell l hl) f (z - (p.2.2 k).1)|) *
        ‖E.column z p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) < ⊤ := by
  obtain ⟨g, hg, hle, hfin⟩ := pair_majorant E hf
  calc _ ≤ ∫⁻ z, ∫⁻ p, g z p.2.2 * ‖E.column z p‖ₑ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) :=
        lintegral_mono fun z => lintegral_mono fun p => mul_le_mul_left (hle z p.2.2) _
    _ = _ := E.lintegral_column_spectators hg
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hfin

private theorem invSq_dominated (ρ : ℝ) (w : Phys) :
    |(if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0 : ℝ)| ≤
      if ‖w‖ < ρ then (1 : ℝ) * (1 + 1 / ‖w‖ ^ 2) else 0 := by
  split_ifs
  · rw [abs_of_nonneg (by positivity), one_mul]
    linarith
  · simp

/-- **Pair Hardy at fixed volume**: the
tag–spectator inverse-square pole is integrable against the column density. -/
theorem pair_hardy {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (ρ : ℝ) :
    0 < ρ →
    let S := Λ.supercell l hl
    ∫⁻ z, ∫⁻ p, ENNReal.ofReal (∑ k, torusInvSq S ρ (z - (p.2.2 k).1)) * ‖E.column z p‖ₑ ^ 2
      ∂columnMeasure S (spectators M l) ∂cellMeasure S < ⊤ := by
  intro _ S
  refine lt_of_le_of_lt (lintegral_mono fun z => lintegral_mono fun p => ?_)
    (pair_hardy_of_abs_le E (invSq_dominated ρ))
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Finset.sum_le_sum fun k _ => le_abs_self _)) _

end ThermalCrystals.Ground

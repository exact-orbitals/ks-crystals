import ThermalCrystals.Ground.TagSmear
import ThermalCrystals.Ground.PairHardy
import ThermalCrystals.PhysicalSpectatorOneBodyHardy

/-!
# The tag force density

* `GroundCell.forceForm E z w v = ∫ (w·∇ₓU)(z; q) ‖v p‖² dp`, `GroundCell.forceDensity E w z`
  (the force form of the tagged column `F(z)`) and `GroundCell.forceBound E z`
  `= ∫⁻ ‖∇ₓU(z; q)‖ ‖F(z) p‖² dp`, on the canonical Green representative.
* `GroundCell.tagForce_law_invSq_lt_top`: Hardy with a
  fixed pole at fixed volume. The periodized inverse-square pole about any cell point `y`
  (a nucleus, for the force) has finite expectation under the ground law.
* Corollaries for the momentum balance: `GroundCell.forceForm_smul`, `GroundCell.forceForm_add`
  (linearity in the direction), `GroundCell.eNorm_forceForm_le`,
  `GroundCell.integrable_tagForce_mul`, and the versions for the force density
  (`GroundCell.eNorm_forceDensity_le`, `GroundCell.forceDensity_smul`,
  `GroundCell.ae_forceDensity_add`, `GroundCell.ae_forceDensity_eq_sum`
  (`forceDensity w z = ∑ₐ wₐ forceDensity eₐ z` for almost every `z`)).

Route. Off coincidences, `‖∇ₓU(z; q)‖ ≤ C (1 + ∑ₖ P(z - yₖ) + ∑ⱼ ∑ₛ Zₛ P(z - Rⱼₛ))` with `P` the
periodized inverse-square pole (`GroundCell.norm_tagForce_le`; `P` is even). Coincidences are
null: a nucleus at the tag is a finite set of tag positions, a spectator at the tag a null set
of the column index for every tag position (`tagForce_ae_nucleusCell_ne`,
`tagForce_ae_spectator_ne`). The column law (`GroundCell.lintegral_column_spectators`) moves the
majorant to the ground law. There the constant term has expectation `1`, the pair term is
`pair_hardy`, and each nuclear term is the one-body Hardy bound `hardy_one_body_state` in each
chart of the finite cover of `PairHardy.lean`, about the chart position of the nucleus, summed
over the finitely many weighted levels. Measurability of the force density uses the explicit
derivative sum (`GroundCell.tagForce_eq`), whose terms are continuous off the pole, and the entry
function `columnFun`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology Function
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private greenRep_grad_continuousAt from ThermalCrystals.Ground.TagSmear
open private greenPeriodize_ball pairChart_cover chartPole measurable_chartPole
  abs_greenPeriodize_le invSq_dominated from ThermalCrystals.Ground.PairHardy
open private hardy_budget_tendsto from ThermalCrystals.GibbsPairsHardy

variable {Λ : Lattice}

/-! ## Definitions -/

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The force form `⟨v, (w·∇_x U)(z; ·) v⟩` of a column vector, direction `w`. -/
def GroundCell.forceForm (E : GroundCell M l hl) (z : Cell) (w : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : ℝ :=
  ∫ p, E.tagForce z p.2.2 w * ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)

/-- The force density `w·g(z) = ⟨F(z), (w·∇_x U) F(z)⟩` of the tagged column. It is a scalar density: `(∂_a U) F` is not square integrable in general, so there is no
`ColumnSpace` vector, only this scalar density. -/
def GroundCell.forceDensity (E : GroundCell M l hl) (w : Phys) (z : Cell) : ℝ :=
  E.forceForm z w (E.column z)

/-- The absolute force density `⟨F(z), |∇_x U| F(z)⟩`, in `ℝ≥0∞`. -/
def GroundCell.forceBound (E : GroundCell M l hl) (z : Cell) : ℝ≥0∞ :=
  ∫⁻ p, ‖E.tagForce z p.2.2‖ₑ * ‖E.column z p‖ₑ ^ 2
    ∂columnMeasure (Λ.supercell l hl) (spectators M l)

end Cell

/-! ## Coincidences are null -/

/-- A single cell point is null for the cell Haar measure. -/
private theorem tagForce_ae_ne_μcell (y : Cell) : ∀ᵐ θ ∂μcell, θ ≠ y := by
  have hns : NullSingletonClass (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    Measure.IsAddHaarMeasure.nullSingletonClass _
  rw [ae_iff]
  simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
  unfold μcell
  exact measure_singleton y

/-- For almost every tag position no nucleus sits at the tag. -/
theorem tagForce_ae_nucleusCell_ne (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl), ∀ j s, nucleusCell M l hl j s ≠ z := by
  let _ := M.fintypeSite
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro s
  unfold cellMeasure
  exact Measure.ae_smul_measure ((tagForce_ae_ne_μcell _).mono fun z hz => Ne.symm hz) _

/-- For every tag position, almost no column index puts a spectator at the tag. -/
theorem tagForce_ae_spectator_ne (S : Lattice) (n : ℕ) (z : Cell) :
    ∀ᵐ p ∂columnMeasure S n, ∀ k, (p.2.2 k).1 ≠ z := by
  have q1 : QuasiMeasurePreserving (fun y : Cell × Fin 2 => y.1) (spaceSpinMeasure S) μcell :=
    ⟨measurable_fst.aemeasurable,
      (Measure.quasiMeasurePreserving_fst (μ := cellMeasure S)
        (ν := Measure.count)).absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  have q2 : QuasiMeasurePreserving (fun p : ColumnIndex n => p.2.2) (columnMeasure S n)
      (fermionConfigMeasure S n) :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
  rw [ae_all_iff]
  intro k
  exact ((q1.comp (Measure.quasiMeasurePreserving_eval _ k)).comp q2).ae (tagForce_ae_ne_μcell z)

/-! ## Hardy with a fixed pole -/

/-- The periodized inverse-square pole is even. -/
private theorem tagForce_torusInvSq_neg (S : Lattice) (ρ : ℝ) (θ : Cell) :
    torusInvSq S ρ (-θ) = torusInvSq S ρ θ := by
  unfold torusInvSq
  rw [← greenPeriodize_comp_neg]
  simp only [norm_neg]

/-- The chart pole at a fixed cell point `y` is integrable against `|u|²` for every `H¹` sector
vector: the one-body Hardy bound `hardy_one_body_state` about the chart position of `y`. -/
private theorem tagForce_level_pole_lt_top {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ) {a : Phys}
    {δ : ℝ} (hδ : 0 < δ) (hreg : ball a (4 * δ) ⊆ hardyChartRegion S b)
    (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) (i : Fin N) (y : Cell) :
    ∫⁻ c, ENNReal.ofReal (‖u c‖ ^ 2) * chartPole S b (ball a (2 * δ)) (c i).1 y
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
  have h := hardy_one_body_state S b measurableSet_ball hUD χ.contDiff χ.hasCompactSupport hχD
    hone u hu (hardyChartPosition S b y)
  have hB := (hardy_budget_tendsto S b χ.contDiff χ.hasCompactSupport
    (measurableSet_ball (x := a) (ε := 2 * δ)) (tendsto_const_nhds (x := u))
    (fun i j => tendsto_const_nhds (x := hardySectorGradient S u i j))).2
  refine lt_of_le_of_lt (lintegral_mono fun c => ?_)
    (lt_of_le_of_lt h (ENNReal.mul_lt_top (by simp) hB))
  rw [mul_comm]
  refine mul_le_mul_left ?_ _
  unfold chartPole hardyOneBodyObservable
  split_ifs with hW
  · refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun i' => (ball a (2 * δ)).indicator (fun _ => (1 : ℝ≥0∞))
        (hardyChartPosition S b (c i').1) *
        ENNReal.ofReal (‖hardyChartPosition S b (c i').1 - hardyChartPosition S b y‖⁻¹ ^ 2))
      (fun _ _ => zero_le) (Finset.mem_univ i))
    simp only [indicator_of_mem hW.1, one_mul, norm_sub_rev, inv_pow]
  · exact zero_le

section Law

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The chart pole at a fixed cell point has finite expectation under the ground law. -/
private theorem tagForce_law_pole_lt_top (E : GroundCell M l hl) {b : Fin 3 → ℝ} {a : Phys}
    {δ : ℝ} (hδ : 0 < δ) (hreg : ball a (4 * δ) ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (i : Fin (M.q * l ^ 3)) (y : Cell) :
    ∫⁻ c, chartPole (Λ.supercell l hl) b (ball a (2 * δ)) (c i).1 y ∂E.configurationLaw < ⊤ := by
  rw [E.lintegral_configurationLaw
    (G := fun c => chartPole (Λ.supercell l hl) b (ball a (2 * δ)) (c i).1 y)
    (measurable_chartPole _ b measurableSet_ball
      (measurable_fst.comp (measurable_pi_apply i)) measurable_const)]
  exact E.tsum_weight_lt_top fun m =>
    tagForce_level_pole_lt_top _ b hδ hreg (E.cell.ψ m) (E.cell.graph m).memH1 i y

/-- **Hardy with a fixed pole, ground law.** For every cell point `y`, every electron `i` and
every radius `ρ`, the periodized inverse-square pole `torusInvSq S ρ (x_i - y)` has finite
expectation under the ground law. -/
theorem GroundCell.tagForce_law_invSq_lt_top (E : GroundCell M l hl) (ρ : ℝ)
    (i : Fin (M.q * l ^ 3)) (y : Cell) :
    ∫⁻ c, ENNReal.ofReal (torusInvSq (Λ.supercell l hl) ρ ((c i).1 - y))
      ∂E.configurationLaw < ⊤ := by
  set S := Λ.supercell l hl
  obtain ⟨δ, hδ, A, b, hcov, hreg⟩ := pairChart_cover Λ l hl
  obtain ⟨K, hK⟩ := greenPeriodize_ball S ρ
  set D := ENNReal.ofReal (1 + 1 / δ ^ 2)
  have hle (c : Fin (M.q * l ^ 3) → Cell × Fin 2) :
      ENNReal.ofReal (torusInvSq S ρ ((c i).1 - y)) ≤
        K.card * (ENNReal.ofReal 1 *
          (D + ∑ a ∈ A, chartPole S (b a) (ball a (2 * δ)) (c i).1 y)) :=
    (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      (abs_greenPeriodize_le S hδ hK hcov hreg (invSq_dominated ρ) (c i).1 y)
  have hmeas (a : Phys) : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      chartPole S (b a) (ball a (2 * δ)) (c i).1 y :=
    measurable_chartPole S (b a) measurableSet_ball
      (measurable_fst.comp (measurable_pi_apply i)) measurable_const
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one, lintegral_finsetSum _ fun a _ => hmeas a]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.sum_lt_top.mpr fun a _ =>
      tagForce_law_pole_lt_top E hδ (hreg a) i y⟩))

end Law

/-! ## The majorant of the tag force -/

/-- The majorant `C (1 + ∑ₖ P(z - yₖ) + ∑ⱼ ∑ₛ Zₛ P(z - Rⱼₛ))` of the tag force, with
`P = torusInvSq S 1`. -/
private def tagForceMajorant (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (C : ℝ) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) : ℝ≥0∞ :=
  letI := M.fintypeSite
  ENNReal.ofReal C * (1 + ENNReal.ofReal (∑ k, torusInvSq (Λ.supercell l hl) 1 (z - (q k).1)) +
    ENNReal.ofReal (∑ j : Fin 3 → Fin l, ∑ s : M.Site,
      M.charge s * torusInvSq (Λ.supercell l hl) 1 (z - nucleusCell M l hl j s)))

private theorem measurable_tagForceMajorant (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (C : ℝ) :
    Measurable (uncurry (tagForceMajorant M l hl C)) := by
  let _ := M.fintypeSite
  have hP := measurable_torusInvSq (Λ.supercell l hl) 1
  show Measurable fun x : Cell × (Fin (spectators M l) → Cell × Fin 2) =>
    tagForceMajorant M l hl C x.1 x.2
  unfold tagForceMajorant
  have hz : Measurable fun x : Cell × (Fin (spectators M l) → Cell × Fin 2) => x.1 :=
    measurable_fst
  have hq (k : Fin (spectators M l)) :
      Measurable fun x : Cell × (Fin (spectators M l) → Cell × Fin 2) => (x.2 k).1 :=
    measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
  have hA : Measurable fun x : Cell × (Fin (spectators M l) → Cell × Fin 2) =>
      ENNReal.ofReal (∑ k, torusInvSq (Λ.supercell l hl) 1 (x.1 - (x.2 k).1)) :=
    (Finset.measurable_fun_sum _ fun k _ => hP.comp (hz.sub (hq k))).ennreal_ofReal
  have hB : Measurable fun x : Cell × (Fin (spectators M l) → Cell × Fin 2) =>
      ENNReal.ofReal (∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        M.charge s * torusInvSq (Λ.supercell l hl) 1 (x.1 - nucleusCell M l hl j s)) :=
    (Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun s _ =>
      (hP.comp (hz.sub_const (nucleusCell M l hl j s))).const_mul _).ennreal_ofReal
  exact ((hA.const_add 1).add hB).const_mul _

/-- Off coincidences the tag force is bounded by the majorant. -/
private theorem tagForce_le_majorant (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    ∃ C : ℝ, ∀ (E : GroundCell M l hl) (z : Cell) (q : Fin (spectators M l) → Cell × Fin 2),
      (∀ k, (q k).1 ≠ z) → (∀ j s, nucleusCell M l hl j s ≠ z) →
      ‖E.tagForce z q‖ₑ ≤ tagForceMajorant M l hl C z q := by
  let _ := M.fintypeSite
  obtain ⟨C, hC0, hC⟩ := GroundCell.norm_tagForce_le M l hl one_pos
  refine ⟨C, fun E z q hq hn => ?_⟩
  set S := Λ.supercell l hl
  have h := hC E z q hq hn
  have hsym (k : Fin (spectators M l)) :
      greenPeriodize S (fun w : Phys => if ‖w‖ < 1 then 1 / ‖w‖ ^ 2 else 0) ((q k).1 - z) =
        torusInvSq S 1 (z - (q k).1) := by
    rw [← neg_sub, ← tagForce_torusInvSq_neg S 1 (z - (q k).1)]
    rfl
  simp only [hsym] at h
  have hP : ∀ θ, 0 ≤ torusInvSq S 1 θ := torusInvSq_nonneg S 1
  have hA : 0 ≤ ∑ k, torusInvSq S 1 (z - (q k).1) := Finset.sum_nonneg fun k _ => hP _
  have hB : 0 ≤ ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
      M.charge s * torusInvSq S 1 (z - nucleusCell M l hl j s) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (M.charge_pos s).le (hP _)
  unfold tagForceMajorant
  rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hA,
    ← ENNReal.ofReal_add (by positivity) hB, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal h

section Majorant

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The majorant has finite expectation under the ground law: the mass, `pair_hardy` and the
fixed-pole bound at each nucleus. -/
private theorem lintegral_tagForceMajorant_lt_top (E : GroundCell M l hl) (C : ℝ) :
    ∫⁻ c, tagForceMajorant M l hl C (c (tagSlot (particles_succ M hl))).1
      (fun k => c (Fin.cast (particles_succ M hl).symm k.succ)) ∂E.configurationLaw < ⊤ := by
  let _ := M.fintypeSite
  set S := Λ.supercell l hl
  set hN := particles_succ M hl
  have hP := measurable_torusInvSq S 1
  have htag : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 => (c (tagSlot hN)).1 :=
    measurable_fst.comp (measurable_pi_apply _)
  have hspec (k : Fin (spectators M l)) : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      (c (Fin.cast hN.symm k.succ)).1 :=
    measurable_fst.comp (measurable_pi_apply _)
  have hpm : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      ENNReal.ofReal (∑ k : Fin (spectators M l),
        torusInvSq S 1 ((c (tagSlot hN)).1 - (c (Fin.cast hN.symm k.succ)).1)) :=
    (Finset.measurable_fun_sum _ fun k _ => hP.comp (htag.sub (hspec k))).ennreal_ofReal
  have hnm : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      ENNReal.ofReal (∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        M.charge s * torusInvSq S 1 ((c (tagSlot hN)).1 - nucleusCell M l hl j s)) :=
    (Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun s _ =>
      (hP.comp (htag.sub_const _)).const_mul _).ennreal_ofReal
  have hpair : ∫⁻ c, ENNReal.ofReal (∑ k : Fin (spectators M l), torusInvSq S 1
      ((c (tagSlot hN)).1 - (c (Fin.cast hN.symm k.succ)).1)) ∂E.configurationLaw < ⊤ := by
    have h := pair_hardy E 1 one_pos
    have hg : Measurable (uncurry fun (z : Cell) (q : Fin (spectators M l) → Cell × Fin 2) =>
        ENNReal.ofReal (∑ k, torusInvSq S 1 (z - (q k).1))) :=
      (Finset.measurable_fun_sum _ fun k _ => hP.comp (measurable_fst.sub
        (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)))).ennreal_ofReal
    simp only at h
    rw [E.lintegral_column_spectators hg] at h
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne
      (Nat.cast_ne_zero.mpr (Nat.mul_pos M.q_pos (pow_pos (by omega) 3)).ne')
  have hnuc : ∫⁻ c, ENNReal.ofReal (∑ j : Fin 3 → Fin l, ∑ s : M.Site,
      M.charge s * torusInvSq S 1 ((c (tagSlot hN)).1 - nucleusCell M l hl j s))
      ∂E.configurationLaw < ⊤ := by
    have heq (c : Fin (M.q * l ^ 3) → Cell × Fin 2) :
        ENNReal.ofReal (∑ j : Fin 3 → Fin l, ∑ s : M.Site,
          M.charge s * torusInvSq S 1 ((c (tagSlot hN)).1 - nucleusCell M l hl j s)) =
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, ENNReal.ofReal (M.charge s) *
          ENNReal.ofReal (torusInvSq S 1 ((c (tagSlot hN)).1 - nucleusCell M l hl j s)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun s _ =>
        mul_nonneg (M.charge_pos s).le (torusInvSq_nonneg S 1 _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun s _ =>
        mul_nonneg (M.charge_pos s).le (torusInvSq_nonneg S 1 _)]
      exact Finset.sum_congr rfl fun s _ => ENNReal.ofReal_mul (M.charge_pos s).le
    simp_rw [heq]
    have hm (j : Fin 3 → Fin l) (s : M.Site) :
        Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
          ENNReal.ofReal (M.charge s) *
            ENNReal.ofReal (torusInvSq S 1 ((c (tagSlot hN)).1 - nucleusCell M l hl j s)) :=
      (hP.comp (htag.sub_const _)).ennreal_ofReal.const_mul _
    rw [lintegral_finsetSum _ fun j _ => Finset.measurable_fun_sum _ fun s _ => hm j s]
    refine ENNReal.sum_lt_top.mpr fun j _ => ?_
    rw [lintegral_finsetSum _ fun s _ => hm j s]
    refine ENNReal.sum_lt_top.mpr fun s _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (E.tagForce_law_invSq_lt_top 1 _ _)
  unfold tagForceMajorant
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hnm,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hpair⟩, hnuc⟩)

/-- Off the nuclei, the absolute force density is at most the majorant integrated against the
column density. -/
private theorem forceBound_le_majorant (E : GroundCell M l hl) {C : ℝ}
    (hC : ∀ (z : Cell) (q : Fin (spectators M l) → Cell × Fin 2),
      (∀ k, (q k).1 ≠ z) → (∀ j s, nucleusCell M l hl j s ≠ z) →
      ‖E.tagForce z q‖ₑ ≤ tagForceMajorant M l hl C z q)
    {z : Cell} (hz : ∀ j s, nucleusCell M l hl j s ≠ z) :
    E.forceBound z ≤ ∫⁻ p, tagForceMajorant M l hl C z p.2.2 * ‖E.column z p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
  refine lintegral_mono_ae ?_
  filter_upwards [tagForce_ae_spectator_ne (Λ.supercell l hl) (spectators M l) z] with p hp
  exact mul_le_mul_left (hC z p.2.2 hp hz) _

/-! ## S0.7 (2) and (3) -/

/-- **S0.7 (2).** The absolute force density `⟨F(z), |∇ₓU| F(z)⟩` is integrable over the
supercell. -/
theorem GroundCell.lintegral_forceBound_lt_top (E : GroundCell M l hl) :
    ∫⁻ z, E.forceBound z ∂cellMeasure (Λ.supercell l hl) < ⊤ := by
  obtain ⟨C, hC⟩ := tagForce_le_majorant M l hl
  calc ∫⁻ z, E.forceBound z ∂cellMeasure (Λ.supercell l hl)
      ≤ ∫⁻ z, ∫⁻ p, tagForceMajorant M l hl C z p.2.2 * ‖E.column z p‖ₑ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) :=
        lintegral_mono_ae ((tagForce_ae_nucleusCell_ne M l hl).mono fun z hz =>
          forceBound_le_majorant E (hC E) hz)
    _ = _ := E.lintegral_column_spectators (measurable_tagForceMajorant M l hl C)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lintegral_tagForceMajorant_lt_top E C)

/-- **S0.7 (3).** The absolute force density is finite at almost every tag position. -/
theorem GroundCell.ae_forceBound_lt_top (E : GroundCell M l hl) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl), E.forceBound z < ⊤ := by
  obtain ⟨C, hC⟩ := tagForce_le_majorant M l hl
  have hg := measurable_tagForceMajorant M l hl C
  have hH : Measurable fun z => ∫⁻ p, tagForceMajorant M l hl C z p.2.2 *
      ‖E.columnFun z p‖ₑ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) :=
    Measurable.lintegral_prod_right'
      ((hg.comp (measurable_fst.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))).mul
        (E.columnFun_stronglyMeasurable.measurable.eNorm.pow_const 2))
  have hae := ae_lt_top hH (by
    rw [E.lintegral_columnFun_spectators hg]
    exact (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (lintegral_tagForceMajorant_lt_top E C)).ne)
  filter_upwards [hae, E.ae_column_eq_columnFun, tagForce_ae_nucleusCell_ne M l hl]
    with z hz hcol hn
  refine lt_of_le_of_lt ((forceBound_le_majorant E (hC E) hn).trans_eq ?_) hz
  exact lintegral_congr_ae (hcol.mono fun p hp => by simp only [hp])

end Majorant

/-! ## The force in a fixed direction -/

section Direction

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The explicit derivative sum of the tag force in direction `w` (`GroundCell.tagForce_eq`). -/
private def tagForceApply (E : GroundCell M l hl) (w : Phys) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) : ℝ :=
  letI := M.fintypeSite;
  -(∑ k, fderiv ℝ (fun v : Phys =>
      E.greenRep ((q k).1 - z + greenProjection (Λ.supercell l hl) v)) 0 w) -
    ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * fderiv ℝ (fun v : Phys =>
      E.greenRep (z - nucleusCell M l hl j s + greenProjection (Λ.supercell l hl) v)) 0 w

private theorem tagForce_apply_eq (E : GroundCell M l hl) {z : Cell}
    {q : Fin (spectators M l) → Cell × Fin 2} (hq : ∀ k, (q k).1 ≠ z)
    (hn : ∀ j s, nucleusCell M l hl j s ≠ z) (w : Phys) :
    E.tagForce z q w = tagForceApply E w z q := by
  let _ := M.fintypeSite
  rw [E.tagForce_eq hq hn]
  simp [tagForceApply]

/-- `θ ↦ D θ w` is measurable: it is continuous off the pole. -/
private theorem measurable_greenRep_grad_apply (E : GroundCell M l hl) (w : Phys) :
    Measurable fun θ : Cell => fderiv ℝ (fun v : Phys =>
      E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0 w :=
  measurable_of_continuousOn_compl_singleton 0 fun θ hθ =>
    ((greenRep_grad_continuousAt E (θ := θ) hθ).clm_apply continuousAt_const).continuousWithinAt

private theorem measurable_tagForceApply (E : GroundCell M l hl) (w : Phys) :
    Measurable (uncurry (tagForceApply E w)) := by
  let _ := M.fintypeSite
  have hD := measurable_greenRep_grad_apply E w
  show Measurable fun x : Cell × (Fin (spectators M l) → Cell × Fin 2) =>
    tagForceApply E w x.1 x.2
  unfold tagForceApply
  refine (Finset.measurable_fun_sum _ fun k _ => hD.comp ?_).neg.sub
    (Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun s _ =>
      (hD.comp (measurable_fst.sub_const _)).const_mul _)
  exact (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)).sub measurable_fst

/-- `‖T w ‖x‖²‖ₑ ≤ ‖w‖ₑ ‖T‖ₑ ‖x‖ₑ²`. -/
private theorem tagForce_eNorm_mul_le (T : Phys →L[ℝ] ℝ) (w : Phys) (x : ℂ) :
    ‖T w * ‖x‖ ^ 2‖ₑ ≤ ‖w‖ₑ * (‖T‖ₑ * ‖x‖ₑ ^ 2) := by
  rw [eNorm_mul, eNorm_pow, eNorm_norm]
  calc ‖T w‖ₑ * ‖x‖ₑ ^ 2 ≤ ‖T‖ₑ * ‖w‖ₑ * ‖x‖ₑ ^ 2 :=
        mul_le_mul_left (ContinuousLinearMap.le_opENorm _ _) _
    _ = ‖w‖ₑ * (‖T‖ₑ * ‖x‖ₑ ^ 2) := by ring

/-- **The force form is bounded by the absolute force form**, in `ℝ≥0∞`:
`‖forceForm E z w v‖ₑ ≤ ‖w‖ₑ ∫⁻ ‖∇ₓU(z; q)‖ₑ ‖v p‖ₑ²`. -/
theorem GroundCell.eNorm_forceForm_le (E : GroundCell M l hl) (z : Cell) (w : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) :
    ‖E.forceForm z w v‖ₑ ≤ ‖w‖ₑ * ∫⁻ p, ‖E.tagForce z p.2.2‖ₑ * ‖v p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
  unfold GroundCell.forceForm
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_mono fun p => tagForce_eNorm_mul_le _ w (v p)

/-- The force density is bounded by the absolute force density:
`‖forceDensity E w z‖ₑ ≤ ‖w‖ₑ forceBound E z`. -/
theorem GroundCell.eNorm_forceDensity_le (E : GroundCell M l hl) (w : Phys) (z : Cell) :
    ‖E.forceDensity w z‖ₑ ≤ ‖w‖ₑ * E.forceBound z :=
  E.eNorm_forceForm_le z w (E.column z)

/-- Off the nuclei and when the absolute force form of `v` is finite, the integrand of the force
form is integrable in the column index. -/
theorem GroundCell.integrable_tagForce_mul (E : GroundCell M l hl) {z : Cell}
    (hn : ∀ j s, nucleusCell M l hl j s ≠ z) (w : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l))
    (hfin : ∫⁻ p, ‖E.tagForce z p.2.2‖ₑ * ‖v p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) < ⊤) :
    Integrable (fun p : ColumnIndex (spectators M l) => E.tagForce z p.2.2 w * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
  have hm : Measurable fun p : ColumnIndex (spectators M l) =>
      tagForceApply E w z p.2.2 * ‖v p‖ ^ 2 :=
    ((measurable_tagForceApply E w).comp (measurable_const.prodMk
      (measurable_snd.comp measurable_snd))).mul
      ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2)
  refine ⟨hm.aestronglyMeasurable.congr ?_, ?_⟩
  · filter_upwards [tagForce_ae_spectator_ne (Λ.supercell l hl) (spectators M l) z] with p hp
    rw [tagForce_apply_eq E hp hn]
  · refine lt_of_le_of_lt (lintegral_mono fun p => tagForce_eNorm_mul_le _ w (v p)) ?_
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact ENNReal.mul_lt_top eNorm_lt_top hfin

/-- The force form is homogeneous in the direction. -/
theorem GroundCell.forceForm_smul (E : GroundCell M l hl) (z : Cell) (c : ℝ) (w : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) :
    E.forceForm z (c • w) v = c * E.forceForm z w v := by
  unfold GroundCell.forceForm
  simp only [map_smul, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- The force form is additive in the direction, off the nuclei and when the absolute force form
of `v` is finite. -/
theorem GroundCell.forceForm_add (E : GroundCell M l hl) {z : Cell}
    (hn : ∀ j s, nucleusCell M l hl j s ≠ z) (w₁ w₂ : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l))
    (hfin : ∫⁻ p, ‖E.tagForce z p.2.2‖ₑ * ‖v p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) < ⊤) :
    E.forceForm z (w₁ + w₂) v = E.forceForm z w₁ v + E.forceForm z w₂ v := by
  unfold GroundCell.forceForm
  simp only [map_add, add_mul]
  exact integral_add (E.integrable_tagForce_mul hn w₁ v hfin)
    (E.integrable_tagForce_mul hn w₂ v hfin)

/-- The force density is homogeneous in the direction. -/
theorem GroundCell.forceDensity_smul (E : GroundCell M l hl) (c : ℝ) (w : Phys) (z : Cell) :
    E.forceDensity (c • w) z = c * E.forceDensity w z :=
  E.forceForm_smul z c w (E.column z)

/-- The force density is additive in the direction at almost every tag position. -/
theorem GroundCell.ae_forceDensity_add (E : GroundCell M l hl) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl), ∀ w₁ w₂ : Phys,
      E.forceDensity (w₁ + w₂) z = E.forceDensity w₁ z + E.forceDensity w₂ z := by
  filter_upwards [E.ae_forceBound_lt_top, tagForce_ae_nucleusCell_ne M l hl] with z hz hn
  exact fun w₁ w₂ => E.forceForm_add hn w₁ w₂ (E.column z) hz

/-- At almost every tag position the force density is linear in the direction:
`forceDensity w z = ∑ₐ wₐ forceDensity eₐ z`, `eₐ` the coordinate vectors. -/
theorem GroundCell.ae_forceDensity_eq_sum (E : GroundCell M l hl) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl), ∀ w : Phys,
      E.forceDensity w z = ∑ a : Fin 3, w a * E.forceDensity (EuclideanSpace.single a 1) z := by
  filter_upwards [E.ae_forceDensity_add] with z hz
  intro w
  let L : Phys →ₗ[ℝ] ℝ :=
    { toFun := fun w => E.forceDensity w z
      map_add' := hz
      map_smul' := fun c w => E.forceDensity_smul c w z }
  have hw : w = ∑ a : Fin 3, w a • EuclideanSpace.single a (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  calc E.forceDensity w z = L w := rfl
    _ = L (∑ a : Fin 3, w a • EuclideanSpace.single a (1 : ℝ)) := by rw [← hw]
    _ = _ := by simp [L, map_sum, map_smul]

/-! ## S0.7 (4) -/

/-- **S0.7 (4).** Every force density `z ↦ ⟨F(z), (w·∇ₓU) F(z)⟩` is integrable over the
supercell. -/
theorem GroundCell.integrable_forceDensity (E : GroundCell M l hl) (w : Phys) :
    Integrable (E.forceDensity w) (cellMeasure (Λ.supercell l hl)) := by
  set S := Λ.supercell l hl
  set n := spectators M l
  have hF : StronglyMeasurable fun x : Cell × ColumnIndex n =>
      tagForceApply E w x.1 x.2.2.2 * ‖E.columnFun x.1 x.2‖ ^ 2 :=
    (((measurable_tagForceApply E w).comp (measurable_fst.prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).mul
      (E.columnFun_stronglyMeasurable.measurable.norm.pow_const 2)).stronglyMeasurable
  have hH := hF.integral_prod_right' (ν := columnMeasure S n)
  refine ⟨hH.aestronglyMeasurable.congr ?_, ?_⟩
  · filter_upwards [E.ae_column_eq_columnFun, tagForce_ae_nucleusCell_ne M l hl] with z hcol hn
    refine integral_congr_ae ?_
    filter_upwards [hcol, tagForce_ae_spectator_ne S n z] with p hp hq
    rw [tagForce_apply_eq E hq hn, show (E.column z) p = E.columnFun z p from hp]
  · refine lt_of_le_of_lt (lintegral_mono fun z => E.eNorm_forceDensity_le w z) ?_
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact ENNReal.mul_lt_top eNorm_lt_top E.lintegral_forceBound_lt_top

end Direction

end ThermalCrystals.Ground

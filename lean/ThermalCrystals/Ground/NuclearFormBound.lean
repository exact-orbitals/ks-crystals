module

public import ThermalCrystals.Ground.TagPositionAverage
public import ThermalCrystals.Ground.TagSmear
public import ThermalCrystals.Ground.SmearDipoleKernel
public import ThermalCrystals.Ground.HeldAwayFromNucleiForm
public import ThermalCrystals.CellMeasure
public import ThermalCrystals.EuclideanCalculus

/-!
# The lower bound of the spectator form near a nucleus

Let the tag be at `y`, near a point `c` whose distance from every other nucleus is at least a
multiple of `a`, let `Z` be the charge of the nucleus at `c` (zero if there is none) and let `x =
y - c`. For every column `v` in the form domain the energy form `𝔳_y[v]` of the spectators
satisfies `-(D/a²) ⟨v, (1 + N_U)² v⟩ ≤ 𝔳_y[v] + (Z/‖x‖) ‖v‖²`, where `N_U` is the number of
spectators within `2a` of `c`. For the tagged column this is a lower bound of the stress. The
exceptional set of points `y` depends on the ground state only.

The average of the form over the positions `y + t` of the tag with a smooth radial density `η(t)`
of radius `b`, `‖x‖ + b ≤ a`, is at most `𝔳_y[v] + Z K_η(x) ‖v‖²`, where `K_η(x) = 1/‖x‖ - ∫
η(t)/‖x + t‖ dt`: smearing the tag lowers its repulsion with the spectators and changes its
attraction to the nucleus at `c` only. For a density on an annulus the lower bound on an empty
shell holds at almost every `y + t`, and `K_η(x) ≤ 1/‖x‖` gives the bound at `y`. For any density
the same average shows that `𝔳_y[v] + (Z/‖x‖) ‖v‖²` is at least its mean over positions of the
tag.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator


variable {Λ : Lattice}

/-! ## The count density and the shifted stress -/

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The density of the count at `y`: `C(y) = ⟨F, (1 + N_U)² F⟩`, with `U` the ball of radius `2a`
about `c`. -/
def GroundCell.chartCount (E : GroundCell M l hl) (c : Phys) (a : ℝ) (y : Phys) : ℝ :=
  countForm (torusBall (Λ.supercell l hl) c (2 * a))
    (E.column (greenProjection (Λ.supercell l hl) y))

/-- The shifted stress `S + Z n/|y - c| + K C` at `y`, where `S` is the stress and `n` the density
of the column. For `K = D/a²` it is nonnegative near `c`. -/
def GroundCell.shiftedStress (E : GroundCell M l hl) (c : Phys) (a K : ℝ) (y : Phys) : ℝ :=
  E.rellichStress (greenProjection (Λ.supercell l hl) y) +
    centreCharge M c / ‖y - c‖ * E.rellichDensity (greenProjection (Λ.supercell l hl) y) +
    K * E.chartCount c a y

end Cell

/-! ## The Coulomb potential of a smooth radial density -/

section Smear

/-- The density `η` is measurable, bounded and vanishes outside the ball of radius `b`. -/
theorem smear_measurable_bounded {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) :
    Measurable η ∧ (∃ B, ∀ t, |η t| ≤ B) ∧ (∃ R, ∀ t, R ≤ ‖t‖ → η t = 0) := by
  have hR : ∀ t, b ≤ ‖t‖ → η t = 0 := fun t ht => by
    by_contra h
    have hb := hη.support_ball (Function.mem_support.2 h)
    rw [mem_ball_zero_iff] at hb
    linarith
  have hc : HasCompactSupport η :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Phys) b) fun t ht =>
      hR t (le_of_lt (by rw [mem_closedBall_zero_iff, not_le] at ht; exact ht))
  obtain ⟨C, hC⟩ := hη.smooth.continuous.bounded_above_of_compact_support hc
  exact ⟨hη.smooth.continuous.measurable, ⟨C, fun t => by rw [← Real.norm_eq_abs]; exact hC t⟩,
    ⟨b, hR⟩⟩

/-- `K_η(x) ≤ 1/‖x‖`. At `x = 0` both sides are defined with `1/0 = 0`. -/
theorem smearKernel_le {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) (x : Phys) :
    smearKernel η x ≤ 1 / ‖x‖ := by
  unfold smearKernel
  exact sub_le_self _ (integral_nonneg fun z => div_nonneg (hη.nonneg z) (norm_nonneg _))

/-- The periodized kernel is nonnegative away from the pole. -/
theorem greenPeriodize_smearKernel_nonneg (S : Lattice) {b : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear b η) {θ : Cell} (hθ : θ ≠ 0) :
    0 ≤ greenPeriodize S (smearKernel η) θ := by
  obtain ⟨y, rfl⟩ := greenProjection_surjective S θ
  rw [greenPeriodize_greenProjection]
  refine tsum_nonneg fun m => ?_
  rw [← pointShort_eq_smearKernel]
  exact (pointShort_bounds hη (add_latticeVector_ne_zero S hθ m)).1

/-- **The smeared Coulomb potential**: `∫ η(t)/‖x + t‖ dt = 1/‖x‖ - K_η(x)` for a radial density.
-/
theorem integral_smear_inv_norm {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η)
    (x : Phys) : ∫ t, η t / ‖x + t‖ = 1 / ‖x‖ - smearKernel η x := by
  unfold smearKernel
  rw [sub_sub_cancel, ← integral_neg_eq_self (fun z => η z / ‖x - z‖) volume]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [sub_neg_eq_add]
  rw [hη.radial (-t) t (norm_neg t)]

/-- The function `t ↦ η(t)/‖x + t‖` is integrable. -/
theorem integrable_smear_inv_norm {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η)
    (x : Phys) : Integrable (fun t => η t / ‖x + t‖) := by
  obtain ⟨hm, ⟨B, hB⟩, -⟩ := smear_measurable_bounded hη
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hg : Integrable ((ball (0 : Phys) (‖x‖ + b)).indicator fun s : Phys => 1 / ‖s‖) :=
    (integrableOn_inv_norm_ball (‖x‖ + b)).integrable_indicator measurableSet_ball
  have hg' : Integrable (fun t =>
      B * (ball (0 : Phys) (‖x‖ + b)).indicator (fun s : Phys => 1 / ‖s‖) (x + t)) :=
    (hg.comp_add_left x).const_mul B
  refine hg'.mono' ((hm.div (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  by_cases h0 : η t = 0
  · rw [h0, zero_div, norm_zero]
    exact mul_nonneg hB0 (indicator_nonneg (fun s _ => by positivity) _)
  · have ht := hη.support_ball (Function.mem_support.2 h0)
    have hxt : x + t ∈ ball (0 : Phys) (‖x‖ + b) := by
      rw [mem_ball_zero_iff] at ht ⊢
      linarith [norm_add_le x t]
    rw [indicator_of_mem hxt, Real.norm_eq_abs, abs_div, abs_norm, mul_one_div]
    exact div_le_div_of_nonneg_right (hB t) (norm_nonneg _)

end Smear

/-! ## Exceptional positions of the tag and of the spectators -/

section Null

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- Almost every point of space is not a crystal nucleus. -/
theorem ae_not_nucleus (M : NeutralMotif Λ) :
    ∀ᵐ y : Phys, ∀ p, crystalNucleus M p ≠ y := by
  let _ := M.fintypeSite
  have h : (volume : Measure Phys) (range (crystalNucleus M)) = 0 :=
    (countable_range _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with y hy p hp
  exact hy ⟨p, hp⟩

/-- For almost every position `y` of the tag the Green function and its continuous representative
agree at the difference of `y` and every nucleus. -/
theorem GroundCell.ae_greenRep_nucleus (E : GroundCell M l hl) :
    ∀ᵐ y : Phys, ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) := by
  let _ := M.fintypeSite
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun s => ?_
  filter_upwards [(quasiMeasurePreserving_greenProjection_sub (Λ.supercell l hl) 0
    (nucleusCell M l hl j s)).ae_eq_comp E.greenRep_ae_eq] with y hy
  simpa only [Function.comp_apply, zero_add] using hy

/-- For every position `z` of the tag, in almost every configuration no spectator is at `z`, and
the Green function and its continuous representative agree at the difference of `z` and every
spectator. -/
theorem GroundCell.ae_spectatorPoint_ne (E : GroundCell M l hl) (z : Cell) :
    ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l), ∀ k,
      (p.2.2 k).1 ≠ z ∧ E.greenRep ((p.2.2 k).1 - z) = E.cell.green ((p.2.2 k).1 - z) := by
  refine ae_all_iff.2 fun k => ?_
  have hq : QuasiMeasurePreserving (fun p : ColumnIndex (spectators M l) => p.2.2)
      (columnMeasure (Λ.supercell l hl) (spectators M l))
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
  have hf : QuasiMeasurePreserving (fun p : ColumnIndex (spectators M l) => (p.2.2 k).1 - z)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) μcell :=
    (quasiMeasurePreserving_position_sub (Λ.supercell l hl) z).comp
      ((Measure.quasiMeasurePreserving_eval _ k).comp hq)
  have h0 : ∀ᵐ θ ∂μcell, θ ≠ 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 μcell_singleton_zero] with θ hθ
    simpa using hθ
  filter_upwards [hf.ae h0, hf.ae_eq_comp E.greenRep_ae_eq] with p h1 h2
  exact ⟨sub_ne_zero.1 h1, h2⟩

end Null

/-! ## The average of the spectator form over positions of the tag -/

section Core

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The average of the potential of the tag.** For a smooth radial density `η` of radius `b`
with `‖y - c‖ + b ≤ a`, at almost every position `y`, almost every configuration of the spectators
satisfies `∫ η(t) U(y + t) dt ≤ U(y) + Z K_η(y - c)`. -/
theorem GroundCell.tagPotential_average_le (E : GroundCell M l hl) {c : Phys} {a : ℝ}
    (hsep : ChartSeparated M c a) {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) {y : Phys}
    (hy : ‖y - c‖ + b ≤ a) (hnuc : ∀ p, crystalNucleus M p ≠ y)
    (hrep : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s)) :
    ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      ∫ t, η t * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (y + t)) p.2.2 ≤
        tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 +
          centreCharge M c * smearKernel η (y - c) := by
  filter_upwards [E.ae_spectatorPoint_ne (greenProjection (Λ.supercell l hl) y)] with p hp
  have hcy : c + (y - c) = y := add_sub_cancel c y
  have hnuc' : ∀ p, crystalNucleus M p ≠ c + (y - c) := by rw [hcy]; exact hnuc
  have key := tagged_smear E c a hsep b η hη (y - c) hy hnuc'
  simp only [hcy] at key
  rw [key p.2.2 fun k => (hp k).1, tagPotential_congr M hl (fun k => (hp k).2) hrep]
  have hsum : 0 ≤ ∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel η)
      ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y) :=
    Finset.sum_nonneg fun k _ =>
      greenPeriodize_smearKernel_nonneg _ hη (sub_ne_zero.2 (hp k).1)
  have hmass : 0 ≤ pointShortMass η / (Λ.supercell l hl).vol :=
    div_nonneg (pointShortMass_nonneg hη) (abs_nonneg _)
  linarith

/-- If the average of the potential of the tag over `y + t` with weight `η(t)` exceeds its value at
`y` by at most `C`, for almost every configuration of the spectators, then the average of the
spectator form exceeds its value at `y` by at most `C ‖v‖²`. -/
theorem GroundCell.integral_spectatorForm_le (E : GroundCell M l hl) {b : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear b η) {y : Phys} {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v) {C : ℝ}
    (h : ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      ∫ t, η t * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (y + t)) p.2.2 ≤
        tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 + C) :
    ∫ t, η t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v ≤
      E.spectatorForm (greenProjection (Λ.supercell l hl) y) v + C * ‖v‖ ^ 2 := by
  obtain ⟨hm, hB, hR⟩ := smear_measurable_bounded hη
  rw [E.integral_tagAverage_spectatorForm hv y hm hB hR, hη.mass_one, one_mul, one_mul]
  unfold GroundCell.spectatorForm
  rw [E.columnCoulombForm_eq_tagPotential_add hv]
  have hI := integrable_tagAverage_tagPotential_column E y hm hB hR v
  have hT := E.integrable_tagPotential_column hv
  have hV : Integrable (fun p => ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hnorm : ‖v‖ ^ 2 =
      ∫ p, ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
    have h' := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h'
  have hle : ∫ p, (∫ t, η t * tagPotential M l hl E.cell.green
        (greenProjection (Λ.supercell l hl) (y + t)) p.2.2) * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤
      (∫ p, tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 *
          ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)) +
        C * ‖v‖ ^ 2 := by
    rw [hnorm, ← integral_const_mul, ← integral_add hT (hV.const_mul _)]
    refine integral_mono_ae hI (hT.add (hV.const_mul _)) ?_
    filter_upwards [h] with p hp
    have := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖v p‖)
    linarith
  linarith

/-- **The average of the spectator form.** For a smooth radial density `η` of radius `b` with `‖y
- c‖ + b ≤ a`, at a position `y` that is not a nucleus and where the Green function agrees with
its continuous representative at the nuclei, and for every `v` in the form domain at `y`, `∫ η(t)
𝔳_{y+t}[v] dt ≤ 𝔳_y[v] + Z K_η(y - c) ‖v‖²`. -/
theorem GroundCell.spectatorForm_average_le (E : GroundCell M l hl) {c : Phys} {a : ℝ}
    (hsep : ChartSeparated M c a) {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) {y : Phys}
    (hy : ‖y - c‖ + b ≤ a) (hnuc : ∀ p, crystalNucleus M p ≠ y)
    (hrep : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s))
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v) :
    Integrable (fun t => η t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v) ∧
      ∫ t, η t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
          centreCharge M c * smearKernel η (y - c) * ‖v‖ ^ 2 := by
  obtain ⟨hm, hB, hR⟩ := smear_measurable_bounded hη
  exact ⟨E.integrable_tagAverage_spectatorForm hv y hm hB hR,
    E.integral_spectatorForm_le hη hv (E.tagPotential_average_le hsep hη hy hnuc hrep)⟩

end Core

/-! ## The lower bound -/

/-- **The lower bound of the spectator form near a nucleus.** For almost every position `y` of the
tag, every centre `c` with `‖y - c‖ < a/24` and every `v` in the form domain at `y`, `-(D/a²) ⟨v,
(1 + N_U)² v⟩ ≤ 𝔳_y[v] + (Z/‖y - c‖) ‖v‖²`, and the same for the stress and the density of the
tagged column. The set of positions does not depend on the centre and on `v`. -/
theorem nuclear_form_lower :
    ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
    ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      let S := Λ.supercell l hl
      let z := greenProjection S y
      (∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E z v →
        -(D / a ^ 2) * countForm (torusBall S c (2 * a)) v ≤
          E.spectatorForm z v + centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2) ∧
      -(D / a ^ 2) * E.chartCount c a y ≤
        E.rellichStress z + centreCharge M c / ‖y - c‖ * E.rellichDensity z := by
  obtain ⟨D, hD, hFB⟩ := GroundCell.held_away_form_lower
  refine ⟨D, hD, fun {Λ a} ha => ?_⟩
  obtain ⟨L₀, hL⟩ := hFB ha
  refine ⟨L₀, fun l hl hle M E => ?_⟩
  obtain ⟨η, hη⟩ := exists_smoothAnnularSmear (a / 4) (3 * a / 4) (by positivity) (by linarith)
  have hFBE := (hL l hl hle).2 E
  filter_upwards [ae_not_nucleus M, E.ae_greenRep_nucleus,
    ae_greenProjection_of_ae_cellMeasure _ E.column_mem_formDomain_of_tag,
    ae_greenProjection_of_ae_cellMeasure _ E.spectatorForm_column]
    with y hnuc hrep hcol hstress
  intro c hsep hyc S z
  have hform : ∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E z v →
      -(D / a ^ 2) * countForm (torusBall S c (2 * a)) v ≤
        E.spectatorForm z v + centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2 := by
    intro v hv
    have hya : ‖y - c‖ + 3 * a / 4 ≤ a := by linarith
    obtain ⟨hint, hcore⟩ := E.spectatorForm_average_le hsep hη.green hya hnuc hrep hv
    -- the lower bound on an empty shell at `y + t`, for almost every `t`
    have hFBt := (measurePreserving_add_left (volume : Measure Phys) y).quasiMeasurePreserving.ae
      hFBE
    have hpt : ∀ᵐ t : Phys, η t * (-(D / a ^ 2) * countForm (torusBall S c (2 * a)) v) ≤
        η t * E.spectatorForm (greenProjection S (y + t)) v := by
      filter_upwards [hFBt] with t ht
      by_cases h0 : η t = 0
      · rw [h0, zero_mul, zero_mul]
      obtain ⟨h1, h2⟩ := hη.annular.support t h0
      have hd : ‖t‖ ≤ ‖y + t - c‖ + ‖y - c‖ := by
        have : t = (y + t - c) - (y - c) := by abel
        calc ‖t‖ = ‖(y + t - c) - (y - c)‖ := by rw [← this]
          _ ≤ ‖y + t - c‖ + ‖y - c‖ := norm_sub_le _ _
      have hu : ‖y + t - c‖ ≤ ‖t‖ + ‖y - c‖ := by
        have : y + t - c = t + (y - c) := by abel
        rw [this]
        exact norm_add_le _ _
      have r1 : 5 * a / 24 ≤ ‖y + t - c‖ := by linarith
      have r2 : ‖y + t - c‖ ≤ 19 * a / 24 := by linarith
      exact mul_le_mul_of_nonneg_left
        ((ht c hsep r1 r2).1 v (spectatorFormDomain_of_tag E z _ v hv)) (hη.green.nonneg t)
    have havg := integral_mono_ae (hη.green.integrable.mul_const _) hint hpt
    rw [integral_mul_const, hη.green.mass_one, one_mul] at havg
    have hK : centreCharge M c * smearKernel η (y - c) * ‖v‖ ^ 2 ≤
        centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (smearKernel_le hη.green _) (centreCharge_nonneg M c)) (sq_nonneg _)
    linarith
  exact ⟨hform, (hstress ▸ hform (E.column z) (hcol z) :)⟩

/-! ## The mean over positions of the tag -/

/-- **The mean over positions of the tag.** For a smooth radial density `η` of radius `b` with `‖y
- c‖ + b ≤ a`, the average of `W(y') = 𝔳_{y'}[v] + Z/‖y' - c‖ ‖v‖²` over `y' = y + t` with weight
`η(t)` is at most `W(y)`. -/
theorem spectatorForm_add_pole_average_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) :
    ∀ᵐ y : Phys, ∀ (c : Phys) (a : ℝ), ChartSeparated M c a →
    ∀ (b : ℝ) (η : Phys → ℝ), GreenSmear b η → ‖y - c‖ + b ≤ a →
    let S := Λ.supercell l hl
    ∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E (greenProjection S y) v →
      let W : Phys → ℝ := fun y' =>
        E.spectatorForm (greenProjection S y') v + centreCharge M c / ‖y' - c‖ * ‖v‖ ^ 2
      Integrable (fun t => η t * W (y + t)) ∧ ∫ t, η t * W (y + t) ≤ W y := by
  filter_upwards [ae_not_nucleus M, E.ae_greenRep_nucleus]
    with y hnuc hrep
  intro c a hsep b η hη hy S v hv W
  obtain ⟨hint, hcore⟩ := E.spectatorForm_average_le hsep hη hy hnuc hrep hv
  have hP := integrable_smear_inv_norm hη (y - c)
  have hfun : (fun t => η t * W (y + t)) = fun t =>
      η t * E.spectatorForm (greenProjection S (y + t)) v +
        centreCharge M c * ‖v‖ ^ 2 * (η t / ‖y - c + t‖) := by
    funext t
    have hcy : y + t - c = y - c + t := by abel
    simp only [W, hcy]
    ring
  rw [hfun]
  refine ⟨hint.add (hP.const_mul _), ?_⟩
  rw [integral_add hint (hP.const_mul _), integral_const_mul,
    integral_smear_inv_norm hη (y - c)]
  have e : centreCharge M c * ‖v‖ ^ 2 * (1 / ‖y - c‖ - smearKernel η (y - c)) =
      centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2 -
        centreCharge M c * smearKernel η (y - c) * ‖v‖ ^ 2 := by ring
  simp only [W]
  linarith

end ThermalCrystals.Ground

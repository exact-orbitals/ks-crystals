import ThermalCrystals.Ground.CrossRadiusStatements

/-!
# Extraction (9), counting layer: the mass of the hole set

For a measurable patch `V` and a measurable hole `W` of the supercell torus, the tagged column of a
ground ensemble satisfies

  `(∫_V ‖1_{some spectator in W} F(z)‖² dz)² ≤ E[N_V²] · E[N_W]`,

with `E[N_W] = ∫_W ‖F(z)‖² dz`. This is the column law, tag symmetry and the Cauchy–Schwarz
inequality for the ground configuration law. It does not use any analytic input.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Cauchy–Schwarz for nonnegative extended-real functions, in squared form. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    (by constructor <;> norm_num) hf hg
  have h2 : (∫⁻ x, f x * g x ∂μ) ^ 2 ≤
      ((∫⁻ x, f x ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) * (∫⁻ x, g x ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ))) ^ 2 :=
    pow_le_pow_left' h 2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1/(2:ℝ))), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  simp

/-- The indicator that some entry of a tagged configuration lies in `W`. -/
def holeInd (W : Set Cell) {n : ℕ} (q : Fin n → Cell × Fin 2) : ℝ≥0∞ :=
  {q : Fin n → Cell × Fin 2 | ∃ i, (q i).1 ∈ W}.indicator 1 q

theorem measurableSet_holeSet {W : Set Cell} (hW : MeasurableSet W) (n : ℕ) :
    MeasurableSet {q : Fin n → Cell × Fin 2 | ∃ i, (q i).1 ∈ W} := by
  have : {q : Fin n → Cell × Fin 2 | ∃ i, (q i).1 ∈ W} = ⋃ i, {q | (q i).1 ∈ W} := by
    ext q; simp
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    hW.preimage (measurable_fst.comp (measurable_pi_apply i))

theorem measurable_holeInd {W : Set Cell} (hW : MeasurableSet W) (n : ℕ) :
    Measurable (holeInd W (n := n)) :=
  measurable_const.indicator (measurableSet_holeSet hW n)

theorem holeInd_sq {W : Set Cell} {n : ℕ} (q : Fin n → Cell × Fin 2) :
    holeInd W q ^ 2 = holeInd W q := by
  unfold holeInd
  by_cases h : q ∈ {q : Fin n → Cell × Fin 2 | ∃ i, (q i).1 ∈ W} <;> simp [h]

theorem holeInd_le_configCountE {W : Set Cell} {N : ℕ} (q : Fin N → Cell × Fin 2) :
    holeInd W q ≤ configCountE W q := by
  classical
  unfold holeInd configCountE
  by_cases h : q ∈ {q : Fin N → Cell × Fin 2 | ∃ i, (q i).1 ∈ W}
  · obtain ⟨i, hi⟩ := id h
    rw [indicator_of_mem h]
    show (1 : ℝ≥0∞) ≤ _
    calc (1 : ℝ≥0∞) = W.indicator (1 : Cell → ℝ≥0∞) (q i).1 := by simp [indicator_of_mem hi]
      _ ≤ _ := Finset.single_le_sum (f := fun i => W.indicator (1 : Cell → ℝ≥0∞) (q i).1)
          (fun _ _ => zero_le) (Finset.mem_univ i)
  · rw [indicator_of_notMem h]; exact zero_le

/-- A spectator hole implies a hole of the full configuration. -/
theorem holeInd_spectators_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} (hl : 1 ≤ l)
    {W : Set Cell} (c : Fin (M.q * l ^ 3) → Cell × Fin 2) :
    holeInd W (fun k : Fin (spectators M l) =>
      c (Fin.cast (particles_succ M hl).symm k.succ)) ≤
      holeInd W c := by
  unfold holeInd
  by_cases h : (fun k : Fin (spectators M l) =>
      c (Fin.cast (particles_succ M hl).symm k.succ)) ∈
        {q : Fin (spectators M l) → Cell × Fin 2 | ∃ i, (q i).1 ∈ W}
  · obtain ⟨i, hi⟩ := id h
    rw [indicator_of_mem h]
    rw [indicator_of_mem (show c ∈ {q : Fin (M.q * l ^ 3) → Cell × Fin 2 | ∃ i, (q i).1 ∈ W} from
      ⟨_, hi⟩)]
    exact le_rfl
  · rw [indicator_of_notMem h]; exact zero_le

theorem holeInd_perm {W : Set Cell} {N : ℕ} (σ : Equiv.Perm (Fin N))
    (c : Fin N → Cell × Fin 2) : holeInd W (c ∘ σ) = holeInd W c := by
  unfold holeInd
  have : (c ∘ σ) ∈ {q : Fin N → Cell × Fin 2 | ∃ i, (q i).1 ∈ W} ↔
      c ∈ {q : Fin N → Cell × Fin 2 | ∃ i, (q i).1 ∈ W} := by
    constructor
    · rintro ⟨i, hi⟩; exact ⟨σ i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨σ.symm i, by simpa using hi⟩
  by_cases h : c ∈ {q : Fin N → Cell × Fin 2 | ∃ i, (q i).1 ∈ W}
  · rw [indicator_of_mem h, indicator_of_mem (this.2 h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.1 h'))]

/-- For a function of an `L²` space, `∫⁻ ‖f‖ₑ² = ‖f‖ₑ²`. -/
theorem lintegral_eNorm_sq_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μ = ‖f‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) (by norm_num)
    (Lp.aestronglyMeasurable f)
  simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat] at h
  rw [Lp.eNorm_def]
  simpa using h.symm

section Cell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The expected number of particles in `W` is the column mass over `W`. -/
theorem GroundCell.lintegral_configCountE (E : GroundCell M l hl) {W : Set Cell}
    (hW : MeasurableSet W) :
    ∫⁻ c, configCountE W c ∂E.configurationLaw =
      ∫⁻ z in W, ‖E.column z‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) := by
  have h := E.lintegral_columnFun_spectators
    (g := fun z (_ : Fin (spectators M l) → Cell × Fin 2) => W.indicator (1 : Cell → ℝ≥0∞) z)
    ((measurable_const.indicator hW).comp measurable_fst)
  have hsym := E.countBound_tag_symm hW (Φ := fun _ => 1) measurable_const (fun _ _ => rfl)
    (tagSlot (particles_succ M hl))
  simp only [mul_one] at hsym
  have hL : ∫⁻ z, ∫⁻ p, W.indicator (1 : Cell → ℝ≥0∞) z * ‖E.columnFun z p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) =
      ∫⁻ z in W, ‖E.column z‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) := by
    rw [← lintegral_indicator hW]
    refine lintegral_congr_ae ?_
    filter_upwards [E.ae_eNorm_sq_column] with z hz
    rw [lintegral_const_mul' _ _ (by by_cases hz : z ∈ W <;> simp [hz]), ← hz]
    by_cases hzW : z ∈ W <;> simp [hzW]
  rw [← hL, h, hsym]

/-- **Hole mass.** The squared mass of the tagged column on a patch `V`, restricted to
configurations with a spectator in `W`, is at most `E[N_V²] · E[N_W]`. -/
theorem GroundCell.holeMass_sq_le (E : GroundCell M l hl) {V W : Set Cell}
    (hV : MeasurableSet V) (hW : MeasurableSet W) :
    (∫⁻ z, ∫⁻ p, (V.indicator (1 : Cell → ℝ≥0∞) z * holeInd W p.2.2) * ‖E.columnFun z p‖ₑ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl)) ^ 2 ≤
      (∫⁻ c, configCountE V c ^ 2 ∂E.configurationLaw) *
        ∫⁻ c, configCountE W c ∂E.configurationLaw := by
  have hg : Measurable (Function.uncurry fun (z : Cell)
      (q : Fin (spectators M l) → Cell × Fin 2) =>
        V.indicator (1 : Cell → ℝ≥0∞) z * holeInd W q) :=
    ((measurable_const.indicator hV).comp measurable_fst).mul
      ((measurable_holeInd hW _).comp measurable_snd)
  have hΦ : Measurable (holeInd W (n := M.q * l ^ 3)) := measurable_holeInd hW _
  have hsym := E.countBound_tag_symm hV (Φ := holeInd W) hΦ (fun σ c => holeInd_perm σ c)
    (tagSlot (particles_succ M hl))
  have hstep : (∫⁻ z, ∫⁻ p, (V.indicator (1 : Cell → ℝ≥0∞) z * holeInd W p.2.2) *
        ‖E.columnFun z p‖ₑ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)
        ∂cellMeasure (Λ.supercell l hl)) ≤
      ∫⁻ c, configCountE V c * holeInd W c ∂E.configurationLaw := by
    rw [E.lintegral_columnFun_spectators hg, ← hsym]
    gcongr with c
    exact holeInd_spectators_le hl c
  refine (pow_le_pow_left' hstep 2).trans ?_
  refine (lintegral_mul_sq_le ((measurable_configCountE hV).aemeasurable)
    hΦ.aemeasurable).trans ?_
  gcongr with c
  rw [holeInd_sq]
  exact holeInd_le_configCountE c

end Cell


theorem haarCircle_ball_le (x : UnitAddCircle) {r : ℝ} :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) (Metric.ball x r) ≤
      ENNReal.ofReal (2 * r) := by
  have h1 : (volume : Measure UnitAddCircle) (Metric.closedBall x r) =
      ENNReal.ofReal (min 1 (2 * r)) := AddCircle.volume_closedBall 1 r
  have h2 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  rw [h2] at h1
  calc _ ≤ (AddCircle.haarAddCircle : Measure UnitAddCircle) (Metric.closedBall x r) :=
        measure_mono Metric.ball_subset_closedBall
    _ = _ := h1
    _ ≤ _ := ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem μcell_ball_le (w : Cell) {r : ℝ} (hr : 0 < r) :
    μcell (Metric.ball w r) ≤ ENNReal.ofReal (2 * r) ^ 3 := by
  rw [ball_pi w hr, μcell, Measure.pi_pi]
  calc ∏ i : Fin 3, (AddCircle.haarAddCircle : Measure UnitAddCircle) (Metric.ball (w i) r)
      ≤ ∏ i : Fin 3, ENNReal.ofReal (2 * r) :=
        Finset.prod_le_prod fun i _ => haarCircle_ball_le _
    _ = _ := by simp

section Cell2

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **Expected count in a small cell ball.** Under a density ceiling `B`, the expected number
of particles in the supercell ball of radius `r` about `cc` is at most `B (l³ vol Λ) (2r)³`. -/
theorem GroundCell.lintegral_configCountE_ball_le (E : GroundCell M l hl) {u : Cell → ℝ}
    (hu : E.IsDensity u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) (cc : Cell) {r : ℝ} (hr : 0 < r) :
    ∫⁻ c, configCountE (Metric.ball cc r) c ∂E.configurationLaw ≤
      ENNReal.ofReal (B * ((l : ℝ) ^ 3 * Λ.vol) * (2 * r) ^ 3) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [E.lintegral_configCountE Metric.isOpen_ball.measurableSet]
  have hae : ∀ᵐ z ∂cellMeasure (Λ.supercell l hl), ‖E.column z‖ₑ ^ 2 ≤ ENNReal.ofReal B := by
    filter_upwards [hu.column_ae] with z hz
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hz]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB _))
  calc ∫⁻ z in Metric.ball cc r, ‖E.column z‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl)
      ≤ ∫⁻ z in Metric.ball cc r, ENNReal.ofReal B ∂cellMeasure (Λ.supercell l hl) :=
        lintegral_mono_ae (ae_restrict_of_ae hae)
    _ = ENNReal.ofReal B * cellMeasure (Λ.supercell l hl) (Metric.ball cc r) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal ((l : ℝ) ^ 3 * Λ.vol) *
          ENNReal.ofReal (2 * r) ^ 3) := by
        gcongr
        rw [cellMeasure_apply, supercell_volume]
        exact mul_le_mul' le_rfl (μcell_ball_le cc hr)
    _ = _ := by
        have h3 : 0 ≤ (l : ℝ) ^ 3 * Λ.vol := by
          have := vol_pos Λ
          positivity
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul h3,
          ← ENNReal.ofReal_mul hB0]
        ring_nf

end Cell2

end ThermalCrystals.Ground

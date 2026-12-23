module

public import ThermalCrystals.Ground.OneHoleRegularity
public import ThermalCrystals.Ground.OneHoleTraceEvent
public import ThermalCrystals.Ground.ChartSourceField
public import ThermalCrystals.Ground.ColumnLawIntegrals
public import ThermalCrystals.Ground.ColumnLaw

/-! # Half of the normalized trace has a bounded restored field

The event on which the restored field energy exceeds `K D ^ 3` has small mass under the harmonic
trace: moving the tag back into a small ball changes the field by a bounded amount, and the ground
expectation of the field energy is at most a constant times `D ^ 3`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.Transport
open Interacting Spectator SmoothMultiplier FieldWeightedJets

/-- If the vector is not small and the bad event has mass at most half of the square of the lower
bound, the normalized vector gives the good event mass at least one half. -/
private theorem retained_half_of_event {S : Lattice} {n : ℕ} (z : ColumnSpace S n)
    {κ T : ℝ} (hκ : 0 < κ) (hz : κ ≤ ‖z‖) {F : SectorConfig n → ℝ} (hF : Measurable F)
    (h : (∫⁻ p in {p : ColumnIndex n | T < F p.2.2}, ‖z p‖ₑ ^ 2 ∂columnMeasure S n) ≤
      ENNReal.ofReal (κ ^ 2 / 2)) :
    ENNReal.ofReal (1 / 2) ≤ columnLaw S (normalizeColumn z) {q | F q ≤ T} := by
  let μ := columnLaw S (normalizeColumn z)
  let A := {q | F q ≤ T}
  have hA : MeasurableSet A := measurableSet_le hF measurable_const
  have hq : Measurable fun p : ColumnIndex n => p.2.2 := measurable_snd.comp measurable_snd
  have hu : μ univ = 1 := by
    have hz' : z ≠ 0 := norm_pos_iff.mp (hκ.trans_le hz)
    dsimp only [μ]
    rw [columnLaw_univ, norm_normalizeColumn hz', one_pow, ENNReal.ofReal_one]
  have hbad : μ Aᶜ ≤ ENNReal.ofReal (1 / 2) := by
    have hi : (‖z‖⁻¹ : ℝ) ^ 2 ≤ (κ ^ 2)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hκ) (pow_le_pow_left₀ hκ.le hz 2)
    have hpre : (fun p : ColumnIndex n => p.2.2) ⁻¹' Aᶜ = {p | T < F p.2.2} := by
      ext p
      simp only [A, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_le]
    change jetColumnLaw S (normalizeColumn z) Aᶜ ≤ _
    rw [normalizeColumn, jetColumnLaw_smul_real, smul_apply, smul_eq_mul, jetColumnLaw,
      Measure.map_apply hq hA.compl, withDensity_apply _ (hq hA.compl), hpre]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hi) h).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := 1 / 2))).mp
  calc
    _ = μ A + μ Aᶜ := by
      rw [measure_add_measure_compl hA, hu,
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    _ ≤ _ := add_le_add le_rfl hbad

/-- If the harmonic trace has norm at least `κ`, then at least half of the normalized trace lies
where the restored field energy is at most `K D ^ 3`. The constant `K` and the smallest size do not
depend on `D ≥ 1`, on the ground ensemble or on the component of the trace. -/
theorem restoredField_half_mass {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ)
    (η : NeutralSmear) {s a : ℝ} (hη : GreenSmear a η.profile) (hs : 0 < s)
    (hsep : ∀ m : Fin 3 → ℤ, m ≠ 0 → 8 * s < ‖fromCoord Λ (fun i => (m i : ℝ))‖)
    (ha : 2 * a ≤ s) (ha2 : a ≤ 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (i : Fin (2 * k + 1)),
      let S := Λ.supercell l hl
      let z := oneHoleMaskedTrace E c Z δ k i
      κ ≤ ‖z‖ → ∀ D : ℝ, 1 ≤ D → ChartFits S (2 * D) →
        ENNReal.ofReal (1 / 2) ≤ columnLaw S (normalizeColumn z) {q |
          CubePartition.fieldEnergy (closedBall 0 (2 * D + a))
            (smearChart S E.cell.green η
              (chargeList M hl (tagJoin (particles_succ M hl) ((reducePosition S c, 0), q)))
              (toCoord S c)) ≤ K * D ^ 3} := by
  have hd : 4 * a < 4 * a + 1 := by linarith
  obtain ⟨R₀, C, L, hR₀, hC, hEvent⟩ := oneHole_trace_event_le M c hc hδ k
  obtain ⟨C₁, hfield⟩ := ball_field_of_collar
    (ground_field_of_green M η hη hs hsep ha (isCompact_closedBall 0 2))
  obtain ⟨b, hb, hshort⟩ := short_kernel_uniform_data Λ η hη hs hsep ha
  have ha0 : 0 < a := hη.radius_pos
  obtain ⟨r, hr, hrR, hrC⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ R₀ ∧ C * r ^ 3 ≤ κ ^ 2 / 4 := by
    let t := κ ^ 2 / (4 * (C + 1))
    have ht : 0 < t := by positivity
    let r := min R₀ (min 1 t)
    have hr : 0 < r := lt_min hR₀ (lt_min zero_lt_one ht)
    have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hrt : r ≤ t := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨r, hr, min_le_left _ _, ?_⟩
    calc
      C * r ^ 3 ≤ (C + 1) * t := mul_le_mul (by linarith)
        ((pow_le_of_le_one hr.le hr1 (by norm_num)).trans hrt) (by positivity) (by positivity)
      _ = κ ^ 2 / 4 := by dsimp only [t]; field_simp
  let U := max C₁ 0
  let B := C / r ^ (2 * k + 3) * (4 * U * (2 + a) ^ 3)
  have hU : 0 ≤ U := le_max_right _ _
  have hB : 0 ≤ B := by positivity
  let K := 1 + 96 * Real.pi * b + 4 * B / κ ^ 2
  have hK : 0 < K := by positivity
  refine ⟨K, L, hK, ?_⟩
  intro l hl hL E i S z hz D hD hfit
  let G := E.cell.green
  have hG : IsPeriodicGreen S G := E.cell.green_eq
  let hN := particles_succ M hl
  let R := 2 * D + a
  let T := K * D ^ 3
  let F (X : SectorConfig (M.q * l ^ 3)) := CubePartition.fieldEnergy (closedBall 0 R)
    (smearChart S G η (chargeList M hl X) (toCoord S c))
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD
  have hT : 0 < T := by positivity
  have hF : Measurable F := fieldEnergy_measurable_chargeList M η hl hG c 0 R
  have hFc : Measurable fun q : SectorConfig (spectators M l) =>
      F (tagJoin hN ((reducePosition S c, 0), q)) :=
    hF.comp ((tagJoin hN).measurable.comp (measurable_const.prodMk measurable_id))
  refine retained_half_of_event z hκ hz hFc ?_
  have hself (v : Cell) : CubePartition.fieldEnergy (closedBall 0 R)
      (smearChart S G η [((-1 : ℝ), v)] (toCoord S c)) ≤ 4 * Real.pi * b := by
    refine (single_source_fieldEnergy_le_of_chartFits (b := D / 4)
      (by rwa [show 8 * (D / 4) = 2 * D by ring]) (by dsimp only [R]; linarith)
      hG η (-1) v (toCoord S c) 0).trans ?_
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
    exact mul_le_mul_of_nonneg_left (hshort l hl G hG).1 (by positivity)
  have hTb : 96 * Real.pi * b ≤ T := by
    have h1 : 96 * Real.pi * b ≤ K := by
      dsimp only [K]
      linarith [show 0 ≤ 4 * B / κ ^ 2 by positivity]
    exact h1.trans (le_mul_of_one_le_right hK.le hD3)
  have hMean : (∫⁻ X, ENNReal.ofReal (F X) ∂E.configurationLaw) ≤
      ENNReal.ofReal (U * (2 + a) ^ 3 * D ^ 3) := by
    refine (hfield R (by dsimp only [R]; linarith) l hl E.toStateMixture ⟨E, rfl⟩ (toCoord S c) 0).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hRD : R ≤ (2 + a) * D := by
      dsimp only [R]
      linarith [le_mul_of_one_le_right ha0.le hD]
    calc
      C₁ * R ^ 3 ≤ U * ((2 + a) * D) ^ 3 := by
        have hR0 : 0 ≤ R := by dsimp only [R]; linarith
        exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hR0 hRD 3) (by positivity) hU
      _ = _ := by ring
  have h := hEvent l hl hL E i (A := {p | T < F (tagJoin hN ((reducePosition S c, 0), p.2.2))})
    (Φ := fun X => ENNReal.ofReal (4 / T) * ENNReal.ofReal (F X))
    (measurableSet_lt measurable_const (hFc.comp (measurable_snd.comp measurable_snd)))
    (hF.ennreal_ofReal.const_mul _)
    (fun σ X => by
      change ENNReal.ofReal (4 / T) * ENNReal.ofReal (CubePartition.fieldEnergy _
        (fullSmearChart E.cell η (X ∘ σ) (toCoord S c))) = _
      rw [fullSmearChart_perm]
      rfl)
    r hr hrR (by
      intro p hp x _
      have hp' : T < F (tagJoin hN ((reducePosition S c, 0), p.2.2)) := hp
      have hmove := fieldEnergy_move_tag_le M η hl hG (toCoord S c)
        (isCompact_closedBall (0 : Phys) R) (reducePosition S c) (reducePosition S (c + x)) 0 p.2.1 p.2.2
      change F _ ≤ 3 * F _ + _ + _ at hmove
      have h4 : T ≤ 4 * F (tagJoin hN ((reducePosition S (c + x), p.2.1), p.2.2)) := by
        linarith [hself (reducePosition S c), hself (reducePosition S (c + x))]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rwa [div_mul_eq_mul_div, one_le_div hT])
  refine h.trans ?_
  rw [lintegral_const_mul _ hF.ennreal_ofReal]
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hMean))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hBK : C / r ^ (2 * k + 3) * (4 / T * (U * (2 + a) ^ 3 * D ^ 3)) = B / K := by
    dsimp only [B, T]
    field_simp
  have hBκ : B / K ≤ κ ^ 2 / 4 := by
    rw [div_le_iff₀ hK]
    have h1 : 4 * B / κ ^ 2 ≤ K := by
      dsimp only [K]
      linarith [show 0 ≤ 96 * Real.pi * b by positivity]
    calc
      B = κ ^ 2 / 4 * (4 * B / κ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [hBK]
  linarith

end ThermalCrystals.Ground.Transport

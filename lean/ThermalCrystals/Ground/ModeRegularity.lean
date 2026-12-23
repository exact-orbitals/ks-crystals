module

public import ThermalCrystals.Ground.ModeStart
public import ThermalCrystals.Ground.TailDerivatives

/-!
# The part of degree `d` of the column in the cusp gauge

Near the two tags the part of degree `d`, in the gauge `exp (κ_d ‖x‖)`, has `d + 4` derivatives in
the first tag and two in the second, or `d + 3` and three, and `d + 3` and two with values in the
form space. No weight is needed. The bounds of the induction give `d + 2` derivatives, and the
energy step is used twice, each time with the next mask.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

section Masks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {K K' : H →L[ℝ] H} {v : Column 6 H} {J d : ℕ} {ρ σ B c : ℝ}

/-- The bounds under a mask give the bounds under every mask that factors through it. -/
theorem TailState.factor (h : TailState K v J d ρ σ B) (A : H →L[ℝ] H) (hc : 0 ≤ c) (hA : ‖A‖ ≤ c)
    (split : ∀ f, K' f = A (K f)) : TailState K' v J d ρ σ (c * B) := by
  have eq : maskedTail K' d v = fun z => A (maskedTail K d v z) := funext fun z => split _
  refine ⟨eq ▸ h.order.fibre A hc hA, fun a ha ha' => ?_, fun hJ => eq ▸ (h.ball hJ).fibre A hc hA⟩
  obtain ⟨f, weak, bound⟩ := h.top a ha ha'
  have loc : LocallyL2 (punctured ρ σ) f := by
    simp only [← zpow_natCast] at bound
    exact bound.locallyL2_of_weight
  refine ⟨fun z => A (f z), eq ▸ weak.fibre h.order.locallyL2 loc A, ?_⟩
  simpa only [map_smul] using bound.fibre A hc hA

end Masks

section System

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ}
  {ρ σ c M κ ζ Z : ℝ} {w : energyGraph 6 I}

/-- The point of the axis of the first tag with the same second tag. -/
def axisPoint (z : Euclid 6) : Euclid 6 := jointTagCoords.symm (0, tagY z)

theorem tagX_axisPoint (z : Euclid 6) : tagX (axisPoint z) = 0 := tagX_jointTagCoords_symm _ _

theorem tagY_axisPoint (z : Euclid 6) : tagY (axisPoint z) = tagY z := tagY_jointTagCoords_symm _ _

/-- The part of degree `d` of the regular potential times the column, without the potential on the
axis `x = 0`. -/
def TwoTagSystem.forcing (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ) (z : Euclid 6) : H :=
  S.regularMode d z - S.regularField (axisPoint z) (energyValue I (modeEnergy I d w) z)

/-- The potential on the axis times the part of degree `d`. It has as many derivatives as that part
under the coarser mask. -/
theorem TwoTagSystem.axis_bound (S : TwoTagSystem I N K L R ρ ρ c M κ ζ Z w) (hρ : 0 < ρ)
    (hM : 0 ≤ M) {j d p s : ℕ} (hj : j < L) (hR : p + s + 1 ≤ R) {r B : ℝ} (hr : r ≤ ρ)
    (hB : 0 ≤ B) {χ : Cutoff 6} (one : ∀ z ∈ tagBall ρ ρ, χ z = 1)
    (h : JetBound (tagBall r r) (tagOrder p s) B
      fun z => K j (energyValue I (gaugedMode I d Z χ w) z)) :
    JetBound (tagBall r r) (tagOrder p s) (2 ^ (p + s + 1) * (M * B)) fun z =>
      gauge (Z / (d + 1)) z •
        K (j + 1) (S.regularField (axisPoint z) (energyValue I (modeEnergy I d w) z)) := by
  have openU := isOpen_tagBall r r
  have sub := tagBall_mono hr hr
  obtain ⟨m, T, hm, -, only, value⟩ := ((S.regular j hj).lower hR).hadamard
  have axis (z) (hz : z ∈ tagBall r r) : axisPoint z ∈ tagBall ρ ρ :=
    ⟨by rwa [tagX_axisPoint, norm_zero], by rw [tagY_axisPoint]; exact (sub hz).2⟩
  have total := h.field openU hM hB ⟨fun c hc => (hm.cont c hc).mono sub,
    fun c hc z hz => hm.bound c hc z (sub hz), fun i c hc z hz => hm.deriv i c hc z (sub hz)⟩
    fun c hc => by
      rw [← orderX_add_orderY]
      exact (add_le_add hc.1 hc.2).trans (Nat.le_succ _)
  refine total.congr (zero_mem_tagOrder p s) openU ?_
  filter_upwards [gaugedMode_ae one d Z w] with z h₁ hz
  have h₂ : S.regularFamily j 0 (axisPoint z) = m 0 z := by
    rw [value _ (axis z hz), tagX_axisPoint]
    simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact only 0 _ _ (tagY_axisPoint z)
  rw [S.regular_mask j hj _ (axis z hz), h₂, h₁ (sub hz), map_smul, map_smul]

/-- A later mask factors through an earlier one. -/
theorem TwoTagSystem.factor (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (hc : 0 ≤ c) (j k : ℕ)
    (hk : j + k ≤ L) : ∃ A : H →L[ℝ] H, ‖A‖ ≤ (1 + c) ^ k ∧ ∀ f, K (j + k) f = A (K j f) := by
  induction k with
  | zero => exact ⟨.id ℝ H, by simpa only [pow_zero] using ContinuousLinearMap.norm_id_le,
      fun f => rfl⟩
  | succ k ih =>
    obtain ⟨A, hA, eq⟩ := ih (by omega)
    have mask := S.mask (j + k) (by omega)
    refine ⟨mask.factor.comp A, ?_, fun f => (mask.split f).trans (congrArg _ (eq f))⟩
    rw [pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (mask.factor_norm.trans (by linarith)) hA (norm_nonneg _) (by linarith))

end System

/-- The bounds of the induction for all orders `J ≤ d + 2` and all degrees `e ≤ d + 1`, under one
mask. -/
theorem exists_start_bound.{u, v} (d : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (c M κ ζ Z : ℝ)
    (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ} {w : energyGraph 6 I}
      (_ : TwoTagSystem I N K L R r r c M κ ζ Z w), d + 4 ≤ L → 2 * d + 4 ≤ R →
      SquareBound (tagBall r r) B (fun z => K 0 (energyValue I w z)) →
      StartBound (K (d + 4)) (energyValue I w) d (r / 2 ^ (d + 5)) (C * B) := by
  have states (J : ℕ) := exists_tail_state.{u, v} (d + 1) (J + 1) (by omega) hr hr₁ hr c M κ ζ Z
    hc hM
  choose C hC states using states
  have pos (J) : 0 ≤ (1 + c) ^ (d + 4) * C J := mul_nonneg (by positivity) (hC J)
  refine ⟨∑ J ∈ Finset.range (d + 2), (1 + c) ^ (d + 4) * C J, Finset.sum_nonneg fun J _ => pos J,
    ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S hL hR hB J hJ hJd e he
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show J + 1 + 2 ≤ d + 4 by omega)
  have state := states J S (by omega) (by omega) hB e he
  obtain ⟨A, hA, split⟩ := S.factor hc (J + 1 + 2) k (by omega)
  rw [← hk] at split
  have hB₀ : 0 ≤ B := hB.1
  have radius : r / 2 ^ (d + 5) ≤ r / 2 ^ (J + 1 + 3) :=
    div_le_div_of_nonneg_left hr.le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  refine (state.factor A (by positivity) hA split).mono radius radius ?_
  have le : (1 + c) ^ k ≤ (1 + c) ^ (d + 4) := pow_le_pow_right₀ (by linarith) (by omega)
  have single := Finset.single_le_sum (fun J _ => pos J)
    (Finset.mem_range.mpr (show J < d + 2 by omega))
  calc (1 + c) ^ k * (C J * B) ≤ (1 + c) ^ (d + 4) * (C J * B) :=
        mul_le_mul_of_nonneg_right le (mul_nonneg (hC J) hB₀)
    _ = (1 + c) ^ (d + 4) * C J * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right single hB₀

/-- **The last two gains.** In the cusp gauge the part of degree `d` has `d + 4` derivatives in
the first tag and two in the second, `d + 3` and three, and `d + 3` and two with values in the
form space. Its source has `d + 2` and two. The constants depend only on the constants of the
system. -/
theorem exists_mode_regularity.{u, v} (d : ℕ) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hr₁ : r₁ ≤ 1) (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ} {w : energyGraph 6 I}
      (S : TwoTagSystem I N K L R r₁ r₁ c M κ ζ Z w), d + 6 ≤ L → 2 * d + 5 ≤ R →
      StartBound (K (d + 4)) (energyValue I w) d r₁ B →
      EnergyJets I (tagBall r₀ r₀) (d + 3) (C * B)
        (modeColumn (K (d + 6)) d Z (energyValue I w)) ∧
      JetBound (tagBall r₀ r₀) (tagOrder (d + 2) 2) (C * B)
        (fun z => gauge (Z / (d + 1)) z • K (d + 6) (S.forcing d z)) := by
  obtain ⟨b, hb, hb'⟩ := exists_between hr
  obtain ⟨a, ha, ha'⟩ := exists_between hb
  have pos := hr₀.trans ha
  obtain ⟨C, hC, start⟩ := exists_mode_start.{u, v} d (pos.trans ha') hb' hr₁ M Z hM
  obtain ⟨C₁, hC₁, one⟩ := exists_mode_step.{u, v} d (d + 1) (by omega) pos pos ha' ha'
    (hb'.le.trans hr₁) c κ ζ Z hc
  obtain ⟨C₂, hC₂, two⟩ := exists_mode_step.{u, v} d (d + 2) le_rfl hr₀ hr₀ ha ha
    ((ha'.trans hb').le.trans hr₁) c κ ζ Z hc
  obtain ⟨χ, -, -, -, -, -, -, near, -⟩ := exists_product_cutoff (hr₀.trans hr) (hr₀.trans hr)
    (lt_add_one r₁) (lt_add_one r₁)
  refine ⟨C₂ * ((C₁ + c) * C) + (c * C + 2 ^ (d + 2 + 2 + 1) * (M * (C₁ * C))), by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S hL hR h
  have hB : 0 ≤ C * B := mul_nonneg hC h.nonneg
  have sub₁ := tagBall_mono ha'.le ha'.le
  have sub₂ := tagBall_mono hb'.le hb'.le
  have sub₀ := tagBall_mono ha.le ha.le
  have lower (p s) := isLowerSet_tagOrder p s
  obtain ⟨column, regular⟩ := start S near (d + 4) (by omega) hR h
  have first := one S (fun z hz => near z (sub₂ hz)) (d + 4) (by omega) sub₂ column
    (regular.mono subset_rfl (lower _ _) (tagOrder_mono (by omega) le_rfl) le_rfl)
  have mask := S.mask (d + 5) (by omega)
  have regular' : JetBound (tagBall b b) (tagOrder (d + 2) 2) (c * (C * B))
      fun z => gauge (Z / (d + 1)) z • K (d + 6) (S.regularMode d z) := by
    have := regular.fibre mask.factor hc mask.factor_norm
    simp only [map_smul, ← mask.split] at this
    exact this
  have second := two S (fun z hz => near z (sub₂ (sub₁ hz))) (d + 5) (by omega) (sub₁.trans sub₂)
    (B := (C₁ + c) * (C * B))
    (first.first.mono subset_rfl (lower _ _) subset_rfl (by nlinarith [mul_nonneg hc hB]))
    (regular'.mono sub₁ (lower _ _) subset_rfl (by nlinarith [mul_nonneg hC₁ hB]))
  have axis := S.axis_bound (d := d) (p := d + 2) (s := 2) (hr₀.trans hr) hM (j := d + 5)
    (by omega) (by omega) (ha'.trans hb').le (mul_nonneg hC₁ hB) near
    (first.first.mono subset_rfl (lower _ _) (tagOrder_mono (by omega) le_rfl) le_rfl)
  have rest₁ : 0 ≤ C₂ * ((C₁ + c) * (C * B)) := by positivity
  have rest₂ : 0 ≤ 2 ^ (d + 2 + 2 + 1) * (M * (C₁ * (C * B))) := by positivity
  have rest₃ : 0 ≤ c * (C * B) := by positivity
  constructor
  · refine (second.congr (isOpen_tagBall r₀ r₀) ?_).mono subset_rfl (by nlinarith)
    exact (masked_gaugedMode near d Z w (K (d + 6))).mono fun z h hz =>
      (h (sub₂ (sub₁ (sub₀ hz)))).symm
  · refine (((regular'.mono sub₁ (lower _ _) subset_rfl le_rfl).sub axis).mono sub₀ (lower _ _)
      subset_rfl (by nlinarith)).congr (zero_mem_tagOrder _ _) (isOpen_tagBall r₀ r₀)
        (.of_forall fun z _ => ?_)
    rw [TwoTagSystem.forcing, map_sub, smul_sub]

/-- The regularity of the part of degree `d` for a system on the ball of radius `r`, from the `L²`
norm of the column under the first mask. -/
theorem exists_system_mode.{u, v} (d : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (c M κ ζ Z : ℝ)
    (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ} {w : energyGraph 6 I}
      (S : TwoTagSystem I N K L R r r c M κ ζ Z w)
      (small : r / 2 ^ (d + 5) ≤ r), d + 6 ≤ L → 2 * d + 5 ≤ R →
      SquareBound (tagBall r r) B (fun z => K 0 (energyValue I w z)) →
      EnergyJets I (tagBall (r / 2 ^ (d + 6)) (r / 2 ^ (d + 6))) (d + 3) (C * B)
        (modeColumn (K (d + 6)) d Z (energyValue I w)) ∧
      JetBound (tagBall (r / 2 ^ (d + 6)) (r / 2 ^ (d + 6))) (tagOrder (d + 2) 2) (C * B)
        (fun z => gauge (Z / (d + 1)) z • K (d + 6) ((S.mono small small).forcing d z)) := by
  have pos : 0 < r / 2 ^ (d + 6) := by positivity
  have lt : r / 2 ^ (d + 6) < r / 2 ^ (d + 5) :=
    div_lt_div_of_pos_left hr (by positivity) (pow_lt_pow_right₀ one_lt_two (by omega))
  have le : r / 2 ^ (d + 5) ≤ 1 := (div_le_self hr.le (one_le_pow₀ one_le_two)).trans hr₁
  obtain ⟨C₁, hC₁, start⟩ := exists_start_bound.{u, v} d hr hr₁ c M κ ζ Z hc hM
  obtain ⟨C₂, hC₂, mode⟩ := exists_mode_regularity.{u, v} d pos lt le c M κ ζ Z hc hM
  refine ⟨C₂ * C₁, by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S small hL hR hB
  rw [mul_assoc]
  exact mode (S.mono small small) hL hR (start S (by omega) (by omega) hB)

end ThermalCrystals.Ground.LiftRegularity

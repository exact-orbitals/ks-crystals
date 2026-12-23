module

public import ThermalCrystals.Ground.ShiftedStressWindow
public import ThermalCrystals.Ground.IntegralOfDerivativeBound
public import ThermalCrystals.Ground.AnnularMomentDefs

/-!
# The energy in a small ball about a nucleus

Let `M_j(t)` be the Gaussian mass of the density about the nucleus at the width `t`, and
`e_j(t) = t² / M_j(t) ∫_{B_t} W_j`. The lower bound for the derivative of the frequency `N_j`
gives `e_j ≥ 0`, a bound for `e_j(ρ)` by the increment of `N_j` between `ρ` and `2ρ`, and
`∫_r^s e_j(t)/t dt ≤ (N_j(s) - N_j(r) + C₀ (s - r)) / κ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology intervalIntegral
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator ColumnChart


variable {Λ : Lattice}

/-- The energy `e_j` is nonnegative for small radii and large `j`, and it is bounded by increments
of the frequency, at one radius and integrated over the radii with the weight `1/t`. -/
theorem annularMoment_energy_facts {M : NeutralMotif Λ}
    (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96))
    (K : ℝ) (hK : heldNucleusConst / a ^ 2 ≤ K) :
    ∃ κ > (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∃ Q > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∀ᶠ j in atTop,
      (∀ t, 0 < t → t ≤ r₂ → 0 ≤ G.heldEnergy c a K j t) ∧
      (∀ ρ, 0 < ρ → 2 * ρ ≤ r₂ → G.heldEnergy c a K j ρ ≤
        Q / κ * (G.freq c j (2 * ρ) - G.freq c j ρ + C₀ * ρ)) ∧
      (∀ r s, 0 < r → r ≤ s → s ≤ r₂ →
        IntervalIntegrable (fun t => G.heldEnergy c a K j t / t) volume r s ∧
        ∫ t in r..s, G.heldEnergy c a K j t / t ≤
          (G.freq c j s - G.freq c j r + C₀ * (s - r)) / κ) := by
  have hND := Classical.choose_spec nuclear_form_lower
  obtain ⟨L₀, hL⟩ := hND.2 (Λ := Λ) ha
  have hK0 : 0 ≤ K := le_trans (div_nonneg (show 0 ≤ heldNucleusConst from hND.1) (sq_nonneg a)) hK
  obtain ⟨Nstar, hN0, r₁, hr₁, m₀, -, hF1⟩ := frequency_bounded M c a ha hsep G hanc
  obtain ⟨κ, hκ, C, hC, r₃, hr₃, hF3⟩ :=
    frequency_form_lower M c a ha hsep G hanc K hK0 1 one_pos
  obtain ⟨Cb, -, hlog⟩ := Ground.mul_log_rpow_le r₃
  set p : ℝ := 3 + 2 * Nstar with hp
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  set Q : ℝ := (2 : ℝ) ^ p with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos two_pos p
  refine ⟨κ, hκ, C + C * Cb, ?_, Q, hQ0, min (min r₁ r₃) (a / 24), by positivity, ?_⟩
  · have : 0 ≤ Cb := by
      have := hlog (min r₃ 1) (by positivity) (min_le_left _ _)
      have h0 : 0 ≤ (min r₃ 1) * (1 + |Real.log (min r₃ 1)|) ^ (8 / 5 : ℝ) := by positivity
      linarith
    positivity
  filter_upwards [hF1, hF3, G.size_tendsto.eventually_ge_atTop L₀] with j h1 h3 hj
  set E := G.ensemble j with hE
  have hpos : ∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ E.shiftedStress c a K (c + x) :=
    ae_shiftedStress_nonneg E c hK ((hL (G.size j) (G.size_pos j) hj E).mono
      fun y hy hyc => (hy c hsep hyc).2)
  have hmpos : ∀ t, 0 < t → 0 < G.mass c j t := fun t ht => G.mass_pos c j ht
  set I : ℝ → ℝ := fun t => ∫ x in ball (0 : Phys) (1 * t), E.shiftedStress c a K (c + x) with hI
  have hIe : ∀ t, G.heldEnergy c a K j t = t ^ 2 / G.mass c j t * I t := by
    intro t; simp [GroundSequence.heldEnergy, hI, hE]
  have hmono : ∀ ρ t, ρ ≤ t → t ≤ a / 24 → 0 ≤ I ρ ∧ I ρ ≤ I t := fun ρ t h1 h2 =>
    shiftedStress_ball_integral_mono E c (by simpa using h1) (by simpa using h2) hpos
  have hlow : ∀ t, 0 < t → t ≤ r₃ → ∀ D, HasDerivAt (G.freq c j) D t →
      κ * t / G.mass c j t * I t - (C + C * Cb) ≤ D := by
    intro t ht ht3 D hD
    have hlow := h3 t ht ht3 D hD
    have hlg := hlog t ht ht3
    have : C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ C * Cb := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlg hC
    linarith
  have hdiff : ∀ t, 0 < t → ∃ D, HasDerivAt (G.freq c j) D t := fun t ht => by
    obtain ⟨D', hD', -⟩ := E.hasDerivAt_frequency_gaussMass c ht
    exact ⟨D', hD'⟩
  refine ⟨fun t ht htr => ?_, fun ρ hρ h2 => ?_, fun r s hr hrs hs => ?_⟩
  · rw [hIe]
    exact mul_nonneg (div_nonneg (sq_nonneg t) (hmpos t ht).le)
      (hmono t t le_rfl (htr.trans (min_le_right _ _))).1
  · have h2r₁ : 2 * ρ ≤ r₁ := h2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2r₃ : 2 * ρ ≤ r₃ := h2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2a : 2 * ρ ≤ a / 24 := h2.trans (min_le_right _ _)
    rw [hIe]
    exact window_mean_value (f := G.freq c j) (m := G.mass c j) (I := I) (ρ := ρ)
      (κ := κ) (C₀ := C + C * Cb) (Q := Q) hρ hκ hQ0
      (fun t ht1 _ => hmpos t (hρ.trans_le ht1))
      (fun t ht1 ht2 => by
        have hs1 : 1 ≤ t / ρ := (one_le_div hρ).2 ht1
        have hs2 : t / ρ ≤ 2 := (div_le_iff₀ hρ).2 (by linarith)
        have hsr : t / ρ * ρ = t := div_mul_cancel₀ t hρ.ne'
        have hd2 := h1.2.1 ρ (t / ρ) hρ hs1 (by rw [hsr]; linarith)
        rw [hsr] at hd2
        have hsp : (t / ρ) ^ p ≤ Q :=
          Real.rpow_le_rpow (by positivity) hs2 hp0
        exact hd2.trans (mul_le_mul_of_nonneg_right hsp (hmpos ρ hρ).le))
      (hmono ρ ρ le_rfl (by linarith)).1
      (fun t ht1 ht2 => (hmono ρ t ht1 (by linarith)).2)
      (fun t ht1 _ => hdiff t (hρ.trans_le ht1))
      (fun t ht1 ht2 D' hD' => hlow t (hρ.trans_le ht1) (by linarith) D' hD')
  · have hs3 : s ≤ r₃ := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hsa : s ≤ a / 24 := hs.trans (min_le_right _ _)
    have hmc : ContinuousOn (G.mass c j) (Icc r s) := fun t ht => by
      have := (E.hasDerivAt_gaussMass c (hr.trans_le ht.1)).continuousAt
      exact this.continuousWithinAt
    have key := energy_integral_le (f := G.freq c j) (m := G.mass c j) (I := I) (r := r) (s := s)
      (κ := κ) (C₀ := C + C * Cb) hrs hr hκ (fun t ht => hmpos t (hr.trans_le ht.1)) hmc
      (fun t ht => (hmono t t le_rfl (ht.2.trans hsa)).1)
      (fun a' ha' b' hb' hab => (by
        have := (hmono a' b' hab (hb'.2.trans hsa)).2
        exact this))
      (fun t ht => hdiff t (hr.trans_le ht.1))
      (fun t ht D hD => hlow t (hr.trans_le ht.1) (ht.2.trans hs3) D hD)
    have hfeq : ∀ t ∈ Icc r s, G.heldEnergy c a K j t / t = t / G.mass c j t * I t := by
      intro t ht
      have ht0 : 0 < t := hr.trans_le ht.1
      rw [hIe]; field_simp
    have hae : (fun t => G.heldEnergy c a K j t / t) =ᵐ[volume.restrict (Set.uIoc r s)]
        fun t => t / G.mass c j t * I t := by
      rw [uIoc_of_le hrs]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hfeq t ⟨ht.1.le, ht.2⟩
    refine ⟨key.1.congr_ae hae.symm, ?_⟩
    rw [intervalIntegral.integral_congr (g := fun t => t / G.mass c j t * I t)
      (fun t ht => hfeq t (by rwa [uIcc_of_le hrs] at ht))]
    exact key.2

end ThermalCrystals.Ground

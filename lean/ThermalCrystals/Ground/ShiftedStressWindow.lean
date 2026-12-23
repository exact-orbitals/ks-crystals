module

public import ThermalCrystals.Ground.ColumnBallMass
public import ThermalCrystals.Ground.LocalPoleBound
public import ThermalCrystals.Ground.FrequencyBounds

/-!
# The shifted stress on balls and the window estimate

* `integrableOn_shiftedStress`: the shifted stress `W = S + Z n/|x| + K C` is integrable
  on every ball about the centre. For a large count coefficient it is nonnegative almost everywhere
  near the centre, so its ball integrals increase with the radius.
* `window_mean_value`: a lower bound for the derivative of a frequency on `[ρ, 2ρ]` by the ball
  integral of `W` bounds that integral at radius `ρ` by the increase of the frequency.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open Interacting Spectator ColumnChart

/-! ## Finite-volume facts about the shifted stress -/

section Cell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The shifted stress is integrable on every ball** about the centre:
`x ↦ W(c + x) = S + Z n/|x| + K C` is integrable on `B_ρ(0)` for every `ρ`. It is integrable
against the Gaussian `k_1` (`GroundCell.integrable_countForm_weight` with the cutoff `1`), and
`k_1⁻¹` is bounded on the ball. -/
theorem integrableOn_shiftedStress (E : GroundCell M l hl) (c : Phys) (a K ρ : ℝ) :
    IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρ) := by
  have hw := (E.integrable_countForm_weight c a K one_pos (χ₀ := fun _ => (1 : ℝ))
    continuous_const (fun _ => zero_le_one) (fun _ => le_rfl)).2.2.2
  have hkc : Continuous fun x : Phys => gaussKernel 1 x := by unfold gaussKernel; fun_prop
  have hki : Continuous fun x : Phys => (gaussKernel 1 x)⁻¹ :=
    hkc.inv₀ fun x => (gaussKernel_pos 1 x).ne'
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall (0 : Phys) ρ).exists_bound_of_continuousOn
    hki.continuousOn
  have hb : ∀ᵐ x ∂(volume.restrict (ball (0 : Phys) ρ)), ‖(gaussKernel 1 x)⁻¹‖ ≤ Cb := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hCb x (ball_subset_closedBall hx)
  have h := (hw.integrableOn (s := ball (0 : Phys) ρ)).bdd_mul hki.aestronglyMeasurable hb
  refine h.congr (ae_of_all _ fun x => ?_)
  change (gaussKernel 1 x)⁻¹ * (gaussKernel 1 x * 1 * E.shiftedStress c a K (c + x)) =
    E.shiftedStress c a K (c + x)
  rw [mul_one, ← mul_assoc, inv_mul_cancel₀ (gaussKernel_pos 1 x).ne', one_mul]

/-- The nuclear form bound at the points `c + x` gives `W ≥ 0` almost everywhere on `B_{a/24}(0)`
for every count coefficient `K ≥ D/a²`. -/
theorem ae_shiftedStress_nonneg (E : GroundCell M l hl) (c : Phys) {a D K : ℝ}
    (hK : D / a ^ 2 ≤ K)
    (hN : ∀ᵐ y : Phys, ‖y - c‖ < a / 24 →
      -(D / a ^ 2) * E.chartCount c a y ≤
        E.rellichStress (greenProjection (Λ.supercell l hl) y) +
          centreCharge M c / ‖y - c‖ * E.rellichDensity (greenProjection (Λ.supercell l hl) y)) :
    ∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ E.shiftedStress c a K (c + x) := by
  have hN' := (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae hN
  filter_upwards [hN'] with x hx hxa
  have hy : ‖(c + x) - c‖ < a / 24 := by rwa [add_sub_cancel_left]
  have h1 := hx hy
  have hC0 : 0 ≤ E.chartCount c a (c + x) := countForm_nonneg _ _
  have h2 : D / a ^ 2 * E.chartCount c a (c + x) ≤ K * E.chartCount c a (c + x) :=
    mul_le_mul_of_nonneg_right hK hC0
  unfold GroundCell.shiftedStress
  linarith

/-- The ball integrals of an a.e. nonnegative shifted stress increase with the radius, and are
nonnegative. -/
theorem shiftedStress_ball_integral_mono (E : GroundCell M l hl) (c : Phys) {a K ρ ρ' : ℝ}
    (hρ : ρ ≤ ρ') (hρ' : ρ' ≤ a / 24)
    (hpos : ∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ E.shiftedStress c a K (c + x)) :
    0 ≤ ∫ x in ball (0 : Phys) ρ, E.shiftedStress c a K (c + x) ∧
      ∫ x in ball (0 : Phys) ρ, E.shiftedStress c a K (c + x) ≤
        ∫ x in ball (0 : Phys) ρ', E.shiftedStress c a K (c + x) := by
  have hnn : ∀ s : ℝ, s ≤ a / 24 → ∀ᵐ x ∂(volume.restrict (ball (0 : Phys) s)),
      0 ≤ E.shiftedStress c a K (c + x) := fun s hs => by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hpos] with x hx h
    rw [mem_ball_zero_iff] at hx
    exact h (lt_of_lt_of_le hx hs)
  exact ⟨setIntegral_nonneg_of_ae_restrict (hnn ρ (hρ.trans hρ')),
    setIntegral_mono_set (integrableOn_shiftedStress E c a K ρ') (hnn ρ' hρ')
      (ae_of_all _ fun x hx => ball_subset_ball hρ hx)⟩

end Cell

/-! ## The window estimate -/

/-- **The window estimate** (mean value inequality on `[ρ, 2ρ]`). If on the window the mass `m`
is positive and at most `Q m(ρ)`, the form integral `I` is at least `I(ρ) ≥ 0`, and every
derivative value of `f` at `t` is at least `κ t/m(t) I(t) - C₀`, then
`ρ²/m(ρ) I(ρ) ≤ (Q/κ) (f(2ρ) - f(ρ) + C₀ ρ)`. -/
theorem window_mean_value {f m I : ℝ → ℝ} {ρ κ C₀ Q : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hQ : 0 < Q) (hm : ∀ t, ρ ≤ t → t ≤ 2 * ρ → 0 < m t)
    (hmQ : ∀ t, ρ ≤ t → t ≤ 2 * ρ → m t ≤ Q * m ρ)
    (hI0 : 0 ≤ I ρ) (hI : ∀ t, ρ ≤ t → t ≤ 2 * ρ → I ρ ≤ I t)
    (hdiff : ∀ t, ρ ≤ t → t ≤ 2 * ρ → ∃ D, HasDerivAt f D t)
    (hlow : ∀ t, ρ ≤ t → t ≤ 2 * ρ → ∀ D, HasDerivAt f D t → κ * t / m t * I t - C₀ ≤ D) :
    ρ ^ 2 / m ρ * I ρ ≤ Q / κ * (f (2 * ρ) - f ρ + C₀ * ρ) := by
  have hmρ : 0 < m ρ := hm ρ le_rfl (by linarith)
  set L := κ * ρ / (Q * m ρ) * I ρ - C₀ with hL
  have hLD : ∀ t, ρ ≤ t → t ≤ 2 * ρ → ∀ D, HasDerivAt f D t → L ≤ D := by
    intro t h1 h2 D hD
    have hmt := hm t h1 h2
    have hcoef : κ * ρ / (Q * m ρ) ≤ κ * t / m t := by
      rw [div_le_div_iff₀ (mul_pos hQ hmρ) hmt]
      have := mul_le_mul h1 (hmQ t h1 h2) hmt.le (by linarith)
      nlinarith
    have hc0 : 0 ≤ κ * t / m t := div_nonneg (by nlinarith) hmt.le
    have := hlow t h1 h2 D hD
    have e1 := mul_le_mul_of_nonneg_right hcoef hI0
    have e2 := mul_le_mul_of_nonneg_left (hI t h1 h2) hc0
    linarith
  have hmvt := (convex_Icc ρ (2 * ρ)).mul_sub_le_image_sub_of_le_deriv (f := f) (C := L)
    (fun t ht => by
      obtain ⟨D, hD⟩ := hdiff t ht.1 ht.2
      exact hD.continuousAt.continuousWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      obtain ⟨D, hD⟩ := hdiff t ht'.1 ht'.2
      exact hD.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      obtain ⟨D, hD⟩ := hdiff t ht'.1 ht'.2
      rw [hD.deriv]
      exact hLD t ht'.1 ht'.2 D hD)
    ρ ⟨le_rfl, by linarith⟩ (2 * ρ) ⟨by linarith, le_rfl⟩ (by linarith)
  have hmain : κ * ρ ^ 2 / (Q * m ρ) * I ρ ≤ f (2 * ρ) - f ρ + C₀ * ρ := by
    have e : L * (2 * ρ - ρ) = κ * ρ ^ 2 / (Q * m ρ) * I ρ - C₀ * ρ := by
      rw [hL]; field_simp; ring
    linarith
  have e : ρ ^ 2 / m ρ * I ρ = Q / κ * (κ * ρ ^ 2 / (Q * m ρ) * I ρ) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hmain (div_nonneg hQ.le hκ.le)

end ThermalCrystals.Ground

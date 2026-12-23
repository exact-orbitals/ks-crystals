module

public import ThermalCrystals.Ground.AveragedRotationAnnulus
public import ThermalCrystals.Ground.NucleiCount

/-! # Mass, density and charge bounds on the annulus -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport


/-- The total charge of the nuclei in a ball of radius `3 * D` is at most a constant times
`D ^ 3`. -/
theorem nucleiBall_charge_le_cubic {Λ : Lattice} (M : NeutralMotif Λ) :
    ∃ Ccharge ≥ (0 : ℝ), ∀ (c : Phys) (D : ℝ), 1 ≤ D →
      (∑ p ∈ nucleiBall M c (3 * D), M.charge p.1) ≤ Ccharge * D ^ 3 := by
  classical
  let := M.fintypeSite
  let r := greenInjectivityRadius Λ
  have hr : 0 < r := (greenInjectivityRadius_spec Λ).1
  have hq : 0 ≤ (M.q : ℝ) := by exact_mod_cast M.q_pos.le
  refine ⟨M.q * ((3 + r) / r) ^ 3, by positivity, fun c D hD => ?_⟩
  let f := fun p : (_ : M.Site) × (Fin 3 → ℤ) =>
    ENNReal.ofReal (M.charge p.1) *
      (closedBall c (3 * D)).indicator (1 : Phys → ℝ≥0∞) (crystalNucleus M p)
  have hzero (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : p ∉ nucleiBall M c (3 * D)) :
      f p = 0 := by
    have hp' : crystalNucleus M p ∉ closedBall c (3 * D) := fun h =>
      hp (mem_nucleiBall.mpr (by simpa only [mem_closedBall, dist_eq_norm] using h))
    simp [f, indicator_of_notMem hp']
  have heq : nucleiCount M (closedBall c (3 * D)) =
      ENNReal.ofReal (∑ p ∈ nucleiBall M c (3 * D), M.charge p.1) := by
    calc
      _ = ∑ σ : M.Site, ∑' n : Fin 3 → ℤ, f ⟨σ, n⟩ := by
        unfold nucleiCount
        simp only [f, ENNReal.tsum_mul_left]
      _ = ∑' σ : M.Site, ∑' n : Fin 3 → ℤ, f ⟨σ, n⟩ := (tsum_fintype _).symm
      _ = ∑' p, f p := (tsum_sigma' f).symm
      _ = ∑ p ∈ nucleiBall M c (3 * D), f p := tsum_eq_sum hzero
      _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun p _ => (M.charge_pos p.1).le]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : crystalNucleus M p ∈ closedBall c (3 * D) := by
          simpa only [mem_closedBall, dist_eq_norm] using mem_nucleiBall.mp hp
        simp [f, indicator_of_mem hp']
  have hscale : (3 * D + r) / r ≤ D * ((3 + r) / r) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hr.le
    nlinarith [mul_le_mul_of_nonneg_right hD hr.le]
  have hbound := nucleiCount_ball_le M c (R := 3 * D) (by positivity)
  rw [heq] at hbound
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (hbound.trans (ENNReal.ofReal_le_ofReal ?_))
  change M.q * ((3 * D + r) / r) ^ 3 ≤ _
  calc
    _ ≤ M.q * (D * ((3 + r) / r)) ^ 3 := by gcongr
    _ = _ := by ring

/-- The annulus lies in the ball of radius `2 * D`, so its mass is bounded by the mass of the
ball. -/
theorem annular_density_mass_of_ball (c : Phys) {D Cdensity : ℝ}
    (ρ : Phys → ℝ) (hρ : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρ x)
    (hBall : IntegrableOn ρ (ball c (2 * D)))
    (hMass : (∫ x in ball c (2 * D), ρ x) ≤ Cdensity * D ^ 3) :
    let annulus := {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2}
    Integrable (annulus.indicator ρ) ∧ (∫ x, annulus.indicator ρ x) ≤ Cdensity * D ^ 3 := by
  intro annulus
  have hm : MeasurableSet annulus :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet.inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hsub : annulus ⊆ ball c (2 * D) := by
    intro x hx
    change D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2 at hx
    rw [mem_ball, dist_eq_norm]
    linarith [hx.2]
  refine ⟨(integrable_indicator_iff hm).mpr (hBall.mono_set hsub), ?_⟩
  rw [integral_indicator hm]
  exact (setIntegral_mono_set hBall (ae_restrict_of_ae hρ) (ae_of_all _ fun _ hx => hsub hx)).trans hMass

/-- The comparison of the trial density with the trace density near a nucleus gives the bound on
the ball of radius `t` used for the contact and a uniform bound on the larger balls. -/
theorem nuclear_density_caps_of_trial_comparison {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {D b t r₀ Cvariation Cw : ℝ} (hb : 0 ≤ b)
    (hbt : b + t ≤ r₀) (hCvariation : 0 ≤ Cvariation)
    (ρv ρw : Phys → ℝ)
    (hw : ∀ i ∈ nucleiBall M c (3 * D), ρw (crystalNucleus M i) ≤ Cw)
    (hcomparison : ∀ i ∈ nucleiBall M c (3 * D), ∀ᵐ x ∂(volume : Measure Phys),
      ‖x - crystalNucleus M i‖ ≤ r₀ →
        ρv x ≤ 2 * ρw (crystalNucleus M i) + Cvariation * ‖x - crystalNucleus M i‖ ^ (1 / 8 : ℝ)) :
    (∀ i ∈ nucleiBall M c (3 * D), ∀ᵐ x ∂(volume : Measure Phys),
      ‖x - crystalNucleus M i‖ ≤ t →
        ρv x ≤ 2 * ρw (crystalNucleus M i) + Cvariation * t ^ (1 / 8 : ℝ)) ∧
    (∀ i ∈ nucleiBall M c (3 * D), ∀ᵐ x ∂(volume : Measure Phys),
      ‖x - crystalNucleus M i‖ ≤ b + t → ρv x ≤ 2 * Cw + Cvariation * r₀ ^ (1 / 8 : ℝ)) := by
  constructor
  · intro i hi
    filter_upwards [hcomparison i hi] with x hx hxt
    have hr := hxt.trans (show t ≤ r₀ by linarith)
    refine (hx hr).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hCvariation))
    exact Real.rpow_le_rpow (norm_nonneg _) hxt (by norm_num)
  · intro i hi
    filter_upwards [hcomparison i hi] with x hx hxt
    have hr := hxt.trans hbt
    refine (hx hr).trans (add_le_add (by linarith [hw i hi]) (mul_le_mul_of_nonneg_left ?_ hCvariation))
    exact Real.rpow_le_rpow (norm_nonneg _) hr (by norm_num)

end ThermalCrystals.Ground.AveragedRotation

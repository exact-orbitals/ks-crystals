module

public import ThermalCrystals.Ground.SurvivingTrace
public import ThermalCrystals.Ground.MaskedTraceHole
public import ThermalCrystals.Ground.NucleiInBall
public import ThermalCrystals.Ground.OneHoleRegularity
public import ThermalCrystals.Ground.NuclearChartRegularity
public import ThermalCrystals.Ground.HoleCentreContact
public import ThermalCrystals.Ground.NuclearDensityLimit

/-! # The contact lower bound contradicts the decay of the contact -/

@[expose] public noncomputable section

open Filter Metric Set Topology

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport

/-- At a fixed scale the lower bound for the contact contradicts the decay of the contact seen
through the two-hole mask at every fixed width. -/
theorem contact_lower_bound_contradiction
    {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : SurvivingTrace M c) (D : ℝ) :
    let S := fun j => Λ.supercell (T.G.size j) (T.G.size_pos j)
    let z := fun j => oneHoleMaskedTrace (T.G.ensemble j) c (centreCharge M c) T.δ T.m (T.i j)
    (∀ p ∈ nucleiBall M c (3 * D), crystalNucleus M p ≠ c → ∀ ρ : ℝ, 0 < ρ →
        Tendsto (fun j => cutoffSecondElectronDensity (S j) (T.hn j) T.hr c
          (crystalNucleus M p) ρ (T.G.size j) (z j)) atTop (𝓝 0)) →
    (∃ cstar > (0 : ℝ), ∀ᶠ j in atTop,
      cstar ≤ ∑ p ∈ nucleiBall M c (3 * D), M.charge p.1 *
        (secondElectronDensity (S j) (T.hn j) T.hr (crystalNucleus M p) (z j) / ‖z j‖ ^ 2)) →
    False := by
  classical
  intro S z hDecay hTransport
  obtain ⟨C, L₀, hC, hRemoval⟩ := secondElectronDensity_maskedTrace_le_add_rpow
    M c T.centre T.hδ
    T.hr T.hrρ T.hrδ T.m
  refine contact_contradiction_modulus (nucleiBall M c (3 * D)) (fun p => M.charge p.1)
    (fun p _ => (M.charge_pos p.1).le)
    (fun j p => secondElectronDensity (S j) (T.hn j) T.hr (crystalNucleus M p) (z j))
    (fun j p ρ => if crystalNucleus M p = c then 0 else
      cutoffSecondElectronDensity (S j) (T.hn j) T.hr c (crystalNucleus M p) ρ (T.G.size j) (z j))
    (fun j => ‖z j‖) T.hκ T.floor
    (fun j p _ => secondElectronDensity_nonneg (S j) (T.hn j) T.hr _ (z j)) ?_
    ⟨fun ρ => C * ρ ^ (1 / 7 : ℝ), ?_, ?_⟩ hTransport
  · intro p hp ρ hρ
    by_cases hpc : crystalNucleus M p = c
    · simp only [hpc, ite_true, tendsto_const_nhds]
    · simpa only [hpc, ite_false] using hDecay p hp hpc ρ hρ
  · have h := (Real.continuousAt_rpow_const (0 : ℝ) (1 / 7)
      (Or.inr (by norm_num))).tendsto.const_mul C
    rw [Real.zero_rpow (by norm_num), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · intro p _ ρ hρ
    filter_upwards [T.G.size_tendsto.eventually_ge_atTop L₀] with j hj
    by_cases hpc : crystalNucleus M p = c
    · simp only [hpc, ite_true, zero_add]
      rw [secondElectronDensity_centre_eq_zero (S j) (T.hn j) T.hr T.hrδ c (z j)
        (hasHole_oneHoleMaskedTrace (T.G.ensemble j) c (centreCharge M c) T.hδ T.m (T.i j))]
      positivity
    · simpa only [hpc, ite_false] using
        hRemoval _ (T.G.size_pos j) hj (T.G.ensemble j) (T.hn j) (T.i j) p ρ hρ

end ThermalCrystals.Ground.AveragedRotation

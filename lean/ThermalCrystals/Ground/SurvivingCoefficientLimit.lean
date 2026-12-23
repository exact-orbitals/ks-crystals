module

public import ThermalCrystals.Ground.PositiveMassBall
public import ThermalCrystals.Ground.SurvivingCoefficient

/-!
# The surviving coefficient of a vanishing sequence

Some masked trace of a degree `d ≤ ℓ` survives along a subsequence, where `ℓ` is the limit frequency
at the centre. The masked traces of each degree below `ℓ`, and of degree zero, tend to zero. Hence
the surviving degree is `ℓ`, and `ℓ ≥ 1`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice}

/-- **The surviving coefficient of a vanishing sequence.** If the density of a ground sequence
vanishes in the limit at `c`, then along a subsequence one masked trace of a degree `m ≥ 1` stays
away from zero, for one mask width `δ`, and the masked traces of every lower degree tend to zero,
for every mask width. -/
theorem surviving_coefficient_all_masks
    (M : NeutralMotif Λ) (c : Phys) (G : GroundSequence M)
    (hbad : Tendsto (fun j => G.density j (greenProjection Λ c)) atTop (𝓝 0)) :
    ∃ ρ_c > (0 : ℝ), OneHoleCentre M c ρ_c (centreCharge M c) ∧
    ∃ G' : GroundSequence M, (∀ j, 2 ≤ G'.size j) ∧
    ∃ m : ℕ, 1 ≤ m ∧ ∃ δ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ a : ℕ → Fin (2 * m + 1),
      (∀ j, κ ≤ ‖oneHoleMaskedTrace (G'.ensemble j) c (centreCharge M c) δ m (a j)‖) ∧
      (∀ σ > (0 : ℝ), ∀ k < m, ∀ a' : Fin (2 * k + 1),
        Tendsto (fun j => ‖oneHoleMaskedTrace (G'.ensemble j) c (centreCharge M c) σ k a'‖)
          atTop (𝓝 0)) := by
  -- a uniformly convergent subsequence of members of size at least two
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (G.size_tendsto.eventually_ge_atTop 2)
  let G₁ := G.subsequence (fun j => j + J) fun _ _ h => Nat.add_lt_add_right h J
  obtain ⟨φ, n, hφ, hn_cont, hunif⟩ := G₁.exists_uniform_subsequence
  set G₂ := G₁.subsequence φ hφ with hG₂
  have hn : TendstoUniformly G₂.density n atTop := hunif
  have hz : n (greenProjection Λ c) = 0 := tendsto_nhds_unique (hunif.tendsto_at _)
    ((hbad.comp (tendsto_add_atTop_nat J)).comp hφ.tendsto_atTop)
  obtain ⟨ρ, hρ, hsep⟩ := exists_chartSeparated M c
  have hanc : G₂.Anchored c (ρ / 96) := (limit_ball_mass_pos G₂ hn c (by positivity)).2
  have hc : OneHoleCentre M c (ρ / 4) (centreCharge M c) :=
    OneHoleCentre.of_chartSeparated M c (by positivity) (by rwa [show 4 * (ρ / 4) = ρ by ring])
  obtain ⟨ℓ, hℓ0, hℓ⟩ := limit_frequency M c ρ hρ hsep G₂ hanc n hn
  obtain ⟨d, a, hdℓ, κ, hκ, δ, hδ, hfreq⟩ := exists_frequently_maskedTrace_ge
    hρ hsep G₂ hanc hn hℓ0 hℓ hc
  -- every degree whose normalized limit mass vanishes is excluded
  have hlow : ∀ k : ℕ, Tendsto (limitMassQuotient Λ n c k) (𝓝[>] 0) (𝓝 0) → ∀ σ > (0 : ℝ),
      ∀ a' : Fin (2 * k + 1), Tendsto
        (fun j => ‖oneHoleMaskedTrace (G₂.ensemble j) c (centreCharge M c) σ k a'‖) atTop (𝓝 0) :=
    fun k hk σ hσ a' => oneHoleMaskedTrace_tendsto_zero G₂ hn hc hk hσ a'
  have hsurvive : ¬ Tendsto (limitMassQuotient Λ n c d) (𝓝[>] 0) (𝓝 0) := fun h => by
    obtain ⟨j, hj, hj'⟩ := (hfreq.and_eventually
      ((hlow d h δ hδ a).eventually_lt_const hκ)).exists
    exact absurd hj (not_le.2 hj')
  have hbelow : ∀ k : ℕ, (k : ℝ) < ℓ → Tendsto (limitMassQuotient Λ n c k) (𝓝[>] 0) (𝓝 0) :=
    fun k hk => limitMassQuotient_tendsto_zero hρ hsep G₂ hanc hn hℓ hk
  have hd : (d : ℝ) = ℓ := le_antisymm hdℓ (not_lt.1 fun h => hsurvive (hbelow d h))
  have hd1 : 1 ≤ d := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => hsurvive ?_
    have h := gaussMass_div_cube (Λ := Λ) n hn_cont c
    rw [hz, mul_zero] at h
    subst h0
    exact h
  obtain ⟨ψ, hψ, hψκ⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨ρ / 4, by positivity, hc, G₂.subsequence ψ hψ,
    fun j => hJ _ (Nat.le_add_left J _), d, hd1, δ, hδ, κ, hκ, fun _ => a, hψκ,
    fun σ hσ k hk a' => (hlow k (hbelow k (by rw [← hd]; exact_mod_cast hk)) σ hσ a').comp
      hψ.tendsto_atTop⟩

end ThermalCrystals.Ground

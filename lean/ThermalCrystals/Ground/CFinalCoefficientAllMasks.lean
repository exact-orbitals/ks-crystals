import ThermalCrystals.Ground.CFinalCoefficient

/-!
# Contact extraction with all positive lower masks

Contact extraction that keeps the cross-radius data, so the lower traces can use a mask chosen
after the leading vector and the shift. The limit for each mask can have its
own eventual threshold.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-- Extract one surviving channel at `δ` and lower trace limits at every fixed
`σ > 0` on the same sequence. Taking `σ = δ` recovers the original lower limits. -/
theorem cfinal_surviving_coefficient_all_masks
    (htrace : oneHole_harmonic_trace_asymptotics_statement)
    (M : NeutralMotif Λ) (c : Phys) (G : GroundSequence M)
    (hbad : Tendsto (fun j => G.density j (greenProjection Λ c)) atTop (𝓝 0)) :
    ∃ ρ_c > (0 : ℝ), OneHoleCentre M c ρ_c (centreCharge M c) ∧
    ∃ G' : GroundSequence M, (∀ j, 2 ≤ G'.size j) ∧
    ∃ m : ℕ, 1 ≤ m ∧ ∃ δ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ a : ℕ → Fin (2 * m + 1),
      (∀ j, κ ≤ ‖oneHoleMaskedTrace (G'.ensemble j) c (centreCharge M c) δ m (a j)‖) ∧
      (∀ σ > (0 : ℝ), ∀ k < m, ∀ a' : Fin (2 * k + 1),
        Tendsto (fun j => ‖oneHoleMaskedTrace (G'.ensemble j) c (centreCharge M c) σ k a'‖)
          atTop (𝓝 0)) := by
  -- physical inputs
  have hmom := groundCountExpMoment_physical M
  have hH2 : GroundUniformH2 M := (groundRowInputs_of_physical_count hmom).1
  have hT := groundUniformTagKinetic_physical M
  obtain ⟨C, L₀, hC⟩ := hH2
  -- tail: every size at least `max L₀ 2`
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (G.size_tendsto.eventually_ge_atTop (max L₀ 2))
  set G₁ := G.tail J with hG₁
  have hsize₁ : ∀ j, max L₀ 2 ≤ G₁.size j := fun j => hJ (j + J) (Nat.le_add_left J j)
  -- uniformly convergent subsequence
  have hbound : ∃ C : ℝ, ∀ j, eLpNorm (G₁.density j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian Λ (G₁.density j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C :=
    ⟨C, fun j => hC _ _ ((le_max_left _ _).trans (hsize₁ j)) _ _ (G₁.isDensity j)⟩
  obtain ⟨φ, n, hφ, hn_cont, -, hunif⟩ :=
    h2_uniform_subseq Λ G₁.density (fun j => (G₁.isDensity j).1) hbound
  set G₂ := G₁.subsequence φ hφ with hG₂
  have hunif₂ : TendstoUniformly G₂.density n atTop := hunif
  have hbad₁ : Tendsto (fun j => G₁.density j (greenProjection Λ c)) atTop (𝓝 0) :=
    hbad.comp (tendsto_atTop_mono (fun j => Nat.le_add_right j J) tendsto_id)
  have hz : n (greenProjection Λ c) = 0 := limit_zero_of_bad G₁ _ hbad₁ hφ hunif
  -- premises of the coefficient step
  obtain ⟨ρ, hρ, hsep⟩ := exists_chartSeparated M c
  have hH2' : GroundUniformH2 M := ⟨C, L₀, hC⟩
  have hanc : G₂.Anchored c (ρ / 96) :=
    (anchor M hmom hH2' hT G₂ n hunif₂ c (ρ / 96) (by positivity)).2
  have hP : CrossRadiusPremises G₂ n c ρ (crossRadiusPropNConstant / ρ ^ 2) 0 cfinalProfile :=
    ⟨hmom, hH2', hT, hρ, hsep, hanc, hunif₂, ⟨_, _, exists_crossRadiusProfile 0⟩, le_rfl⟩
  obtain ⟨m, hTangentTrace⟩ := exists_tiiLimit_unconditional hP
  have hPm := hP.change_degree m
  obtain ⟨δ, hδ, a₀, ha₀, j₀, -, hone, -⟩ :=
    oneHole_coefficient_step_of_trace G₂ n c ρ _ m cfinalProfile htrace hPm hTangentTrace
  -- Use the same mass limit for the degree bound and every lower mask.
  have hA := crossRadiusALimit_holds G₂ n c ρ (crossRadiusPropNConstant / ρ ^ 2) m cfinalProfile
  obtain ⟨A₀, hA₀, -, -, -, -, -, hAlim⟩ := hA hPm hTangentTrace
  have hm : 1 ≤ m := by
    refine one_le_degree_of_zero n hn_cont c hz m hA₀ (hAlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r (hr : (0 : ℝ) < r)
    unfold crossRadiusLimitA
    congr 1
    rw [show (3 + 2 * (m : ℝ)) = ((3 + 2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  -- shift by `j₀` and choose the surviving index
  set G' := G₂.tail j₀ with hG'
  have hsize' : ∀ j, 2 ≤ G'.size j := fun j => (le_max_right _ _).trans (hsize₁ _)
  have hex : ∀ j, ∃ a : Fin (2 * m + 1),
      a₀ / (4 * crossRadiusI m cfinalProfile * Real.sqrt (2 * (m : ℝ) + 1)) ≤
        ‖oneHoleMaskedTrace (G'.ensemble j) c (centreCharge M c) δ m a‖ :=
    fun j => hone (j + j₀) (Nat.le_add_left j₀ j)
  choose a ha using hex
  have hI := crossRadiusI_cfinalProfile_pos m
  refine ⟨ρ / 4, by positivity,
    OneHoleCentre.of_chartSeparated M c (by positivity) (by rwa [show 4 * (ρ / 4) = ρ by ring]),
    G', hsize', m, hm, δ, hδ, _, by positivity, a, ha, fun σ hσ k hk a' => ?_⟩
  have hlow := oneHole_lower_masked_trace_tendsto G₂ n c ρ _ m cfinalProfile
    htrace hPm hTangentTrace hA (δ := σ) hσ hk a'
  exact hlow.comp (tendsto_atTop_mono (fun j => Nat.le_add_right j j₀) tendsto_id)

end ThermalCrystals.Ground

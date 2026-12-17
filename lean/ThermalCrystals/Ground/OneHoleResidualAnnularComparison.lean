import ThermalCrystals.Ground.OneHoleResidualAnnularCaller
import ThermalCrystals.Ground.OneHoleResidualAnnularProfile
import ThermalCrystals.Ground.OneHoleResidualAnnularExterior

/-! # The fixed-cell annular commutator limit

The cutoff in the source retains width δ. The profile is lifted at width
δ/4. The continuity scale and all graph comparison constants can depend
on the cell, ensemble and harmonic component.
-/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport
open private oneHole_ext_slices from ThermalCrystals.Ground.OneHoleFrozenForm
open private oneHoleResidualAnnularTest_support_ball from ThermalCrystals.Ground.OneHoleResidualAnnularTest

namespace AnnularResidual

private theorem local_average (k : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (F V : PartialWaveSpace k → H)
    (hv : Continuous V) {R : ℝ} (hr : 0 < R)
    (he : ∀ᵐ X, X ∈ ball 0 R → V X = F X) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun X => oneHoleResidualAnnularTest k s X • F X) volume) ∧
    Tendsto (fun s => ∫ X, oneHoleResidualAnnularTest k s X • F X)
      (𝓝[>] (0 : ℝ)) (𝓝 (V 0)) := by
  have close (η : ℝ) (hη : 0 < η) : ∃ r > (0 : ℝ),
      ∀ᵐ X ∂((volume : Measure (PartialWaveSpace k)).restrict (ball 0 r)), ‖V X - V 0‖ ≤ η := by
    obtain ⟨r, h, bound⟩ := Metric.continuousAt_iff.mp (hv.continuousAt (x := 0)) η hη
    refine ⟨r, h, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with X hx
    rw [← dist_eq_norm]
    exact (bound (mem_ball.mp hx)).le
  have test {s : ℝ} (hs : 0 < s) (small : s ≤ R) :
      (fun X => oneHoleResidualAnnularTest k s X • V X) =ᵐ[volume]
        fun X => oneHoleResidualAnnularTest k s X • F X := by
    filter_upwards [he] with X hx
    by_cases hX : X ∈ ball 0 R
    · rw [hx hX]
    · have h0 : oneHoleResidualAnnularTest k s X = 0 := Function.notMem_support.mp fun hm =>
        hX (ball_subset_ball small (oneHoleResidualAnnularTest_support_ball k hs hm))
      rw [h0, zero_smul, zero_smul]
  constructor
  · obtain ⟨r, h, bound⟩ := close 1 zero_lt_one
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr h)] with s hs
    obtain ⟨sr, st⟩ := lt_min_iff.mp hs.2
    have cap : ∀ᵐ X ∂((volume : Measure (PartialWaveSpace k)).restrict (ball 0 s)),
        ‖V X‖ ≤ 1 + ‖V 0‖ := by
      filter_upwards [ae_mono (Measure.restrict_mono (ball_subset_ball st.le) le_rfl) bound]
        with X hX
      calc
        ‖V X‖ = ‖V X - V 0 + V 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖V X - V 0‖ + ‖V 0‖ := norm_add_le _ _
        _ ≤ 1 + ‖V 0‖ := add_le_add hX le_rfl
    exact (oneHoleResidualAnnularTest_average_bound k hs.1 hv.aestronglyMeasurable cap).1.congr
      (test hs.1 sr.le)
  · refine (oneHoleResidualAnnularTest_tendsto k hv.aestronglyMeasurable (V 0) close).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact integral_congr_ae (test hs.1 hs.2.le)

/-- The original gauged commutator converges to its exact wider-trace action.
This implication uses the slim jet alone. No uniform local kinetic bound is
used to choose the scale. -/
theorem commutator_limit (hJet : oneHole_trace_jet_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ) :
    ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2*k+1)),
      let S := Λ.supercell l hl
      let v := oneHoleMaskedTrace E c Z (δ/4) k a
      let F := oneHoleResidualGaugedSource Z k a (oneHoleResidualCommutatorColumn E c δ)
      ∀ w : ColumnSpace S (spectators M l),
        (∀ j σ, columnSlice w j σ = commutatorSlice (cellPoint S c) (δ/(l : ℝ)) v j σ) →
        (∀ᶠ s in 𝓝[>] (0 : ℝ),
          Integrable (fun X => oneHoleResidualAnnularTest k s X • F X) volume) ∧
        Tendsto (fun s => ∫ X, oneHoleResidualAnnularTest k s X • F X)
          (𝓝[>] (0 : ℝ)) (𝓝 w) := by
  obtain ⟨r, _, _, C, L₀, hr, _, _, _, _, data⟩ :=
    hJet M c ρ_c Z (δ/4) hc (by positivity) k
  obtain ⟨R, hR, charts⟩ := supercell_chart_radius Λ
  refine ⟨L₀, ?_⟩
  intro l hl hL E a S v F w hw
  obtain ⟨bc, chart⟩ := charts l hl c
  obtain ⟨_, _, _, J, hj, _, prof, zero, _, levels⟩ := data l hl hL E a
  obtain ⟨V, cont, atZero, val⟩ :=
    continuous_exterior_profile E c Z (δ/4) k a (C := C) J hj prof zero
      (fun t ht => ⟨(levels t ht).1, (levels t ht).2.1⟩)
  obtain ⟨T, act⟩ :=
    commutator_operator S (spectators M l) (cellPoint S c) ((δ/4)/(l:ℝ)) (δ/(l:ℝ))
  have out : T (V 0) = w := by
    apply oneHole_ext_slices
    intro j σ
    rw [act, atZero, hw]
  have action := gauged_action E c Z hδ chart k a T act
  have eq : ∀ᵐ X, X ∈ ball 0 (min r R) → T (V X) = F X := by
    filter_upwards [action, val] with X hx hv hsmall
    exact hx (ball_subset_ball (min_le_right _ _) hsmall) (V X)
      (hv (ball_subset_ball (min_le_left _ _) hsmall))
  obtain ⟨hi, lim⟩ := local_average k F (fun X => T (V X)) (T.continuous.comp cont)
    (lt_min hr hR) eq
  refine ⟨hi, ?_⟩
  rw [← out]
  exact lim

end AnnularResidual

theorem oneHole_uniform_residual_commutator_seq_of_local_kinetic
    (hJet : oneHole_trace_jet_statement)
    (hLocal : oneHole_uniform_residual_local_kinetic_statement) :
    oneHole_uniform_residual_commutator_seq_statement := by
  refine AnnularResidual.commutator_seq_of_trace_comparison hJet hLocal ?_
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨L₀, data⟩ := AnnularResidual.commutator_limit hJet M c ρ_c Z δ hc hδ k
  refine ⟨L₀, ?_⟩
  intro l hl hL E a S v F w hw r hr
  obtain ⟨hi, lim⟩ := data l hl hL E a w hw
  have near := Metric.tendsto_nhds.mp lim 1 zero_lt_one
  have inside : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  obtain ⟨s, hs, hint, hdist⟩ := (inside.and (hi.and near)).exists
  exact ⟨s, hs, hint, by rw [← dist_eq_norm]; exact hdist.le⟩

/-- Only the two actual uniform source payments remain alongside the jet. -/
theorem oneHole_uniform_trace_residual_of_local_kinetic
    (hJet : oneHole_trace_jet_statement)
    (hIncrement : oneHole_uniform_residual_increment_statement)
    (hLocal : oneHole_uniform_residual_local_kinetic_statement) :
    oneHole_uniform_trace_residual_statement :=
  oneHole_uniform_trace_residual_of_physical_sources hJet hIncrement
    (oneHole_uniform_residual_commutator_seq_of_local_kinetic hJet hLocal)

end ThermalCrystals.Ground

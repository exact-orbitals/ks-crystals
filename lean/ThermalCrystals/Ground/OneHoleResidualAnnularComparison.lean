module

public import ThermalCrystals.Ground.OneHoleResidualAnnularGraphIntegral
public import ThermalCrystals.Ground.OneHoleResidualAnnularTrace
public import ThermalCrystals.Ground.OneHoleResidualAnnularProfile
public import ThermalCrystals.Ground.OneHoleResidualAnnularExterior

/-! # The limit of the commutator over small annuli

The cutoff in the source has width `δ`, the trace has width `δ/4`. The rate of convergence can
depend on the supercell, the ensemble and the harmonic component. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology

namespace ThermalCrystals.Ground

open Interacting Transport

namespace AnnularResidual

private theorem local_average (k : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (F V : MixedSobolev.PartialWaveSpace k → H)
    (hv : Continuous V) {R : ℝ} (hr : 0 < R)
    (he : ∀ᵐ X, X ∈ ball 0 R → V X = F X) :
    Tendsto (fun s => ∫ X, oneHoleResidualAnnularTest k s X • F X)
      (𝓝[>] (0 : ℝ)) (𝓝 (V 0)) := by
  have close (η : ℝ) (hη : 0 < η) : ∃ r > (0 : ℝ),
      ∀ᵐ X ∂((volume : Measure (MixedSobolev.PartialWaveSpace k)).restrict (ball 0 r)), ‖V X - V 0‖ ≤ η := by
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
  refine (oneHoleResidualAnnularTest_tendsto k hv.aestronglyMeasurable (V 0) close).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  exact integral_congr_ae (test hs.1 hs.2.le)

/-- The averages of the gauged commutator over small annuli converge to the commutator applied to
the trace with the mask width `δ/4`. -/
theorem commutator_limit
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ) :
    ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2*k+1)),
      let S := Λ.supercell l hl
      let v := oneHoleMaskedTrace E c Z (δ/4) k a
      let F := oneHoleResidualGaugedSource Z k a (oneHoleResidualCommutatorColumn E c δ)
      ∀ w : ColumnSpace S (spectators M l),
        (∀ j σ, columnSlice w j σ = commutatorSlice (reducePosition S c) (δ/(l : ℝ)) v j σ) →
        Tendsto (fun s => ∫ X, oneHoleResidualAnnularTest k s X • F X)
          (𝓝[>] (0 : ℝ)) (𝓝 w) := by
  obtain ⟨r, _, _, C, L₀, hr, _, _, _, _, data⟩ :=
    one_tag_trace_jet M c ρ_c Z (δ/4) hc (by positivity) k
  obtain ⟨R, hR, charts⟩ := supercell_chart_radius Λ
  refine ⟨L₀, ?_⟩
  intro l hl hL E a S v F w hw
  obtain ⟨bc, chart⟩ := charts l hl c
  obtain ⟨_, _, _, J, hj, _, prof, zero, _, levels⟩ := data l hl hL E a
  obtain ⟨V, cont, atZero, val⟩ :=
    continuous_exterior_profile E c Z (δ/4) k a (C := C) J hj prof zero
      (fun t ht => ⟨(levels t ht).1, (levels t ht).2.1⟩)
  obtain ⟨T, act⟩ :=
    commutator_operator S (spectators M l) (reducePosition S c) ((δ/4)/(l:ℝ)) (δ/(l:ℝ))
  have out : T (V 0) = w := by
    apply oneHole_ext_slices
    intro j σ
    rw [act, atZero, hw]
  have action := gauged_action E c Z hδ chart k a T act
  have eq : ∀ᵐ X, X ∈ ball 0 (min r R) → T (V X) = F X := by
    filter_upwards [action, val] with X hx hv hsmall
    exact hx (ball_subset_ball (min_le_right _ _) hsmall) (V X)
      (hv (ball_subset_ball (min_le_left _ _) hsmall))
  rw [← out]
  exact local_average k F (fun X => T (V X)) (T.continuous.comp cont) (lt_min hr hR) eq

end AnnularResidual

end ThermalCrystals.Ground

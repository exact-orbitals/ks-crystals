import ThermalCrystals.Ground.SelectedSmallRowsLocal

/-! Uniform signed difference before and after selection. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private weightedPull_sub from ThermalCrystals.Ground.SelectedSmallRowsLocal

theorem maskedJet_cubic (jet : oneHole_trace_jet_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ Z σ : ℝ}
    (hc : OneHoleCentre M c ρ Z) (hσ : 0 < σ) (d : ℕ) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (i : Fin (2*d+1)),
      ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)).restrict (ball 0 r),
        let D := oneHoleMaskedLiftedProfile E c Z σ d i X - oneHoleMaskedTrace E c Z σ d i
        ColumnSpectatorAntisymm (Λ.supercell l hl) D ∧ ‖D‖ ^ 2 ≤ C * ‖X‖ ^ 3 := by
  obtain ⟨A, hA, even⟩ := jet_even.{0} (2*d+3) (d+3) (by omega)
  obtain ⟨r,K,_,_,L,hr,_,hK,_,_,data⟩ := jet M c ρ Z σ hc hσ d
  refine ⟨r, hr, A*K, mul_nonneg hA hK, L, ?_⟩
  intro l hl late E i
  obtain ⟨_,_,_,J,hJ,rad,base,hz,cost,_⟩ := data l hl late E i
  have short : IsHilbertSobolevJet (d+3) J := by
    simpa only [List.append_nil] using hJ.from_component (i := d+3) [] (by simp)
  have bound : hilbertJetNormSq J (d+3) ≤ K := by
    refine le_trans ?_ cost
    unfold hilbertJetNormSq
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
    exact fun k _ _ => hardyJetIntegral_nonneg J k []
  have rep := (sobolevEmbed_continuous_ae short (by omega)).2
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae rep,
    ae_restrict_of_ae base, ae_restrict_of_ae (ae_columnSpectatorAntisymm_oneHoleLiftedProfile
      E c Z d i)] with X hX hx hb ha
  refine ⟨columnSpectatorAntisymm_sub (columnSpectatorAntisymm_oneHoleSmoothMask _ _ _ ha)
    (columnSpectatorAntisymm_oneHoleMaskedTrace E c Z σ d i), ?_⟩
  have h := (even _ J short (even_of_radial rad)).2.2 X
  rw [hx, hb hX, hz] at h
  refine h.trans ?_
  rw [mul_right_comm A K]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "K₁" => ColumnSpace S (spectators M l)
local notation "K₂" => ColumnSpace' S (M.q*l^3-2)

set_option maxHeartbeats 600000 in
theorem weightedPull_cubic (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
    (c R : Phys) {ζ δ b : ℝ} (hζ : 0 ≤ ζ) (hδ : 0 < δ)
    (hfit : ‖toCoordCLM S‖ * b < 1 / 2) (hcell : ‖toCoordCLM S‖ * b < δ / (l : ℝ))
    (v z : K₁) (u : Phys → K₂) (hs : ColumnSpectatorAntisymm S (v-z)) :
    let P := selA S (spectators_eq_succ hN) (E.twoHolePhysicalSmoothMask c R δ)
    let V := fun y : Phys => Real.exp (ζ * ‖y‖) • P v (cellPoint S (R+y))
    let g := fun y : Phys => Real.exp (ζ * ‖y‖) • u y
    ((fun y : Phys => P z (cellPoint S (R+y))) =ᵐ[volume.restrict (ball 0 b)] u) →
      IntegrableOn V (ball 0 b) ∧ IntegrableOn (fun y => ‖V y - g y‖^2) (ball 0 b) ∧
      (∫ y in ball (0 : Phys) b, ‖V y - g y‖^2) ≤ Real.exp (ζ*b)^2 * ‖v-z‖^2 := by
  intro P V g hu
  let W := fun (w : K₁) (y : Phys) => Real.exp (ζ * ‖y‖) • P w (cellPoint S (R+y))
  have eq : (fun y => ‖W (v-z) y‖ ^ 2) =ᵐ[volume.restrict (ball (0 : Phys) b)]
      fun y => ‖V y - g y‖ ^ 2 := by
    filter_upwards [weightedPull_sub S R ζ hfit P v z, hu] with y hy he
    change W (v-z) y = W v y - W z y at hy
    have hgz : W z y = g y := congrArg (fun w : K₂ => Real.exp (ζ * ‖y‖) • w) he
    rw [hy,hgz]
  obtain ⟨hi,le⟩ := (E.selection_bound hN c R hζ hδ hfit hcell (v-z)
    hs.norm_spectatorPermIndex).2
  exact ⟨E.integrableOn_selection hN c R (δ := δ) hζ hfit v, Integrable.congr hi eq,
    (integral_congr_ae eq).symm.trans_le le⟩
end GroundCell
end ThermalCrystals.Ground

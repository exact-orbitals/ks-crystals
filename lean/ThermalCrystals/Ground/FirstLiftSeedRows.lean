import ThermalCrystals.Ground.FirstLiftSeedForm
import ThermalCrystals.Ground.TwoHoleTailReduction

/-! # Read a single T2 receiver preimage on another realization of its domain -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open ColumnEngine

theorem firstLift_seed_row {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {D : Set K} {p q : K → K → ℂ}
    (P : NormingFormRealization.{0,0} K D p) (Q : NormingFormRealization.{0,0} K D q)
    {r r₂ s₂ A ε : ℝ} (hr : 0 < r) (he : ε < 1/2) (rr : r ≤ r₂) (rs : r ≤ s₂)
    (u : Phys × Phys → K) (v : Phys × Phys → P.Carrier)
    (read : ∀ᵐ z : Phys × Phys ∂volume, z.1 ∈ ball (0 : Phys) r₂ → z.2 ∈ ball (0 : Phys) s₂ →
      P.evaluation (v z) = u z)
    (mass : ∀ t : ℝ, 0 < t → t ≤ r₂/2 →
      let U := g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s₂
      MemLp u 2 (volume.restrict U) ∧ MemLp v 2 (volume.restrict U) ∧
        t ^ (-(3:ℝ)) * (∫ z in U, (‖u z‖^2 + t^2 * ‖v z‖^2)) ≤ (A*t^(-ε))^2) :
    let U := ball (0 : Phys × Phys) (r/2)
    ∃ f : Phys × Phys → Q.Carrier, MemLp f 2 (volume.restrict U) ∧
      (fun z => Q.evaluation (f z)) =ᵐ[volume.restrict U] u := by
  intro U
  have shell (t : ℝ) (ht : 0 < t) (ht' : t ≤ r/2) :
      let B := g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s₂
      MemLp v 2 (volume.restrict B) ∧
      t ^ (-(3:ℝ)) * (t^2 * ∫ z in B, ‖v z‖^2) ≤ (A*t^(-ε))^2 := by
    intro B
    obtain ⟨hu,hv,bound⟩ := mass t ht (ht'.trans (by linarith))
    have a := hu.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
    have b := (hv.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).const_mul (t^2)
    have dom := integral_mono b (a.add b) fun z => le_add_of_nonneg_left (sq_nonneg _)
    rw [integral_const_mul] at dom
    exact ⟨hv,(mul_le_mul_of_nonneg_left dom (Real.rpow_nonneg ht.le _)).trans bound⟩
  have paid := (firstLift_seed_mass (s := s₂) (A := A) hr he v shell).1
  have sub : U ⊆ ball (0 : Phys) (r/2) ×ˢ ball (0 : Phys) s₂ := by
    intro z hz
    have h := mem_ball_zero_iff.mp hz
    exact ⟨mem_ball_zero_iff.mpr ((norm_fst_le z).trans_lt h),
      mem_ball_zero_iff.mpr (((norm_snd_le z).trans_lt h).trans_le (by linarith))⟩
  obtain ⟨L,hL⟩ := firstLift_seed_transport P Q
  refine ⟨fun z => L (v z),L.comp_memLp' (paid.mono_measure (Measure.restrict_mono_set volume sub)),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae read] with z hz h
  exact (hL _).trans (h (ball_subset_ball (show r/2 ≤ r₂ by linarith) (sub hz).1) (sub hz).2)

end ThermalCrystals.Ground

import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleCarrier

/-! Move exactly one spectator multiplier in each pair of the
four-corner difference. The composed carrier remains in shift order. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine TransverseDomain PhysicalBoundary GateKinetic

local notation "μ" => (volume : Measure Phys)

private theorem double_cut_ae {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (η : Phys → ℝ) (m : MemLp (fun y => (η y : ℂ)) ⊤ μ) (h k : Phys) (v : Lp B 2 μ) :
    ⇑(cutShift _ m h (cutShift _ m k v)) =ᵐ[μ]
      fun y => ((η y * η (y+h) : ℝ) : ℂ) • v (y+(h+k)) := by
  have tr := (measurePreserving_add_right μ h).quasiMeasurePreserving.tendsto_ae
  filter_upwards [cutShift_ae _ m h (cutShift _ m k v), tr.eventually (cutShift_ae _ m k v)]
    with y h₁ h₂
  change cutShift _ m k v (y+h) = (η (y+h) : ℂ) • v (y+h+k) at h₂
  rw [h₁, h₂, smul_smul, Complex.ofReal_mul, add_assoc]

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C b : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

theorem physical_double_kernel_mask
    (mat : JointPotentialMatrix Q b) {r : ℝ} (h k : Phys) (margin : r + ‖k‖ + ‖h‖ ≤ b)
    {V : Set Phys} (mV : MeasurableSet V) (cap : V ⊆ ball (0 : Phys) r)
    (η : Phys → ℝ) (m : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    {g : Rep n} (T : Q.Carrier →L[ℂ] Q.Carrier)
    (act : ∀ u, Q.evaluation (T u) = twoHoleColumnMult (Λ.supercell l hl) g (Q.evaluation u))
    (ρ : Phys → ℝ) (c d : ℝ) (x : Phys) (hx : ‖x‖ ≤ b)
    (u u₁ u₂ v v₁ : Lp Q.Carrier 2 μ)
    (hu₁ : ⇑u₁ =ᵐ[μ] fun y => (ρ y : ℂ) • T (u y))
    (hu₂ : ⇑u₂ =ᵐ[μ] fun y => (ρ y : ℂ) • T (u₁ y))
    (hv : ⇑v₁ =ᵐ[μ] fun y => (ρ (y-(h+k)) : ℂ) • T (v y)) :
    physicalDoubleKernel Q V h k c d u₂ (cutShift _ m h (cutShift _ m k v)) x =
      physicalDoubleKernel Q V h k c d u₁ (cutShift _ m h (cutShift _ m k v₁)) x := by
  unfold physicalDoubleKernel
  apply integral_congr_ae
  have tr := (measurePreserving_add_right μ (h+k)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [ae_restrict_mem mV, hu₁.filter_mono ae_restrict_le, hu₂.filter_mono ae_restrict_le,
    (tr.eventually hv).filter_mono ae_restrict_le, (double_cut_ae η m h k v).filter_mono ae_restrict_le,
    (double_cut_ae η m h k v₁).filter_mono ae_restrict_le] with y hy hone htwo shifted left right
  change v₁ (y+(h+k)) = (ρ (y+(h+k)-(h+k)) : ℂ) • T (v (y+(h+k))) at shifted
  have small := (mem_ball_zero_iff.mp (cap hy)).le
  have yk : ‖y+k‖ ≤ r + ‖k‖ := (norm_add_le _ _).trans (add_le_add small le_rfl)
  have z₀ : ‖((x,y) : Phys × Phys)‖ ≤ b :=
    max_le hx (by linarith [norm_nonneg k, norm_nonneg h])
  have z₁ : ‖((x,y+h) : Phys × Phys)‖ ≤ b :=
    max_le hx ((norm_add_le _ _).trans (by linarith [norm_nonneg k]))
  have z₂ : ‖((x,y+k) : Phys × Phys)‖ ≤ b := max_le hx (by linarith [norm_nonneg h])
  have z₃ : ‖((x,y+k+h) : Phys × Phys)‖ ≤ b :=
    max_le hx ((norm_add_le _ _).trans ((add_le_add yk le_rfl).trans margin))
  have first := mat.reference_pair_difference_shiftedMask z₀ z₁ T act (ρ y) (ρ y)
    (η y * η (y+h)) rfl (u y) (v (y+(h+k)))
  have last := mat.reference_pair_difference_shiftedMask z₂ z₃ T act (ρ y) (ρ y)
    (η y * η (y+h)) rfl (u y) (v (y+(h+k)))
  rw [add_sub_cancel_right] at shifted
  simp only [physicalPairDiff, Prod.mk_add_mk, add_zero, htwo, hone, left, right, shifted,
    T.map_smul, first, last]

end ThermalCrystals.Ground.GroundCell

import ThermalCrystals.Ground.TwoHoleLiftBase

/-! T3 uses depth zero and both spectator exponents zero. The
multiplier is the identity on the whole spectator space. The real
cusp scalar is pulled through the actual output mask. -/

noncomputable section
open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' S nₛ

private theorem unit_spectator (L : Lattice) (n : ℕ) (v : ColumnSpace' L n) :
    spectatorMul' L n (fun _ => 1) v = v := by
  apply Lp.ext
  have eq := spectatorMul'_coe (g := fun _ : ColumnIndex' n => (1:ℝ)) measurable_const
    (B := 1) (fun _ => by simp) v
  filter_upwards [eq] with p hp
  simpa only [Complex.ofReal_one, one_mul] using hp

theorem physical_t3_zero_weight (η : NeutralSmear) (c R : Phys) (Z ζ r_obs : ℝ) (v : Kₛ) :
    Γ.twoHoleWeightMul η c R Z ζ r_obs 0 0 v = v := by
  simp only [twoHoleWeightMul, Real.rpow_zero, one_mul]
  exact unit_spectator S nₛ v

/-- Restrict the empty read to the two common open balls. -/
theorem physical_t3_base (hn : 2 ≤ M.q*l^3) (η : NeutralSmear) (c R : Phys)
    (Z ζ r_obs δ : ℝ) (k : ℕ) (u : Phys → Phys → Kₛ)
    {r s r₀ s₀ : ℝ} (rx : r ≤ r₀) (sy : s ≤ s₀)
    (value : ∀ᵐ x ∂(volume : Measure Phys), x ∈ closedBall (0:Phys) r₀ →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball (0:Phys) s₀ →
        u x y = Γ.twoHoleDepthSmoothMask c R δ 0
          (Γ.twoHoleWeightMul η c R Z ζ r_obs 0 0
            (Γ.twoHoleGaugedAngularTail hn c R ζ k (x,y)))) :
    ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        u x y = Real.exp (ζ * ‖y‖) •
          Γ.twoHoleDepthSmoothMask c R δ 0 (Γ.twoHoleAngularTail hn c R k (x,y)) := by
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [value] with x hx inside
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [hx (ball_subset_closedBall (ball_subset_ball rx inside))] with y hy inner
  rw [hy (ball_subset_ball sy inner), Γ.physical_t3_zero_weight,
    Γ.twoHoleGaugedAngularTail_eq]
  exact (Γ.twoHoleDepthSmoothMask c R δ 0).map_smul_of_tower _ _

end ThermalCrystals.Ground.GroundCell

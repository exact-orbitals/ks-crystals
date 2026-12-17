import ThermalCrystals.Ground.TwoHoleTailPhysicalStatementLift
import ThermalCrystals.Ground.GenericTwoTagExteriorMask
import ThermalCrystals.Ground.GenericAngularSupportedColumn

/-! The output depth mask fixes every kinetic column under the sharp
statement projection, including the limiting width at depth four. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain
open private mask_fixed_iff from ThermalCrystals.Ground.GenericTwoTagExteriorOperator

/-- Smooth exterior support at width w implies sharp support at every
width d ≤ w. No idempotence of the smooth multiplier is used. -/
theorem physical_sharp_fixes_smooth (S : Lattice) (n : ℕ) (X Y : Cell)
    {d w : ℝ} (hw : 0 < w) (hd : d ≤ w) (u : ColumnSpace' S n) :
    twoHoleMask S n X Y d (twoHoleSmoothMask S n X Y w u) =
      twoHoleSmoothMask S n X Y w u := by
  apply (mask_fixed_iff _).mpr
  filter_upwards [twoHoleSmoothMask_exterior S n X Y hw u] with p hp
  intro out
  exact hp (fun inside => out (fun i =>
    ⟨(mul_le_mul_of_nonneg_left hd zero_le_two).trans (inside i).1,
      (mul_le_mul_of_nonneg_left hd zero_le_two).trans (inside i).2⟩))

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' S nₛ
local notation "μ" => (volume : Measure Phys)

theorem physical_statement_depth_fixed (c R : Phys) {δ : ℝ} (hδ : 0 < δ)
    (i : ℕ) (hi : i ≤ 4) (u : Kₛ) :
    twoHoleMask S nₛ (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ))
      (Γ.twoHoleDepthSmoothMask c R δ i u) = Γ.twoHoleDepthSmoothMask c R δ i u := by
  have h : (0:ℝ) < l := Nat.cast_pos.mpr (show 0 < l from hl)
  have wide : δ/2 ≤ (8*δ)/(2:ℝ)^i := by
    calc
      δ/2 = (8*δ)/(2:ℝ)^4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
  exact physical_sharp_fixes_smooth S nₛ (cellPoint S c) (cellPoint S R)
    (w := (8*δ)/(2:ℝ)^i/(l:ℝ)) (by positivity)
    (div_le_div_of_nonneg_right wide h.le) u

/-- Resolve the Hilbert space structure before specializing to the
physical exterior subspace. -/
abbrev PhysicalStatementGate (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] :=
  Lp B 2 μ →L[ℂ] Lp B 2 μ

abbrev physicalGateValue {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (J : PhysicalStatementGate B) (v : Lp B 2 μ) : Phys → B :=
  lpValue (B := B) (J v)

/-- Use the actual weighted depth symbol, with any transverse cutoff.
The conclusion also applies to an input obtained as a kinetic weak limit. -/
theorem physical_statement_gate_fixed (c R : Phys) {δ : ℝ} (hδ : 0 < δ)
    (i : ℕ) (hi : i ≤ 4) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (Z ζ r_obs p q : ℝ) (a : Phys → ℝ)
    (J : PhysicalStatementGate Kₛ)
    (read : ∀ v : Lp Kₛ 2 μ, physicalGateValue (B := Kₛ) J v =ᵐ[μ]
      fun y => a y • twoHoleColumnMult S
      (Γ.twoHoleGateRep η hη c R Z ζ r_obs p q δ i) (lpValue (B := Kₛ) v y))
    (v : Lp Kₛ 2 μ) :
    ∀ᵐ y ∂μ, twoHoleMask S nₛ (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ))
      (physicalGateValue (B := Kₛ) J v y) = physicalGateValue (B := Kₛ) J v y := by
  filter_upwards [read v] with y hy
  rw [hy, ← Γ.twoHoleDepthMask_comp_weight η hη c R Z ζ r_obs p q δ i,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_smul_of_tower,
    Γ.physical_statement_depth_fixed c R hδ i hi]

end ThermalCrystals.Ground.GroundCell

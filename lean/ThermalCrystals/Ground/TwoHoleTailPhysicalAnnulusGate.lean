import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftPad
import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientGate
import ThermalCrystals.Ground.TwoHoleTailPhysicalRungSlice

/-! Pointwise contraction from the paid wider fibre to the original
output fibre. There is no translation after the weak limit. -/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ThermalCrystals.Ground.GroundCell
open private root_radial_both from ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientGate

local notation "volY" => (volume : Measure Phys)

theorem physical_radial_gate_norm {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {h₀ : ℝ} (pos : 0 < h₀) (j : ℕ) (T W L : K →L[ℂ] K)
    (factor : ∀ v, L (W v) = T v) (unit : ‖L‖ ≤ 1)
    (J J' : Lp K 2 volY →L[ℂ] Lp K 2 volY)
    (read : ∀ u, ⇑(J u) =ᵐ[volY] fun y => rootRadialCut h₀ j y • T (u y))
    (wide : ∀ u, ⇑(J' u) =ᵐ[volY] fun y => rootRadialCut h₀ (j+1) y • W (u y))
    (u : Lp K 2 volY) : ‖J u‖ ≤ ‖J' u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [read u, wide u] with y a b
  rw [a, b]
  by_cases off : rootRadialCut h₀ j y = 0
  · rw [off, zero_smul, norm_zero]
    exact norm_nonneg _
  have flat := (root_radial_both pos j 0 (by simpa using pos) y off).1
  have cutoff : |rootRadialCut h₀ j y| ≤ 1 := by
    unfold rootRadialCut ConormalInteriorStep.variableRadialCut
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have pay : ‖L (W (u y))‖ ≤ ‖W (u y)‖ :=
    (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right unit (norm_nonneg _)).trans_eq (one_mul _))
  rw [flat, one_smul, ← factor, norm_smul, Real.norm_eq_abs]
  exact ((mul_le_mul_of_nonneg_right cutoff (norm_nonneg _)).trans_eq (one_mul _)).trans pay

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)

/-- In particular j = 0 compares the literal masks of the first
retained family and the kinetic rows of the same chart. -/
theorem physical_literal_gate_norm {hN : M.q*l^3 = nₛ+2}
    {gr : GreenLocalRepresentative S Γ.cell.green}
    {X Y : Cell} {width C α : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width C) (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys)
    (Z ζ r_obs p q δg : ℝ) (hδg : 0 < δg) {h₀ : ℝ} (pos : 0 < h₀) :
    let d := fun k : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q ha mY (d k) (sg k) pos k
    ∀ j u, ‖(J j).value u‖ ≤ ‖(J (j+1)).value u‖ := by
  intro d sg J j
  let g := fun k : ℕ => Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
  let L := twoHoleColumnMult S (Γ.twoHoleGateRep η hη c R Z ζ r_obs 0 (-1/2) δg j)
  have fac := Γ.physical_literal_mixed_factor η hη c R Z ζ r_obs p q δg hδg j
  exact physical_radial_gate_norm pos j (twoHoleColumnMult S (g j))
    (twoHoleColumnMult S (g (j+1))) L fac.2.1 fac.2.2 (J j).value (J (j+1)).value
    (plateau_conormalGate_value_ae Q ha mY (d j) (sg j) _
      (radial_pad_smooth pos j).1 (radial_pad_smooth pos j).2)
    (plateau_conormalGate_value_ae Q ha mY (d (j+1)) (sg (j+1)) _
      (radial_pad_smooth pos (j+1)).1 (radial_pad_smooth pos (j+1)).2)

end ThermalCrystals.Ground.GroundCell

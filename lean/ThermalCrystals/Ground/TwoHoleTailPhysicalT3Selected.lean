import ThermalCrystals.Ground.TwoHoleTailPhysicalT3Literal
import ThermalCrystals.Ground.TwoHoleTailPhysicalT3Base
import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundRootTail
import ThermalCrystals.Ground.TwoHoleTailPhysicalProfiledPaired

/-! Select the depth-zero profile at p = q = 0 once. Its one Cr
supplies both the ground readout and the T3 trace. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

attribute [local irreducible] graph supported embed conormalEvaluation
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "L" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' L nₛ
local notation "volX" => (volume : Measure Phys)

/-- Use the actual common radius and a trace constant already
selected before the cell. The second site charge is the same ζ
for every l. -/
theorem physical_t3_of_retained (hn : 2 ≤ M.q*l^3)
    (green : GreenLocalRepresentative L Γ.cell.green) (c : Phys)
    (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (obs : ℝ)
    {qmax δ : ℝ} (hq : 0 ≤ qmax) (hδ : 0 < δ)
    {top j₀ m₀ Li : ℕ} (depth : 1 ≤ top) (one : 1 ≤ j₀) (late : Li ≤ l)
    (P : PhysicalPairProfile top)
    {r ε E₀ E₁ C Eroot Emax Cmax A : ℝ} (hε : 0 < ε) (he : ε < 1/4)
    (small : r ≤ 1) (core : r ≤ P.t/(2*((top:ℝ)+2))) (sy : r ≤ P.scales.h₀)
    (e₀ : 0 ≤ E₀) (h₀ : E₀ ≤ Eroot) (e₁ : 0 ≤ E₁) (h₁ : E₁ ≤ Emax)
    (hc : 0 ≤ C) (ce : C ≤ Cmax)
    (trace : PhysicalT3Trace (M.charge p_R.1) r (physicalT3Price (m₀+1) ε Eroot Emax Cmax)
      (((m₀+1:ℕ):ℝ)-ε) A)
    (family : PhysicalRetainedSections M c (crystalNucleus M p_R) η hη obs qmax δ
      P j₀ m₀ ε E₀ E₁ C Li) :
    let R := crystalNucleus M p_R
    TailPlateauT3 (fun z => Γ.twoHoleDepthSmoothMask c R δ 0
      (Γ.twoHoleAngularTail hn c R (m₀+1) z)) r r ((m₀:ℝ)+1-ε) A := by
  intro R
  let Z := twoHoleSiteCharge M l hl (greenProjection L c)
  let ζ := twoHoleSiteCharge M l hl (greenProjection L R)
  have tζ : PhysicalT3Trace ζ r (physicalT3Price (m₀+1) ε Eroot Emax Cmax)
      (((m₀+1:ℕ):ℝ)-ε) A := by
    have key : ζ = M.charge p_R.1 := twoHoleSiteCharge_greenProjection_nucleus M l hl p_R
    rwa [key]
  have rx : r ≤ P.r/8 := by
    have denom : 1 ≤ 2*((top:ℝ)+2) := by linarith only [Nat.cast_nonneg (α := ℝ) top]
    exact (core.trans (div_le_self P.ht.le denom)).trans P.tr.le
  have band : P.scales.h₀ ≤ P.b/4 := by linarith only [P.scales.endpoint, P.scales.pos]
  have cell := family l late hl
  refine cell.elim fun inner picked => (picked.2 Γ hn green).elim fun Q atWeights => ?_
  have room : j₀ < j₀+1 := Nat.lt_succ_self _
  have atCell := atWeights 0 0 le_rfl (by norm_num) le_rfl hq (j₀+1) room
  refine atCell.elim fun w atGraph => atGraph.2.elim fun outer atSteps =>
    atSteps.2.2.elim fun Cr atColumns => ?_
  have read := atGraph.1
  have rows := atSteps.1
  have crop := atColumns.1
  have lower := atColumns.2.1
  have paid := atColumns.2.2.2
  have root := Γ.physical_ground_root_tail hn c R hδ top Q P.hD P.hb P.hr P.rb inner 0
    η hη Z ζ obs 0 0 P.scales.pos band δ 0 (by rw [pow_zero, div_one])
    w (read.mono fun _ h => h.1) outer (fun j => (rows j).mask) (fun j => (rows j).cutoff)
    Cr crop (m₀+1)
  have value := Γ.physical_t3_base hn η c R Z ζ obs δ (m₀+1) _ rx sy root
  let Ft := fun z : Phys × Phys => Γ.twoHoleDepthSmoothMask c R δ 0
    (Γ.twoHoleAngularTail hn c R (m₀+1) z)
  have out := Γ.physical_t3_literal Q (conormalAlpha_pos P.hD) (mYb P.b) η hη c R Z ζ obs δ hδ
    depth P.scales P.cut (m₀ := m₀) one room hε he small core sy e₀ h₀ e₁ h₁ hc ce tζ Ft
    Cr lower paid value
  rw [Nat.cast_add, Nat.cast_one] at out
  exact out

end ThermalCrystals.Ground.GroundCell

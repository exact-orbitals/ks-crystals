import ThermalCrystals.Ground.TwoHoleTailPhysicalT3Retained
import ThermalCrystals.Ground.TwoHoleTailPhysicalAnnulusInputs
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedJet
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSection

/-! At fixed chart data choose only the graphs already in the
paid grid. The first and second tests use the same kinetic read
as the dilation. Statement-scale carrier lifts are unnecessary for T3. -/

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

open private output_radial_one from ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSection

set_option maxSynthPendingDepth 2 in
theorem physical_t3_literal {hN : M.q*l^3 = nₛ+2}
    {gr : GreenLocalRepresentative L Γ.cell.green} {X Y : Cell} {width Cf α b t : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width Cf) (ha : 0 < α)
    (mY : MeasurableSet (ball (0:Phys) b))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys)
    (Z ζ r_obs δ : ℝ) (hδ : 0 < δ)
    {top : ℕ} (depth : 1 ≤ top) (p₀ : PhysicalPairScales top b t) (e : PhysicalPairCut b)
    {j₀ m₀ Ncol : ℕ} (one : 1 ≤ j₀) (room : j₀ < Ncol)
    {r s ε E₀ E₁ C Eroot Emax Cmax A : ℝ}
    (hε : 0 < ε) (he : ε < 1/4) (small : r ≤ 1) (core : r ≤ t/(2*((top:ℝ)+2)))
    (sy : s ≤ p₀.h₀) (e₀ : 0 ≤ E₀) (h₀ : E₀ ≤ Eroot) (e₁ : 0 ≤ E₁) (h₁ : E₁ ≤ Emax)
    (hc : 0 ≤ C) (ce : C ≤ Cmax)
    (trace : PhysicalT3Trace ζ s (physicalT3Price (m₀+1) ε Eroot Emax Cmax)
      (((m₀+1:ℕ):ℝ)-ε) A) (Ft : Phys × Phys → Kₛ) :
    let E := conormalEvaluation Q α
    let G := conormalTransverseChart Q ha mY
    let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs 0 (0+(j:ℝ)/2) δ j
    let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs 0 (0+(j:ℝ)/2) δ j
    let J := fun j => conormalDriftRadialGate Q ha mY (d j) (sg j) p₀.pos j
    let W := twoHoleColumnMult L (Γ.twoHoleWeightRep η hη c R Z ζ r_obs (-0) (-(0+1/2)))
    let S := graphShift E mY e.η e.sm e.cp e.off
    ∀ Cr : PhysicalChartColumns (ipF := physicalGraphIP E mY) G.kinetic Ncol,
    PhysicalLowerSections (ipF := physicalGraphIP E mY) G (J 1) (p₀.χ 1)
      Cr.column S p₀.step j₀ m₀ ε E₀ E₁ →
    (∀ w : List ConormalGenerator, w.length ≤ j₀ → ∀ i,
      PhysicalPairedSections (ipF := physicalGraphIP E mY) G J p₀.χ
        (W.compLpL 2 volX) (Cr.column w) i (cutMul e.η e.sm e.cp) p₀.step m₀ ε E₁ C) →
    (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        (J 0).value.compLp (angularTail (m₀+1) (G.kinetic.compLp (Cr.column []))) x y =
          Real.exp (ζ * ‖y‖) • Ft (x,y)) →
    TailPlateauT3 Ft r s (((m₀+1:ℕ):ℝ)-ε) A := by
  intro E G d sg J W S Cr lower paid value
  letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) := physicalGraphIP E mY
  let inj := conormalEvaluation_injective Q ha
  have inputs := Γ.physical_literal_shell_inputs Q ha mY η hη c R Z ζ r_obs 0 0 δ hδ depth p₀ e
  let T := twoHoleColumnMult L (Γ.twoHoleGateRep η hη c R Z ζ r_obs 0 0 δ 0)
  have gate (v : Lp Kₛ 2 volX) :
      ∀ᵐ y ∂volX, y ∈ ball (0:Phys) p₀.h₀ → (J 0).value v y = T (v y) := by
    have read := plateau_conormalGate_value_ae Q ha mY (d 0) (sg 0)
      (rootRadialCut p₀.h₀ 0) (radial_pad_smooth p₀.pos 0).1 (radial_pad_smooth p₀.pos 0).2 v
    filter_upwards [read] with y hy inside
    simpa only [output_radial_one p₀.pos inside, one_smul, Nat.cast_zero, zero_div, add_zero, T] using hy
  have graphs (w : List ConormalGenerator) (hw : w.length ≤ j₀) :
      ∃ V : Fin 3 → GraphColumn E mY, ∀ i, ∀ᵐ x ∂volX, (G.kinetic.compLp (V i)) x =
        p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (Cr.column w)) x) :=
    ⟨fun i => (paid w hw i).choose, fun i => (paid w hw i).choose_spec.2.1⟩
  obtain ⟨V, read⟩ := graphs [] (Nat.zero_le _)
  obtain ⟨V', read'⟩ := graphs [.dilation] one
  refine physical_retained_t3 (ipF := ip) G p₀ hε he J (W.compLpL 2 volX) (cutMul e.η e.sm e.cp)
    S Cr room (physical_kinetic_rows E inj mY p₀) inputs.1 inputs.2 lower one paid V V' read read'
    small core e₀ h₀ e₁ h₁ hc ce sy trace T gate Ft ?_ ?_ value
  · intro i
    exact physical_tail_first T _ _ (physical_graph_tail_axis E inj mY (Cr.column []) i (m₀+1))
  · intro i j
    exact Γ.physical_literal_tail_derivative Q ha mY η hη c R Z ζ r_obs 0 0 δ le_rfl le_rfl
      hδ p₀ (Cr.column []) (V i) i (read i) j (m₀+1)

end ThermalCrystals.Ground.GroundCell

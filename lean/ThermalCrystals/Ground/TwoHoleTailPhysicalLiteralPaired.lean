import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedScales
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedChart
import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralSecond
import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftPad

/-! The output mask stays at rung zero. The inverse spectator multiplier
has no y cutoff. The wider mask at rung one is the same in the finite
first-family payment, both endpoint identities and local graph read. -/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
local notation "μ" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

local notation "L" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' L nₛ

/-- Use with the two outputs of physical_source_grid at a fixed word.
The step sequence and multiplicative plateau come from the same scales. -/
theorem physical_literal_paired {hN : M.q*l^3 = nₛ+2}
    {gr : GreenLocalRepresentative L Γ.cell.green} {X Y : Cell} {width C α b t : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width C) (ha : 0 < α)
    (mY : MeasurableSet (ball (0:Phys) b))
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (c R : Phys)
    (Z ζ r_obs p q δg : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hδg : 0 < δg)
    {top m₀ : ℕ} (depth : 1 ≤ top) (p₀ : PhysicalPairScales top b t)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    {ε E₁ Csecond : ℝ} (hε : 0 < ε) (he : ε < 1/4) :
    let E := conormalEvaluation Q α
    let G := conormalTransverseChart Q ha mY
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q ha mY (d k) (sg k) p₀.pos k
    let B := twoHoleColumnMult L (Γ.twoHoleWeightRep ηs hηs c R Z ζ r_obs (-p) (-(q+1/2)))
    let S := graphShift E mY η sm cp off
    let mη := cutMul η sm cp
    letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier mY)) (K := Kₛ) (embed E mY)
    ‖B‖ ≤ 1 ∧ ∀ (U : GraphColumn E mY) (i : Fin 3),
      PhysicalAxisBase (ipF := ip) G (J 1) (p₀.χ 1) U
        (fun m => S (p₀.step m • EuclideanSpace.single i 1)) p₀.step E₁ →
      PhysicalPaidGrid G.fibre (J 0).value (p₀.χ 0) (G.kinetic.compLp U) mη p₀.step i m₀ ε Csecond →
      PhysicalPairedSections (ipF := ip) G J p₀.χ (B.compLpL 2 μ) U i mη p₀.step m₀ ε E₁ Csecond := by
  intro E G d sg J B S mη
  have hb : 0 < b := by linarith only [p₀.width, p₀.pos]
  have outer (j : Fin 3) (n : ℕ) :=
    Γ.physical_literal_second_gate Q ha mY ηs hηs c R Z ζ r_obs p q δg hp hq hδg
      hb p₀.pos p₀.endpoint η mη flat j (p₀.step n)
      (by linarith only [p₀.half j n, p₀.pos])
  refine ⟨(outer 0 0).1, ?_⟩
  intro U i base paid
  let T := twoHoleColumnMult L (Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+((1:ℕ):ℝ)/2) δg 1)
  have inner (m : ℕ) (u : Lp Kₛ 2 μ) :
      (J 1).value (physicalAxisOp (K := Kₛ) mη p₀.step i m u) =
        (J 1).value (yQuot i (p₀.step m) u) := by
    refine physical_inner_cut_read (J 1).value (rootRadialCut p₀.h₀ 1) η mη T
      (plateau_conormalGate_value_ae Q ha mY (d 1) (sg 1) _
        (radial_pad_smooth p₀.pos 1).1 (radial_pad_smooth p₀.pos 1).2) ?_ i (p₀.step m) u
    intro y hy
    have inside := physical_radial_root_support p₀.pos p₀.room 1 depth (subset_tsupport _ hy)
    exact flat (closedBall_subset_ball (by linarith only [hb] : b/4 < b/2) inside)
  let inj := conormalEvaluation_injective Q ha
  exact physical_paired_chart (embed_injective E inj mY) U i mη S
    (fun h => graphShift_kinetic E mY η sm cp off h inj) p₀.step p₀.nz p₀.unit p₀.lim J
    (B.compLpL 2 μ) p₀.cuts (p₀.nest 0) hε he inner (fun j n => (outer j n).2) base paid

end ThermalCrystals.Ground.GroundCell

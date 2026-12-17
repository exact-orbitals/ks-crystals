import ThermalCrystals.Ground.TwoHoleTailPhysicalTailDerivative
import ThermalCrystals.Ground.TwoHoleTailPhysicalPlainQuotient
import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralPaired

/-! The projected kinetic target is a weak second y derivative on
the original plateau. The first axis belongs to the actual root word,
and the second uses the graph selected from that word's first family. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
attribute [local irreducible] graph supported embed

open ConormalInteriorStep

private theorem wider_radial_one {r : ℝ} (hr : 0 < r) {y : Phys} (hy : y ∈ ball (0:Phys) r) :
    rootRadialCut r 1 y = 1 := by
  apply variableRadialCut_core
  · simp only [Nat.cast_one]
    linarith
  · simp only [Nat.cast_one]
    linarith only [hr, mem_ball_zero_iff.mp hy]

-- Commute the two maps before specializing the source fibre to the graph.
private theorem tail_axis_of_maps {W K : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P D : W →L[ℂ] Lp K 2 μ) (V : Lp W 2 μ) (j : Fin 3) (k : ℕ)
    (weak : ∀ u : Lp W 2 μ, HasSliceAxisDerivative j (P.compLp u) (D.compLp u)) :
    HasSliceAxisDerivative j (angularTail k (P.compLp V)) (angularTail k (D.compLp V)) := by
  rw [angularTail_compLp_between k P V, angularTail_compLp_between k D V]
  exact weak (angularTail k V)

theorem physical_graph_tail_axis {Q K : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
    (V : GraphColumn E mY) (j : Fin 3) (k : ℕ) :
    HasSliceAxisDerivative j (angularTail k ((supportedChart E inj mY).kinetic.compLp V))
      (angularTail k (((supportedChart E inj mY).dy j).compLp V)) := by
  letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q mY)) (K := K) (embed E mY)
  exact @tail_axis_of_maps ↥(graph (embed E mY)) K _ ip _ _ _ _
    (supportedChart E inj mY).kinetic ((supportedChart E inj mY).dy j) V j k
    (fun u => kinetic_column_weak E inj mY u j)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
attribute [local irreducible] graph supported embed conormalEvaluation

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

local notation "L" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' L nₛ

theorem physical_literal_tail_derivative {hN : M.q*l^3 = nₛ+2}
    {gr : GreenLocalRepresentative L Γ.cell.green} {X Y : Cell} {width C α b t : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width C) (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (c R : Phys)
    (Z ζ r_obs p q δg : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hδg : 0 < δg)
    {top : ℕ} (p₀ : PhysicalPairScales top b t) :
    let E := conormalEvaluation Q α
    let G := conormalTransverseChart Q ha mY
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q ha mY (d k) (sg k) p₀.pos k
    let T := twoHoleColumnMult L (Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p q δg 0)
    let B := twoHoleColumnMult L (Γ.twoHoleWeightRep ηs hηs c R Z ζ r_obs (-p) (-(q+1/2)))
    ∀ (U V : GraphColumn E mY) (i : Fin 3),
      (∀ᵐ x ∂μ, (G.kinetic.compLp V) x =
        p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp U) x)) →
      ∀ (j : Fin 3) (k : ℕ),
      PhysicalTailDerivative T (t/(2*((top:ℝ)+2))) p₀.h₀ j
        (angularTail k ((G.dy i).compLp U))
        (angularTail k ((B.compLpL 2 μ).compLp ((G.dy j).compLp V))) := by
  intro E G d sg J T B U V i read j k
  let W := twoHoleColumnMult L (Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+((1:ℕ):ℝ)/2) δg 1)
  have cancel (f : Kₛ) : T (B (W f)) = T f := by
    have inv := Γ.physical_inverse_weight ηs hηs c R Z ζ r_obs p q δg hp hq hδg 0
    simpa only [W, T, B, Nat.cast_one] using inv.2 f
  have gate (v : Lp Kₛ 2 μ) : ∀ᵐ y ∂μ, y ∈ ball (0:Phys) p₀.h₀ → (J 1).value v y = W (v y) := by
    have h : ⇑((J 1).value v) =ᵐ[μ] fun y => rootRadialCut p₀.h₀ 1 y • W (v y) :=
      plateau_conormalGate_value_ae Q ha mY (d 1) (sg 1) _
        (radial_pad_smooth p₀.pos 1).1 (radial_pad_smooth p₀.pos 1).2 v
    filter_upwards [h] with y hv hy
    rw [hv, TransverseDomain.wider_radial_one p₀.pos hy, one_smul]
  have unit (r : ℝ) : |p₀.χ 0 r| ≤ 1 :=
    (abs_of_nonneg (p₀.cuts.pos 0 r)).trans_le (p₀.cuts.unit 0 r)
  exact physical_local_tail_derivative T B W cancel (J 1).value _ _ gate
    (p₀.χ 0) (p₀.χ 1) (p₀.cuts.meas 0) unit (p₀.nest 0) (p₀.cuts.core 0)
    ((G.dy i).compLp U) (G.kinetic.compLp V) ((G.dy j).compLp V) j k read
    (physical_graph_tail_axis E (conormalEvaluation_injective Q ha) mY V j k)

end ThermalCrystals.Ground.GroundCell

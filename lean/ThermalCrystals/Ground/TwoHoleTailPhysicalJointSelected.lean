import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputLiteral
import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundRootTail
import ThermalCrystals.Ground.TwoHoleTailPhysicalProfiledPaired
import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedFamily
import ThermalCrystals.Ground.TwoHoleTailPhysicalJointFamily
import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralJet

/-! At a selected depth take one fine carrier before all weights.
Its actual Cr supplies the root read, the paid rows, the fixed output fields,
the projected rows and the local second y jet, attached to one selected conormal
family. The statement form is the caller's common form. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

/-- Apply the four maxima from physical_retained_uniform. -/
theorem physical_output_price_le {E₀ E₁ C B Eroot Emax Cmax Amax : ℝ}
    (h : 0 ≤ E₀) (h₀ : E₀ ≤ Eroot) (h₁ : E₁ ≤ Emax) (hc : C ≤ Cmax) (hb : B ≤ Amax) :
    max 1 B * physicalOutputCap E₀ E₁ C ≤
      max 1 Amax * physicalOutputCap Eroot Emax Cmax := by
  have pos : 0 ≤ physicalOutputCap E₀ E₁ C := h.trans (le_max_left _ _)
  refine mul_le_mul (max_le_max le_rfl hb) ?_ pos (zero_le_one.trans (le_max_left _ _))
  unfold physicalOutputCap
  exact max_le_max h₀ (max_le_max (by linarith only [h₁]) (by linarith only [hc]))

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

attribute [local irreducible] graph supported embed conormalEvaluation
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "L" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' L nₛ
local notation "volX" => (volume : Measure Phys)

set_option maxSynthPendingDepth 2 in
theorem physical_joint_of_retained (hn : 2 ≤ M.q*l^3)
    (green : GreenLocalRepresentative L Γ.cell.green) (c R : Phys)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (obs : ℝ)
    {qmax δ Cs : ℝ} (hδ : 0 < δ) (i : ℕ) (hi : i ≤ 4) (hs : 0 ≤ Cs)
    (Qs : Γ.NormingExteriorForm (Nat.sub_add_cancel hn).symm green (greenProjection L c)
      (greenProjection L R) ((δ/2)/(l:ℝ)) Cs)
    {top j₀ m₀ Li : ℕ} (late : Li ≤ l) (P : PhysicalPairProfile top)
    {r ε E₀ E₁ C : ℝ} (hε : 0 < ε) (he : ε < 1/4)
    (core : r ≤ P.t/(2*((top:ℝ)+2))) (sy : r ≤ P.scales.h₀)
    (family : PhysicalRetainedSections M c R η hη obs qmax (δ/(2:ℝ)^i)
      P j₀ m₀ ε E₀ E₁ C Li) :
    let X := greenProjection L c
    let Y := greenProjection L R
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    let δg := δ/(2:ℝ)^i
    let p₀ := P.scales
    let e := P.cut
    ∃ Qf : Γ.NormingExteriorForm (Nat.sub_add_cancel hn).symm green X Y
      ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) P.Cf,
    ∀ p q : ℝ, 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ qmax →
      let E := conormalEvaluation Qf (2*P.D)
      let G := conormalTransverseChart Qf (conormalAlpha_pos P.hD) (mYb P.b)
      let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ obs p (q+(j:ℝ)/2) δg j
      let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ obs p (q+(j:ℝ)/2) δg j
      let J := fun j => conormalDriftRadialGate Qf (conormalAlpha_pos P.hD) (mYb P.b)
        (d j) (sg j) p₀.pos j
      let W := twoHoleColumnMult L (Γ.twoHoleWeightRep η hη c R Z ζ obs (-p) (-(q+1/2)))
      ∃ Cr : PhysicalChartColumns (ipF := physicalGraphIP E (mYb P.b)) G.kinetic (j₀+1),
        (∀ k : ℕ, ∀ᵐ x ∂volX, x ∈ ball (0:Phys) r → ∀ᵐ y ∂volX, y ∈ ball (0:Phys) r →
          physicalSlotValue (K := Kₛ) ((J 0).value.compLp
            (angularTail k (G.kinetic.compLp (Cr.column [])))) x y =
            Γ.twoHoleDepthSmoothMask c R δ i (Γ.twoHoleWeightMul η c R Z ζ obs p q
              (Γ.twoHoleGaugedAngularTail hn c R ζ k (x,y)))) ∧
        (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ axis,
          PhysicalPairedSections (ipF := physicalGraphIP E (mYb P.b)) G J p₀.χ
            (W.compLpL 2 volX) (Cr.column σ) axis (cutMul e.η e.sm e.cp) p₀.step m₀ ε E₁ C) ∧
        PhysicalJointFamily (ipF := physicalGraphIP E (mYb P.b)) G J p₀.χ (W.compLpL 2 volX)
          Cr.column j₀ m₀ Qs.evaluation r r ε (max 1 ((1+Cs)*(2*P.D)) * physicalOutputCap E₀ E₁ C) := by
  intro X Y Z ζ δg p₀ e
  have rx : r ≤ P.r/8 := by
    have denom : 1 ≤ 2*((top:ℝ)+2) := by linarith only [Nat.cast_nonneg (α := ℝ) top]
    exact (core.trans (div_le_self P.ht.le denom)).trans P.tr.le
  have band : P.scales.h₀ ≤ P.b/4 := by linarith only [P.scales.endpoint, P.scales.pos]
  have cell := family l late hl
  refine cell.elim fun inner picked => (picked.2 Γ hn green).elim fun Qf atWeights => ?_
  refine ⟨Qf, ?_⟩
  intro p q hp hp₂ hq hqm E G d sg J W
  have atCell := atWeights p q hp hp₂ hq hqm (j₀+1) (Nat.lt_succ_self _)
  refine atCell.elim fun w atGraph => atGraph.2.elim fun outer atSteps =>
    atSteps.2.2.elim fun Cr atColumns => ?_
  have read := atGraph.1
  have rows := atSteps.1
  have crop := atColumns.1
  have out := atColumns.2.2.1
  have paid := atColumns.2.2.2
  refine ⟨Cr, ?_, paid, ?_⟩
  · intro k
    have root := Γ.physical_ground_root_tail hn c R (δg := δg) (by unfold δg; positivity)
      top Qf P.hD P.hb P.hr P.rb inner 0 η hη Z ζ obs p q p₀.pos band δ i rfl
      w (read.mono fun _ h => h.1) outer (fun j => (rows j).mask) (fun j => (rows j).cutoff)
      Cr crop k
    filter_upwards [root] with x hx inside
    filter_upwards [hx (ball_subset_closedBall (ball_subset_ball rx inside))] with y hy innerY
    exact hy (ball_subset_ball sy innerY)
  · have output := Γ.physical_output_literal c R Qf Qs (conormalAlpha_pos P.hD) P.hf hs
      (mYb P.b) η hη Z ζ obs p q hδ i hi p₀ e (s := r) hε he core Cr out.2 paid
    let inj := conormalEvaluation_injective Qf (conormalAlpha_pos P.hD)
    refine physical_joint_family (ipF := physicalGraphIP E (mYb P.b)) G J p₀.χ
      (W.compLpL 2 volX) _ ?_ ?_
    · exact physical_projected_family (ipF := physicalGraphIP E (mYb P.b)) G p₀
        (physical_projected_rows E inj (mYb P.b) p₀) Cr
        (Nat.lt_succ_self j₀) J (W.compLpL 2 volX) (cutMul e.η e.sm e.cp) core paid output
    · exact Γ.physical_literal_word_jet Qf (conormalAlpha_pos P.hD) (mYb P.b)
        η hη c R Z ζ obs p q δg hp hq (by unfold δg; positivity) p₀ core sy j₀ _

end ThermalCrystals.Ground.GroundCell

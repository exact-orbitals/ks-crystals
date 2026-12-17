import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundYData
import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundPair
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedRows
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginBase
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPadCaller
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedWitness

/-! Select the root and the physical tower once, before either
displacement. The two pad constructors use the very same outer row.
Only the first pad spends the extra first-order reserve. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep ConormalChartColumns

attribute [local irreducible] graph supported embed conormalEvaluation
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

open private selectedWide selected_width selected_rungs selected_reverse selected_half
  selected_first_signature from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginBase
open private selected_glue_at_budget from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPadCaller

set_option maxHeartbeats 600000 in
/-- The last three ground inputs are exactly the retained readout,
unused equation and selected family at order Ny+1. The same finite
first pad is available on all three auxiliary directional sequences. -/
theorem physical_selected_pads {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    (c R : Phys) {C D b r δg h₀ : ℝ} (top : ℕ) (hδg : 0 < δg)
    (Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (hh₀ : 0 < h₀)
    (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (Z ζ r_obs p q : ℝ)
    {ζmax A : ℝ} (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax) (hA : 0 ≤ A)
    (bound : ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η) (hη : ∀ y, |η y| ≤ 1)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (closedBall (0:Phys) (15*b/16)))
    {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ}
    (cuts : PhysicalRootCutoffs top t c₀ χ) (tr : t ≤ r/8)
    (ht : 0 < t) (t1 : t ≤ 1) (rb : r ≤ b/2) (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    {K L : ℕ → ℝ} (nnK : ∀ i, 0 ≤ K i) (nnL : ∀ i, 0 ≤ L i)
    (charts : HasPhysicalConormalCharts Q b r D hD K L)
    {a : ℝ} (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (K₂ Ncol j₀ m₀ N : ℕ) (hK : 1 ≤ K₂)
    {Zmax κmax cS A₀ : ℝ} (hZ : Z ≤ Zmax) (hκ : C+ζ^2/2 ≤ κmax)
    (hA₀ : 0 ≤ A₀)
    (cut : ∀ j ≤ top, ∀ y, |rootRadialCut h₀ j y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|)
    (partialCut : ∀ j ≤ top, ∀ i y, |cutoffPartial (rootRadialCut h₀ j) i y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|) :
    let Ny := N+1 + conormalDepth j₀ m₀
    ∀ budget : top = 2*((Ny+1) + conormalDepth j₀ m₀)+4,
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let g := fun k : ℕ => Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k
    let J₂ := fun h k => conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k h
    let C₁ := (2*D)*(2*conormalJetCap K K₂ + conormalJetCap L K₂)
    let C₂ := (2*D)*conormalJetCap L K₂
    let Cy := |2*D| * conormalJetCap K (K₂+1)
    let Cy₂ := |2*D| * conormalJetCap K (K₂+2)
    let Md := physicalDriftCost ζmax 1 A
    let B := max ((A₀*cS)^2) (A₀^2)
    let act := fun x (p q : supported Q.Carrier (mYb b)) =>
      (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E (mYb b))
    (∀ j ≤ top, ∀ z, (∑ i, ∑ k, ((d j).d i k z)^2) ≤ cS^2 * (g (j+1) z)^2) →
    ∀ (outer : ℕ → ConormalInteriorStep G) (w : GraphColumn E (mYb b)) (ε E₀ : ℝ),
      (outer Ncol).PhysicalReadout (conormalFixedGate Q hD (mYb b) hb Ncol)
        (ball 0 (conormalFixedRadius r Ncol)) (conormalFixedXCut r Ncol) Z ζ C act →
      (outer Ncol).Row ((List.range Ncol).foldl (fun v j => (outer j).crop v) w) →
      PhysicalWiderFamily (ipF := ip) G J χ Ncol j₀ m₀ (Ny+1) ε (r/8) Z ζ C act outer w E₀ →
      ∃ (Cr : PhysicalChartColumns (ipF := ip) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
        physicalShiftRoot (ipF := ip) G Cr = (List.range Ncol).foldl (fun v j => (outer j).crop v) w ∧
        (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 (r/8)) (s j).χ Z ζ C act ∧
          (s j).Row (physicalShiftRoot (ipF := ip) G Cr)) ∧
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 → selectedWide (ipF := ip) G J χ Cr j₀ m₀ (Ny+1) ε δ E₀) ∧
        (∀ (h : Phys) (cₛ : ℝ), ‖h‖ < h₀ → |cₛ| * ‖h‖ ≤ 1 →
          let Cq := physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ
          PhysicalYPadReadout (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
            (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
            G Cr Cq J (J₂ h) χ K₂ (2*Ny+4) Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀) ∧
        ∀ (h k : Phys) (hh : ‖h‖ < h₀/2) (hk : ‖k‖ < h₀/2) (cₛ cₜ : ℝ),
          |cₛ| * ‖h‖ ≤ 1 → |cₜ| * ‖k‖ ≤ 1 →
          let width := selected_width (selected_rungs (N := N) (d := conormalDepth j₀ m₀) budget).1 hh₀ room
          let oh := selected_reverse inner width h (by linarith only [hh, hh₀])
          let ok := selected_reverse inner width k (by linarith only [hk, hh₀])
          let S := graphShift E (mYb b) η sm cp off h
          let S' := graphShift E (mYb b) _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
          let T := graphShift E (mYb b) η sm cp off k
          let T' := graphShift E (mYb b) _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
          let Dᵢ := driftForm E inj (mYb b) η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
          let Dⱼ := driftForm E inj (mYb b) η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
          let Ci := physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ
          let Cj := physicalCutQuotient E inj (mYb b) η sm cp off k Cr cₜ
          let Cij := physicalCutQuotient E inj (mYb b) η sm cp off k Ci cₜ
          PhysicalPairPad (ipF := ip) G Cr Ci Cj Cij J (J₂ h) (J₂ k) (J₂ (h+k)) χ s
            S S' T T' Dᵢ Dⱼ cₛ cₜ Z ζ K₂ (2*N+4) Zmax ζmax κmax C₁ C₂ Cy Cy₂ A (r/8) t B c₀ := by
  have first := selected_glue_at_budget Γ c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
    hζ hζm hA bound η sm cp hη off flat cuts tr ht t1 rb inner nnK nnL charts F field mat ba
    K₂ Ncol j₀ m₀ N hK hZ hκ hA₀ cut partialCut (cS := cS)
  intro Ny budget
  have half : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)) := selected_half (η := η) hb flat
  have rungBounds := selected_rungs (N := N) (d := conormalDepth j₀ m₀) (top := top) budget
  have two : 2*N+4+1 ≤ top := rungBounds.2.2
  intro E inj G g d sg J J₂ C₁ C₂ Cy Cy₂ Md B act
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  intro dsum outer w ε E₀ read unused family
  have atBudget := first budget
  have atColumn := atBudget dsum outer w ε E₀
  have selected := atColumn read unused family
  refine SelectedPad.attachPair (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
    (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
    (Ncol := Ncol) G (outer Ncol) unused selected ?_
  intro Cr s rows origin
  intro h k hh hk cₛ cₜ hs ks width' oh ok
  exact Γ.physical_ground_pair c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
    hζ hζm hA bound η sm cp hη off half h k hh hk width' oh ok hs ks
    cuts tr ht t1 rb inner nnK nnL charts F field mat ba
    K₂ Ncol (2*N+4) hK two hZ hκ hA₀ cut partialCut dsum Cr s (outer Ncol) rows read origin

end ThermalCrystals.Ground.GroundCell

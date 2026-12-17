import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPaidFinish
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPadBridge
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginChart

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep ConormalChartColumns

attribute [local irreducible] graph supported embed conormalEvaluation
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

open private selected_pad_at_chart from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPadBridge

open private selected_axis_at_budget selected_first_signature selected_consume_axis from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginBase
open private selected_result_at_indices from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginBase

open private selected_finish_paid from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPaidFinish

/-- Produce the first pad on the selected tower before introducing the pair. -/
private theorem selected_glue_at_budget {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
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
    selected_first_signature Γ c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
      hζ hζm hA bound η sm cp hη off flat cuts tr ht t1 rb inner nnK nnL charts F field mat ba
      K₂ Ncol j₀ m₀ N hK hZ hκ hA₀ cut partialCut (cS := cS) := by
  delta selected_first_signature
  intro Ny budget
  intro E inj G g d sg J J₂ C₁ C₂ Cy Cy₂ Md B act
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
      (embed E (mYb b))
  intro dsum
  have axis := selected_axis_at_budget Γ c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
      hζ hζm hA bound η sm cp hη off flat cuts tr ht t1 rb inner nnK nnL charts F field mat ba
      K₂ Ncol j₀ m₀ N hK hZ hκ hA₀ cut partialCut (cS := cS) budget dsum
  have padAtChart := selected_pad_at_chart Γ (hN := hN) (gr := gr) c R
    (C := C) (D := D) (b := b) (r := r) (δg := δg) (h₀ := h₀) top Q hD η sm cp off Ncol
  have atSupport := selected_finish_paid (A := Q.Carrier)
    (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
    E (mYb b) inj r h₀ η sm cp off Ncol padAtChart
  have atMasks := atSupport J J₂ χ K₂ Ny Zmax ζmax κmax C₁ C₂ Cy Md B c₀
  let fixed := fun z : ConormalInteriorStep G =>
    z.PhysicalReadout (conormalFixedGate Q hD (mYb b) hb Ncol)
      (ball 0 (conormalFixedRadius r Ncol)) (conormalFixedXCut r Ncol) Z ζ C act
  have takeRows := atMasks j₀ m₀ (Ny+1) top Z ζ C act budget.le fixed
  have result := takeRows axis
  intro outer w ε E₀ read unused family
  have atFamily := result outer w ε E₀
  have atUnused := atFamily read
  have atWide := atUnused unused
  have returned := atWide family
  exact returned

end ThermalCrystals.Ground.GroundCell

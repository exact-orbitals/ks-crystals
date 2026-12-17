import ThermalCrystals.Ground.PhysicalFrozenTestCore

/-! # The unrestricted spectator equation in the frozen chart -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff ENNReal
namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity ColumnEngine TransverseDomain PhysicalBoundary GateKinetic
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "Kₛ" => ColumnSpace' S ns
local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure P)
attribute [local instance] InnerProductSpace.complexToReal

/-- The full original kinetic law, with the exact spectator cutoff commutator,
the frozen energy and its multiplication remainder. -/
def UnrestrictedFrozenBalance (Γ : GroundCell M l hl) (hn : 2≤N)
    {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ} {gr : GreenLocalRepresentative S Γ.cell.green}
    {hN : N=ns+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
    (cut : FieldTagCutoffs S) (U : Lp Q.Carrier 2 volP) {V : Set Phys} (mV : MeasurableSet V)
    (t : PhysicalColumnFormTest Q.evaluation mV) (φ : Phys → ℂ) : Prop :=
    let v := fun y : Phys => embed Q.evaluation mV t.val.fst y
    let dv := fun (i : Fin 3) (y : Phys) => (t.val.snd i : Lp Kₛ 2 volY) y
    let X := greenProjection S c
    let Y := greenProjection S R
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    let T := twoHoleSmoothMask S ns X Y δ
    let deriv := twoHoleSmoothDerivatives S ns X Y δ
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let u := fun z : P => cuspGauge ζ z.2 • f (z.1+c) z.2
    let ux := fun (i : Fin 3) (z : P) => cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2
    let w := fun z : P => φ z.1 • v z.2
    let wx := fun (i : Fin 3) (z : P) => fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • v z.2
    let wy := fun (i : Fin 3) (z : P) => φ z.1 • dv i z.2
    let drift := fun z : P => ζ • ∑ i : Fin 3, cuspDirection i z.2 • uy i z
    let pole := fun z : P => (Z/‖z.1‖) • u z
    let mass := fun z : P => (ζ^2/2) • u z
    let source := fun z : P => (m z*cuspGauge ζ z.2) • spectatorCommutator deriv
      (Γ.twoColumnSpectatorJet hn (X+greenProjection S z.1,Y+greenProjection S z.2))
    let test := fun z : P => φ z.1 • t.val.fst.val z.2
    let frozen := fun z : P => inner ℝ (F.op 0 Fin.elim0 z.2 (U z)) (test z)
    let rem := fun z : P => inner ℝ (G.remainder 0 Fin.elim0 z (U z)) (test z)
    let overlap := fun z : P => (inner ℂ (Q.evaluation (U z)) (w z)).re
    MemLp source 2 volP ∧ Integrable (fun z => ⟪w z,source z⟫_ℂ) volP ∧
    (∀ i, Integrable (fun z => ⟪wx i z,ux i z⟫_ℂ) volP ∧ Integrable (fun z => ⟪wy i z,uy i z⟫_ℂ) volP) ∧
    Integrable frozen volP ∧ Integrable rem volP ∧ Integrable overlap volP ∧
    Integrable (fun z => ⟪w z,drift z⟫_ℂ) volP ∧ Integrable (fun z => ⟪w z,pole z⟫_ℂ) volP ∧
    Integrable (fun z => ⟪w z,mass z⟫_ℂ) volP ∧
    ((2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wx i z,ux i z⟫_ℂ)).re + ((2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wy i z,uy i z⟫_ℂ)).re +
      (∫ z, frozen z) + (∫ z, rem z) - C*(∫ z, overlap z) +
      (∫ z, ⟪w z,drift z⟫_ℂ).re - (∫ z, ⟪w z,pole z⟫_ℂ).re - (∫ z, ⟪w z,mass z⟫_ℂ).re =
      (∫ z, ⟪w z,source z⟫_ℂ).re

/-- Each Γ supplies the inhomogeneous equation for every vector in the
supported graph. The y support can be any measurable subset of the patch
whose closure is compact inside the outer plateau. -/
theorem frozen_graph_balance_of_joint (Γ : GroundCell M l hl) (hn : 2≤N)
    {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ} {gr : GreenLocalRepresentative S Γ.cell.green}
    {hN : N=ns+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (small : b≤a)
    (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    (U : Lp Q.Carrier 2 volP) (hu : ((fun z => Q.evaluation (U z)) =ᵐ[volP] fun z =>
      (cut.χ (z.1+c)*cut.η (z.2+R)*cuspGauge (twoHoleSiteCharge M l hl (greenProjection S R)) z.2) •
        twoHoleSmoothMask S ns (greenProjection S c) (greenProjection S R) δ
          (Γ.twoColumn hn (greenProjection S c+greenProjection S z.1,greenProjection S R+greenProjection S z.2))))
    {V W : Set Phys} (mV : MeasurableSet V) (cover : V⊆W) (compact : IsCompact W)
    (vy : V⊆ball 0 b) (t : PhysicalColumnFormTest Q.evaluation mV)
    {φ : Phys → ℂ} (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (fx : tsupport φ⊆ball 0 b)
    (px : ∀ x, φ x≠0 → cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1)
    (py : ∀ y∈V, cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) : Γ.UnrestrictedFrozenBalance hn F G cut U mV t φ := by
  unfold UnrestrictedFrozenBalance
  intro v dv X Y Z ζ T deriv m f dy u ux uy w wx wy drift pole mass source test frozen rem overlap
  have outside : ∀ᵐ y ∂volY, b≤‖y‖ → t.val.fst.val y=0 :=
    ((mem_supported_iff mV t.val.fst.val).mp t.val.fst.property).mono fun y hy big =>
      hy (fun p => (not_lt_of_ge big) (mem_ball_zero_iff.mp (vy p)))
  have law := Γ.twoColumn_gauged_graph_tensor_with_source hn c R Z ζ δ gr cut ix iy Q.evaluation
    (fun q => (Q.mem_domain_iff _).2 ⟨q,rfl⟩) mV cover compact t sφ cφ px py
  have split := Γ.unmasked_frozen_tensor_split hn F G small cut U φ (sφ.continuous.memLp_of_hasCompactSupport cφ) fx
    t.val.fst.val (Lp.memLp t.val.fst.val) outside v (embed_ae Q.evaluation mV t.val.fst).symm hu
  let q := fun z : P => (m z*cuspGauge ζ z.2) • conj (Γ.twoHoleRegularFormPair hN gr X Y Z ζ z.1 z.2
    (T (Γ.twoColumn hn (X+greenProjection S z.1,Y+greenProjection S z.2))) (w z))
  have hq : Integrable q volP := law.2.2.2.1
  have hreal : (∫ z, q z).re=(∫ z, (q z).re) := (Complex.reCLM.integral_comp_comm hq).symm
  exact ⟨law.1,law.2.1,law.2.2.1,split.1,split.2.1,split.2.2.1,law.2.2.2.2.1,
    law.2.2.2.2.2.1,law.2.2.2.2.2.2.1,
    signed_frozen_balance law.2.2.2.2.2.2.2 (hreal.trans split.2.2.2)⟩

end ThermalCrystals.Ground.GroundCell

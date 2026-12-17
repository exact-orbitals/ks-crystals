import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxDrift
import ThermalCrystals.Ground.TwoHoleGateTransport

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary Transport GateKinetic AxisBootstrap
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "H" => ColumnSpace' S n

private theorem same_inner {F : Type*} [SeminormedAddCommGroup F]
    (a b : InnerProductSpace ℝ F) (x y : F) :
    @inner ℝ F a.toInner x y = @inner ℝ F b.toInner x y :=
  (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two F _ a x y).trans
    (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two F _ b x y).symm

/-- Reorder the scalar product identity: the first term is read through the
source, the third through the drift. -/
private theorem mode_arrange {a a' k s s' h x y z : ℝ} (ha : a' = a) (hs : s' = -s) :
    a + k - s + h - x - y - z = a' + k + s' + h - x - y - z := by
  rw [ha, hs]; ring

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1900000 in
/-- Turn the weighted scalar flux identity into the ordered product. -/
theorem PhysicalSecondTagFields.m1_uniform_mode_product_of_flux {wt : TwoHoleWeightW1}
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative S E.cell.green}
    (hN : 2 ≤ M.q*l^3) (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ C a D : ℝ} {B : ℕ → ℝ} (hδ : 0 < δ)
    {Q : E.NormingExteriorForm hn green (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D)
    (d : ℕ) (i : Fin (2*d+1)) (j k : Fin 3)
    (χ : Cutoff (2*d+3)) (η : Cutoff 3) (Ω : Set (PartialWaveSpace d))
    (flat : ∀ x ∈ Ω, χ x = 1)
    {r s L Cy : ℝ} (lr : L ≤ r) (ls : L ≤ s)
    (sub : Ω ×ˢ tsupport (⇑η) ⊆ ball (0 : Chart d) L)
    {Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → H}
    (T : List (Fin (2*d+3)) → PartialWaveSpace d → Column 3 H)
    (V : Fin 3 → Chart d → H) (mv : ∀ t, MemLp (V t) 2 volume)
    (h : Column (2*d+3) (Column 3 H)) (u uj uk : Column (2*d+3) (Column 3 Q.Carrier)) :
    let m := 2*d+3
    let I := Q.evaluation.restrictScalars ℝ
    let G := F.varyingDomain ha hD
    let J := (energyValue I : energyGraph 3 I →L[ℝ] Column 3 H).comp G.toGraph.toContinuousLinearMap
    let t := wt
    let P := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ)
      t.exponents.1 t.exponents.2 δ 2)).restrictScalars ℝ
    let src := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    let B₁ := fun b => F.lp 1 (Fin.cons (yAxis b) Fin.elim0)
    let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
    let κ := twoHoleKappa Z d
    let shift := C+ζ^2/2
    TopZeroChartJet (d := d) (d+1) Cy r s (fun z => E.twoHoleDepthSmoothMask c R δ 2
      (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t (src z))) Y →
    ∀ (w : energyGraph m J) (A : G.Carrier →L[ℝ] G.Carrier),
      J.comp A = (P.compLpL 2 volume).comp J →
    (∀ (φ : PartialWaveSpace d → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ),
      tsupport φ ⊆ Ω →
      let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
      ∀ (ψ : Phys → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q.Carrier),
        let z := G.toGraph.symm (yGraphTest I ψ hs hc θ)
        let v := G.toGraph (A z)
        let q := energyTransverse I v
        let τ := yTestDerivative k (yTestDerivative j (⇑η * ψ))
        inner ℝ (probe b (energyTransverse J w)) (A (A z)) =
          inner ℝ (∫ x : Chart d, (φ x.1 * τ x.2) • P (src x)) (P (I θ)) +
          inner ℝ (m1ModeKinetic κ shift T φ) (energyValue I v) -
          (∑ e : Fin 3, inner ℝ (∫ x : Chart d, (φ x.1 * τ x.2) • liftDriftComponent ζ e x.2 • V e x)
            (P (I θ))) +
          inner ℝ (probe b h) (m1ChartTest I η v) -
          inner ℝ (secondTagFormAction B₂ (probe b u)) q -
          inner ℝ (secondTagFormAction (B₁ k) (probe b uj)) q -
          inner ℝ (secondTagFormAction (B₁ j) (probe b uk)) q) →
    let Id := ContinuousLinearMap.id ℝ H
    ∀ g : Fin 3 → Column m (energyGraph 3 Id),
      (∀ e, (energyValue Id : energyGraph 3 Id →L[ℝ] Column 3 H).compLpL 2 volume (g e) = cutColumn χ (topZeroSlices (V e))) →
      let drift := ∑ e, (m1DriftStep Id ζ e k).compLpL 2 volume (g e)
      M1ModeProduct κ shift I G.toGraph A η j Ω (energyTransverse J w) T
        (topZeroSlices (Y [] [j,k])) drift h B₂ (B₁ k) (B₁ j) u uj uk := by
  intro m I G J t P src B₁ B₂ κ shift jet w A cmp law Id g read drift
  have base : Y [] [] =ᵐ[volume.restrict (ball (0 : Chart d) L)] fun x => P (src x) := by
    filter_upwards [topZero_chart_jet_ball jet lr ls] with x e
    exact e.trans (GateTransport.observe E μ hμ c R Z ζ (o+ρ) δ t 2 (src x))
  intro φ hφ cφ support b ψ hs hc θ z v q
  have ft := m1_flux_test I G.toGraph A P η hs hc θ cmp
  have rep := ft.1
  have grad := ft.2
  have ext := m1_flux_source I η j k jet.1 measurableSet_ball base hφ cφ
    (fun _ h => sub ⟨support h.1,h.2⟩) hs hc v (P (I θ)) rep
  have radial := m1_flux_drift ζ j k χ mv g read hφ.continuous cφ
    (fun x hx => flat x (support hx)) (η.contDiff.mul hs) hc.mul_left (P (I θ))
  let τ := yTestDerivative k (yTestDerivative j (⇑η * ψ))
  have i1 : (∫ z : Space (2*d+3) × Phys, (φ z.1 * τ z.2) • P (src z)) =
      ∫ x : Chart d, (φ x.1 * τ x.2) • P (src x) := rfl
  have i2 (t : Fin 3) : @inner ℝ H physicalFluxColumnReal.toInner
      (∫ z : Space (2*d+3) × Phys, (φ z.1 * τ z.2) • liftDriftComponent ζ t z.2 • V t z) (P (I θ)) =
      inner ℝ (∫ x : Chart d, (φ x.1 * τ x.2) • liftDriftComponent ζ t x.2 • V t x) (P (I θ)) :=
    same_inner physicalFluxColumnReal MeasureTheory.L2.innerProductSpace _ _
  have ext' : inner ℝ (probe b (topZeroSlices (Y [] [j,k]))) (cutColumn η (energyValue I v)) =
      inner ℝ (∫ x : Chart d, (φ x.1 * τ x.2) • P (src x)) (P (I θ)) :=
    ext.trans ((same_inner physicalFluxColumnReal MeasureTheory.L2.innerProductSpace _ _).trans
      (congrArg (inner ℝ · (P (I θ))) i1))
  have e3 : inner ℝ (probe b drift) (energyGradient I j (cutEnergy I η v)) =
      -∑ t, inner ℝ (∫ x : Chart d, (φ x.1 * τ x.2) • liftDriftComponent ζ t x.2 • V t x) (P (I θ)) :=
    (congrArg (fun x => inner ℝ (probe b drift) x) (grad j)).trans
      (radial.trans (congrArg Neg.neg (Finset.sum_congr rfl fun t _ => i2 t)))
  exact (law φ hφ cφ support ψ hs hc θ).trans (mode_arrange ext' e3)

end ThermalCrystals.Ground.GroundCell

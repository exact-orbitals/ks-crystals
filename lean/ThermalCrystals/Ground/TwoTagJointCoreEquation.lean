module

public import ThermalCrystals.Ground.TwoTagJointCoreKinetic
public import ThermalCrystals.Ground.AngularGaugedPlateau

/-! The regular-form equation for the second-tag cusp-gauged column holds against compact graph
tests. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace ThermalCrystals.Ground
open ColumnRegularity Interacting LiftRegularity SmoothMultiplier
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => M.q*l^3-2
local notation "K" => ColumnSpace' S ns
local notation "P" => Phys × Phys
local notation "C6" => Euclid 6
local notation "μP" => (volume : Measure P)

set_option maxHeartbeats 4000000 in
/-- The kinetic, regular spectator form, drift and pole integrals satisfy the
tested equation for a compact graph test fixed by the spectator mask. -/
theorem twoColumn_yGauge_closedCore_equation (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (c R : Phys) (Z ζ δ : ℝ) (green : GreenLocalRepresentative S Γ.cell.green)
    (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c ∈ tsupport cut.χ → x ∈ ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R ∈ tsupport cut.η → y ∈ ball 0 (greenInjectivityRadius S))
    {b : SmoothMultiplier.Rep ns} (B : FirstDerivatives S b) (sym : ∀ (π : Equiv.Perm (Fin ns)) q, b (q ∘ π) = b q)
    (plateau : ∀ q, twoHoleSmoothRep ns (greenProjection S c) (greenProjection S R) δ q*b q = b q)
    (A : Q →L[ℂ] K) {U : Set C6} {D : Q → Prop}
    (pt : ∀ z ∈ U, (cut.χ =ᶠ[𝓝 ((jointTagCoords z).1+c)] fun _ => 1) ∧
      (cut.η =ᶠ[𝓝 ((jointTagCoords z).2+R)] fun _ => 1))
    (p : ProductChartGraph 6 Q K) (hp : p ∈ productChartCore A U D)
    (dom : ∀ᵐ z : P ∂μP, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ
      (A (p.1 (jointTagCoords.symm z))))
    (fixed : ∀ᵐ z : P ∂μP, twoHoleColumnMult S b (A (p.1 (jointTagCoords.symm z))) =
      A (p.1 (jointTagCoords.symm z))) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let T := twoHoleSmoothMask S ns X Y δ
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let F := fun x y => Γ.twoColumn hn (X+greenProjection S x,Y+greenProjection S y)
    let dF := fun x (i : Fin 3) y => Γ.twoColumnGradSecond hn i (X+greenProjection S x,Y+greenProjection S y)
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let ux := fun (i : Fin 3) (z : P) =>
      cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2
    let u := Fin.addCases (motive := fun _ => P → K) ux uy
    let w := fun z : P => A (p.1 (jointTagCoords.symm z))
    let q := fun z : P => (m z*cuspGauge ζ z.2 : ℝ) • conj
      (Γ.twoHoleRegularFormPair (n := ns) (by omega) green X Y Z ζ z.1 z.2 (T (F z.1 z.2)) (w z))
    let dr := fun z : P => m z • T (ζ • ∑ i : Fin 3, cuspDirection i z.2 • cuspGaugeD ζ (F z.1) (dF z.1) i z.2)
    let po := fun z : P => m z • T (cuspGauge ζ z.2 • ((Z/‖z.1‖) • F z.1 z.2))
    let ma := fun z : P => m z • T (cuspGauge ζ z.2 • ((ζ^2/2) • F z.1 z.2))
    Integrable q μP ∧ Integrable (fun z => ⟪w z, dr z⟫_ℂ) μP ∧
      Integrable (fun z => ⟪w z, po z⟫_ℂ) μP ∧ Integrable (fun z => ⟪w z, ma z⟫_ℂ) μP ∧
      (2:ℂ)⁻¹ * (∑ j : Fin 6, ∫ z : C6, ⟪(p.2 j) z,u j (jointTagCoords z)⟫_ℂ) +
        (∫ z, q z) + (∫ z, ⟪w z,dr z⟫_ℂ) - (∫ z, ⟪w z,po z⟫_ℂ) - (∫ z, ⟪w z,ma z⟫_ℂ) = 0 := by
  classical
  intro X Y T m F dF f dy ux uy u w q dr po ma
  have preserve : MeasurePreserving (⇑jointTagCoords.symm) μP volume :=
    MeasurePreserving.symm jointTagCoords.toHomeomorph.toMeasurableEquiv jointTagCoords_preserving
  have mw : MemLp w 2 μP := A.comp_memLp' ((Lp.memLp p.1).comp_measurePreserving preserve)
  let J := twoHoleColumnMult S b
  have hw : ∀ᵐ z : P ∂μP, J (J (w z)) = w z := fixed.mono fun _ h => (congrArg J h).trans h
  let rest := fun z : P => m z • T (cuspGauge ζ z.2 • Γ.twoHoleRestGraph hn X Y Z ζ z)
  have ext := Γ.twoColumn_yGauge_squared_form hn c R Z ζ δ green cut ix iy B sym plateau w mw dom
  let reg (z : P) (v : K) : ℂ := (m z*cuspGauge ζ z.2 : ℝ) • conj
    (Γ.twoHoleRegularFormPair (n:=ns) (by omega) green X Y Z ζ z.1 z.2 (T (F z.1 z.2)) v)
  have eq : q =ᵐ[μP] fun z => ⟪w z,rest z⟫_ℂ := by
    filter_upwards [ext.1, hw] with z h hz
    change reg z (J (J (w z))) = ⟪J (J (w z)), rest z⟫_ℂ at h
    change reg z (w z) = ⟪w z, rest z⟫_ℂ
    exact (congrArg (reg z) hz.symm).trans (h.trans (congrArg (fun v : K => inner ℂ v (rest z)) hz))
  have prod := Γ.twoColumn_yGauge_product_integrable hn c R Z ζ cut T w mw
  let k := Γ.gaugedTaggedKinetics hn c R ζ cut T
  have kx : Integrable (fun z => ⟪w z,(k z).1⟫_ℂ) μP := (prod.1 _ (Or.inl rfl)).2
  have ky : Integrable (fun z => ⟪w z,(k z).2⟫_ℂ) μP :=
    (prod.1 _ (Or.inr (Or.inr (Or.inl rfl)))).2
  have gp : Integrable (fun z => ⟪w z,po z⟫_ℂ) μP := (prod.1 _ (Or.inr (Or.inl rfl))).2
  have gm : Integrable (fun z => ⟪w z,ma z⟫_ℂ) μP :=
    (prod.1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2
  have gd : Integrable (fun z => ⟪w z,dr z⟫_ℂ) μP :=
    (prod.1 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2
  have gr : Integrable (fun z => ⟪w z,rest z⟫_ℂ) μP :=
    (prod.1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2
  refine ⟨gr.congr (Filter.EventuallyEq.symm eq), gd, gp, gm, ?_⟩
  have kin : (2:ℂ)⁻¹ * (∑ j : Fin 6, ∫ z : C6, ⟪(p.2 j) z,u j (jointTagCoords z)⟫_ℂ) =
      ∫ z : C6, ⟪A (p.1 z),(k (jointTagCoords z)).1 + (k (jointTagCoords z)).2⟫_ℂ :=
    Γ.twoColumn_yGauge_core_kinetic hn c R ζ cut T A pt hp
  let embed := jointTagCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have pair : (∫ z : C6, ⟪A (p.1 z),(k (jointTagCoords z)).1 + (k (jointTagCoords z)).2⟫_ℂ) =
      ∫ z : P, ⟪w z,(k z).1 + (k z).2⟫_ℂ := by
    rw [← jointTagCoords_preserving.integral_comp embed]
    apply integral_congr_ae
    exact .of_forall fun z => by simp only [w, jointTagCoords.symm_apply_apply]
  rw [kin, pair, integral_congr_ae eq]
  simp only [inner_add_right]
  rw [integral_add kx ky]
  have h : (∫ z, ⟪w z,(k z).1⟫_ℂ) - (∫ z, ⟪w z,po z⟫_ℂ) +
      (∫ z, ⟪w z,(k z).2⟫_ℂ) + (∫ z, ⟪w z,dr z⟫_ℂ) -
      (∫ z, ⟪w z,ma z⟫_ℂ) + (∫ z, ⟪w z,rest z⟫_ℂ) = 0 := prod.2
  linear_combination h

end GroundCell
end ThermalCrystals.Ground

module

public import ThermalCrystals.Ground.TwoTagAdjointTest
public import ThermalCrystals.Ground.AngularColumn
public import ThermalCrystals.Ground.MultiplierGroundChartJet
public import ThermalCrystals.Ground.ProductChartCore
public import ThermalCrystals.Ground.LiftSecondTagForm
public import ThermalCrystals.Ground.LiftInteriorEquation

/-! Compact energy tests fixed by a spectator mask belong to the closed span of smooth atoms
localized by the square of the successor mask. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

namespace ThermalCrystals.Ground.LiftRegularity

open ColumnRegularity

section MapRange

variable {n : ℕ} {Q K : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
local notation "volN" => (volume : Measure (Euclid n))

/-- The masked smooth test core is dense in every dimension. -/
private theorem productChartCore_map_range_nd (A : Q →L[ℂ] K)
    (B : Q →L[ℂ] Q) (J : K →L[ℂ] K) (rep : ∀ v, A (B v) = J (A v))
    {U : Set (Euclid n)} {D : Q → Prop} {p : ProductChartGraph n Q K}
    (hp : p ∈ productChartCore A U D) :
    (B.compLp p.1, fun j => J.compLp (p.2 j)) ∈ productChartCore A U (fun v => v ∈ Set.range B) := by
  let T : ProductChartGraph n Q K →L[ℂ] ProductChartGraph n Q K :=
    ((B.compLpL 2 volN).comp (ContinuousLinearMap.fst ℂ _ _)).prod
      (ContinuousLinearMap.pi fun j => (J.compLpL 2 volN).comp
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ _ _)))
  let V := productChartCore A U (fun v => v ∈ Set.range B)
  have h : productChartCore A U D ≤ V.comap T.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _
      ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
    apply Submodule.span_le.mpr
    rintro w ⟨φ, hs, hc, inside, v, _, val, grad⟩
    apply Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    refine ⟨φ, hs, hc, inside, B v, ⟨v, rfl⟩, ?_, fun j => ?_⟩
    · change ⇑(B.compLp w.1) =ᵐ[volN] _
      filter_upwards [B.coeFn_compLp w.1, val] with x he hv
      rw [he, hv, map_smul]
    · change ⇑(J.compLp (w.2 j)) =ᵐ[volN] _
      filter_upwards [J.coeFn_compLp (w.2 j), grad j] with x he hv
      rw [he, hv, map_smul, rep]
  exact h hp

private theorem compLp_square_fixed (B : Q →L[ℂ] Q) (p : Lp Q 2 volN)
    (fixed : B.compLp p = p) :
    (B.comp B).compLp p = p := by
  apply Lp.ext
  filter_upwards [B.coeFn_compLp p, (B.comp B).coeFn_compLp p] with x h₁ h₂
  have hx : B (p x) = p x :=
    h₁.symm.trans (congrArg (fun u : Lp Q 2 volN => u x) fixed)
  exact h₂.trans ((congrArg B hx).trans hx)

end MapRange

section PhysicalRows

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local instance squareKineticReal : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
local notation "vol6" => (volume : Measure (Euclid 6))

/-- Serialize the form coordinate and Cartesian weak gradients, with the
kinetic normalization of the graph already removed by its accessor. -/
def twoTagCoreRows (A : Q →L[ℂ] K) (w : energyGraph 6 (A.restrictScalars ℝ)) :
    ProductChartGraph 6 Q K :=
  (energyTransverse (A.restrictScalars ℝ) w, fun j => energyGradient (A.restrictScalars ℝ) j w)

set_option maxHeartbeats 2000000 in
private theorem twoTagCoreRows_mem (A : Q →L[ℂ] K) (inj : Function.Injective A)
    {U : Set (Euclid 6)} (openU : IsOpen U)
    (w : energyGraph 6 (A.restrictScalars ℝ))
    (support : InteriorEnergyTest (A.restrictScalars ℝ) U w) :
    twoTagCoreRows A w ∈ productChartCore A U (fun _ : Q => True) := by
  let I : Q →L[ℝ] K := A.restrictScalars ℝ
  let p : ProductChartGraph 6 Q K := twoTagCoreRows A w
  obtain ⟨C, hC, inside, off⟩ := support
  have read : ⇑(energyValue I w) =ᵐ[vol6] fun z => A (p.1 z) :=
    I.coeFn_compLpL (energyTransverse I w)
  have offQ : ∀ᵐ z ∂vol6, z ∉ C → p.1 z = 0 := by
    filter_upwards [off, read] with z hz hr
    intro outside
    apply inj
    exact (hr.symm.trans (hz outside)).trans (A.map_zero).symm
  have weak : HasHilbertWeakGradientN (fun z => A (p.1 z)) (fun j => ⇑(p.2 j)) :=
    weakGradient_congr_ae (energyValue_gradient I w) read (fun _ => Filter.EventuallyEq.rfl)
  have dense : Dense {v : Q | True} := by simp
  exact productChartCore_of_weakGradient A openU dense p weak hC inside offQ

private theorem compLp_restrictReal6 {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (L : B →L[ℂ] B) (p : Lp B 2 vol6) :
    L.compLp p = (L.restrictScalars ℝ).compLpL 2 vol6 p := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLp p, (L.restrictScalars ℝ).coeFn_compLpL p] with z h₁ h₂
  exact h₁.trans h₂.symm

set_option maxHeartbeats 3000000 in
/-- Compact graph tests fixed by the spectator multiplier belong to
the closed span of compact smooth atoms in the square of its form-space lift. -/
theorem twoTagCoreRows_mem_squared_range (A : Q →L[ℂ] K) (inj : Function.Injective A)
    (B : Q →L[ℂ] Q) (J : K →L[ℂ] K) (rep : ∀ v, A (B v) = J (A v))
    {U : Set (Euclid 6)} (openU : IsOpen U)
    (w : energyGraph 6 (A.restrictScalars ℝ))
    (support : InteriorEnergyTest (A.restrictScalars ℝ) U w)
    (fixed : ∀ᵐ z ∂vol6, J (energyValue (A.restrictScalars ℝ) w z) = energyValue (A.restrictScalars ℝ) w z) :
    twoTagCoreRows A w ∈ productChartCore A U (fun v => v ∈ Set.range (B.comp B)) := by
  let I : Q →L[ℝ] K := A.restrictScalars ℝ
  let BR : Q →L[ℝ] Q := B.restrictScalars ℝ
  let JR : K →L[ℝ] K := J.restrictScalars ℝ
  have compatible : I.comp BR = JR.comp I := ContinuousLinearMap.ext rep
  let v : energyGraph 6 I := transverseMask I BR JR compatible w
  have hfixL : JR.compLpL 2 vol6 (energyValue I w) = energyValue I w := by
    apply Lp.ext
    filter_upwards [JR.coeFn_compLpL (energyValue I w), fixed] with z h₁ h₂
    exact h₁.trans h₂
  have hv : v = w :=
    energyValue_injective I (show Function.Injective I from inj)
      ((transverseMask_value I BR JR compatible w).trans hfixL)
  let p : ProductChartGraph 6 Q K := twoTagCoreRows A w
  have pq : B.compLp p.1 = p.1 := by
    change B.compLp (energyTransverse I w) = energyTransverse I w
    exact (compLp_restrictReal6 B _).trans
      ((transverseMask_transverse I BR JR compatible w).symm.trans
        (congrArg (energyTransverse I) hv))
  have pg (j : Fin 6) : J.compLp (p.2 j) = p.2 j := by
    change J.compLp (energyGradient I j w) = energyGradient I j w
    exact (compLp_restrictReal6 J _).trans
      ((transverseMask_gradient I BR JR compatible w j).symm.trans
        (congrArg (energyGradient I j) hv))
  have repr (z : Q) : A ((B.comp B) z) = (J.comp J) (A z) :=
    (rep (B z)).trans (congrArg J (rep z))
  have hcore : p ∈ productChartCore A U (fun _ : Q => True) :=
    twoTagCoreRows_mem A inj openU w support
  have himage := productChartCore_map_range_nd A (B.comp B) (J.comp J) repr hcore
  have hpair : ((B.comp B).compLp p.1, fun j => (J.comp J).compLp (p.2 j)) = p :=
    Prod.ext (compLp_square_fixed B p.1 pq) (funext fun j => compLp_square_fixed J (p.2 j) (pg j))
  rw [hpair] at himage
  exact himage

end PhysicalRows
end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell

open LiftRegularity Interacting Transport ColumnRegularity.TransverseDomain
attribute [local instance 2200] IsScalarTower.left

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl) {c R : Phys} {δ C : ℝ} {last : ℕ}
variable {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
variable {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
variable (Q : E.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN g
  (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
  (((8 * δ) / (2 : ℝ)^last) / (l : ℝ)) C)

local instance squaredCoreReal : InnerProductSpace ℝ Q.Carrier := by
  letI : NormedAddCommGroup Q.Carrier := Q.normed
  letI : InnerProductSpace ℂ Q.Carrier := Q.hilbert
  exact InnerProductSpace.rclikeToReal ℂ Q.Carrier
local instance squaredCoreKineticReal :
    InnerProductSpace ℝ (ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) :=
  InnerProductSpace.rclikeToReal ℂ (ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))

set_option maxHeartbeats 3000000 in
/-- A compact energy test fixed by the mask at depth `i + 1` lies in the closed span
of smooth test atoms localized by the square of that mask's form-space lift. -/
theorem twoTag_squaredSuccessor_test_core (i : ℕ)
    {U : Set (Euclid 6)} (openU : IsOpen U)
    (w : energyGraph 6 (Q.evaluation.restrictScalars ℝ))
    (support : InteriorEnergyTest (Q.evaluation.restrictScalars ℝ) U w)
    (fixed : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      E.twoHoleDepthSmoothMask c R δ (i + 1)
        (energyValue (Q.evaluation.restrictScalars ℝ) w z) =
          energyValue (Q.evaluation.restrictScalars ℝ) w z) :
    ∃ B : Q.Carrier →L[ℂ] Q.Carrier,
      (∀ q, Q.evaluation (B q) = E.twoHoleDepthSmoothMask c R δ (i + 1) (Q.evaluation q)) ∧
      twoTagCoreRows Q.evaluation w ∈
        ColumnRegularity.productChartCore Q.evaluation U (fun q => q ∈ Set.range (B.comp B)) := by
  let S := Λ.supercell l hl
  let ns := M.q * l ^ 3 - 2
  let X := reducePosition S c
  let Y := reducePosition S R
  let σ := (((8 * δ) / (2 : ℝ)^(i + 1)) / (l : ℝ))
  have inj : Function.Injective Q.evaluation := Q.evaluation_injective
  obtain ⟨B, hB⟩ := lift_twoHole_spectator Q.evaluation inj Q.mem_domain_iff
    (twoHoleSmoothFirstDerivatives S ns X Y σ) (twoHoleSmoothRep_perm ns X Y σ)
  have rep (q : Q.Carrier) :
      Q.evaluation (B q) = E.twoHoleDepthSmoothMask c R δ (i + 1) (Q.evaluation q) :=
    (hB q).trans (twoHoleColumnMult_smoothRep S ns X Y σ (Q.evaluation q))
  exact ⟨B, rep, twoTagCoreRows_mem_squared_range Q.evaluation inj B
    (E.twoHoleDepthSmoothMask c R δ (i + 1)) rep openU w support fixed⟩

end ThermalCrystals.Ground.GroundCell

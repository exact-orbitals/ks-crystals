module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import ThermalCrystals.Defs

/-! # Product chart test atoms in the physical first-derivative graph -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.ColumnRegularity

variable {n : ℕ}
/-- The product of the square-integrable values in the form fibre and Cartesian weak derivative rows
in the kinetic fibre. -/
abbrev ProductChartGraph (n : ℕ) (Q K : Type*) [NormedAddCommGroup Q] [NormedAddCommGroup K] :=
  Lp Q 2 (volume : Measure (Euclid n)) × (Fin n → Lp K 2 (volume : Measure (Euclid n)))

variable {Q K : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The product atom specifies its value in Q and every Cartesian derivative
in K as almost-everywhere identities for the same compact scalar test and spectator. -/
def productChartJetAtoms (E : Q →L[ℂ] K) (U : Set (Euclid n)) (D : Q → Prop) :
    Set (ProductChartGraph n Q K) :=
  {p | ∃ φ : Euclid n → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
    ∃ v, D v ∧ (⇑p.1 =ᵐ[volume] fun x => φ x • v) ∧
    ∀ j, ⇑(p.2 j) =ᵐ[volume] fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) • E v}

/-- Closed span in the product of the tag-function and tag-gradient L² norms. -/
def productChartCore (E : Q →L[ℂ] K) (U : Set (Euclid n)) (D : Q → Prop) :
    Submodule ℂ (ProductChartGraph n Q K) := (Submodule.span ℂ (productChartJetAtoms E U D)).topologicalClosure

/-- Multiplication of a fixed fibre vector by a scalar square-integrable function. -/
def tensorLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] (φ : Lp ℂ 2 μ) : B →L[ℂ] Lp B 2 μ :=
  ((ContinuousLinearMap.lsmul ℂ ℂ (E := B)).flip.compLpL₂ 2 μ).flip φ

private theorem tensorLp_spec {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] (φ : Lp ℂ 2 μ) (v : B) :
    ⇑(tensorLp φ v) =ᵐ[μ] fun x => φ x • v :=
  ((ContinuousLinearMap.lsmul ℂ ℂ (E := B)).flip v).coeFn_compLp φ

/-- Each admissible scalar jet defines a graph-valued continuous linear map of its
spectator, in the form norm of that spectator. -/
def productChartTensor (E : Q →L[ℂ] K) {φ : Euclid n → ℂ}
    (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ) : Q →L[ℂ] ProductChartGraph n Q K :=
  (tensorLp ((smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) compact).toLp φ)).prod
    (ContinuousLinearMap.pi fun j =>
      let d := fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)
      let hd : Continuous d := (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
      let hc : HasCompactSupport d := compact.fderiv_apply ℝ _
      (tensorLp ((hd.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc).toLp d)).comp E)

private theorem tensorLp_toLp_spec {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {f : Euclid n → ℂ} (h : MemLp f 2 volume) (v : B) :
    ⇑(tensorLp (h.toLp f) v) =ᵐ[volume] fun x => f x • v :=
  (tensorLp_spec _ _).trans (h.coeFn_toLp.mono fun _ e => congrArg (· • v) e)

theorem productChartTensor_spec (E : Q →L[ℂ] K) {φ : Euclid n → ℂ}
    (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ) (v : Q) :
    let p := productChartTensor E smooth compact v
    (⇑p.1 =ᵐ[volume] fun x => φ x • v) ∧
      ∀ j, ⇑(p.2 j) =ᵐ[volume] fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) • E v := by
  constructor
  · exact tensorLp_toLp_spec (f := φ) (smooth.continuous.memLp_of_hasCompactSupport compact) v
  · intro j
    let d := fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)
    have hd : Continuous d := (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    exact tensorLp_toLp_spec (f := d) (hd.memLp_of_hasCompactSupport (compact.fderiv_apply ℝ _)) (E v)

/-- Density of admissible spectators suffices for a test with any fixed form-domain
vector; the same approximation simultaneously controls all tag-gradient components. -/
theorem productChartTensor_mem_core (E : Q →L[ℂ] K) {U : Set (Euclid n)} {D : Q → Prop}
    (dense : Dense {v | D v}) {φ : Euclid n → ℂ}
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ U) (v : Q) :
    productChartTensor E hs hc v ∈ productChartCore E U D := by
  let T := productChartTensor E hs hc
  have hp : ∀ z ∈ {v | D v}, T z ∈ Submodule.span ℂ (productChartJetAtoms E U D) :=
    fun z hz => Submodule.subset_span ⟨φ,hs,hc,hU,z,hz,productChartTensor_spec E hs hc z⟩
  exact map_mem_closure T.continuous (dense v) hp

end ThermalCrystals.Ground.ColumnRegularity

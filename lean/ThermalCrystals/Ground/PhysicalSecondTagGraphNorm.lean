import ThermalCrystals.Ground.PhysicalSecondTagFlux

/-! # Reciprocal graph-norm bounds on the physical second-tag domain -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
namespace LiftRegularity

/-- Two-sided comparison of the quadratic forms gives both operator norms
for any Hilbert realization of that form on the reference graph. -/
theorem SecondTagFormDomain.graph_norms {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : X → X → ℝ} (G : SecondTagFormDomain X q) {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (bounds : ∀ x, a*‖x‖^2≤q x x ∧ q x x≤b*‖x‖^2) :
    ‖G.toGraph.toContinuousLinearMap‖ ≤ Real.sqrt a⁻¹ ∧
    ‖G.toGraph.symm.toContinuousLinearMap‖ ≤ Real.sqrt b := by
  have diag (x : G.Carrier) : ‖x‖^2=q (G.toGraph x) (G.toGraph x) :=
    (real_inner_self_eq_norm_sq x).symm.trans (G.represents x x)
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr ha.le),←div_eq_inv_mul,le_div_iff₀ ha,mul_comm,diag]
    exact (bounds _).1
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    change ‖G.toGraph.symm x‖^2≤(Real.sqrt b*‖x‖)^2
    rw [mul_pow,Real.sq_sqrt hb,diag,G.toGraph.apply_symm_apply]
    exact (bounds x).2

variable {m : ℕ} {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem varyingGraph_norms (I : E →L[ℝ] H) (B : Lp (E →L[ℝ] E) ∞ (volume : Measure (Space m)))
    (G : SecondTagFormDomain (energyGraph m I) (secondTagVaryingPair I B)) {a b : ℝ}
    (ha : 0<a) (ha1 : a≤1) (hb : 1≤b)
    (bound : ∀ᵐ y ∂volume, ∀ z : E, a*‖z‖^2 ≤ inner ℝ (B y z) z ∧ inner ℝ (B y z) z≤b*‖z‖^2) :
    ‖G.toGraph.toContinuousLinearMap‖ ≤ Real.sqrt a⁻¹ ∧ ‖G.toGraph.symm.toContinuousLinearMap‖ ≤ Real.sqrt b :=
  G.graph_norms ha (zero_le_one.trans hb) (secondTagVaryingPair_compare I B ha1 hb bound)

end LiftRegularity
namespace GroundCell
open PhysicalBoundary LiftRegularity
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)

local instance normCarrierReal : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.complexToReal
local instance normColumnReal : InnerProductSpace ℝ (ColumnSpace' (Λ.supercell l hl) n) := InnerProductSpace.complexToReal

private abbrev graphSpace {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (I : E →L[ℝ] H) :
    NormedSpace ℝ (energyGraph 3 I) := inferInstance

local instance normPhysicalGraph : NormedSpace ℝ (energyGraph 3 (Q.evaluation.restrictScalars ℝ)) :=
  graphSpace (Q.evaluation.restrictScalars ℝ)

/-- On the physical chart the same constant √D bounds both directions. -/
theorem PhysicalSecondTagFields.graph_norms (ha : 0<a) (hD : 1≤D) :
    let G := F.varyingDomain ha hD
    ‖G.toGraph.toContinuousLinearMap‖ ≤ Real.sqrt D ∧ ‖G.toGraph.symm.toContinuousLinearMap‖ ≤ Real.sqrt D := by
  have bounds := varyingGraph_norms (Q.evaluation.restrictScalars ℝ) (F.lp 0 Fin.elim0) (F.varyingDomain ha hD)
    (one_div_pos.mpr (zero_lt_one.trans_le hD)) ((div_le_one (zero_lt_one.trans_le hD)).mpr hD) hD (F.lp_comparison ha)
  simpa only [one_div,inv_inv] using bounds

end GroundCell
end ThermalCrystals.Ground

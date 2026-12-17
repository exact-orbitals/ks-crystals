import ThermalCrystals.Ground.OneHoleJetLiftDiagonalProduct

/-! # Common symbol bounds for all lower terms of the trace

The diagonal estimate is for the weak derivative of the whole
localized product. It can therefore be used without defining any
third derivative as a new operator on the spectator space.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private reciprocal_bound from ThermalCrystals.Ground.OneHoleJetLiftKinetic
attribute [local instance] InnerProductSpace.complexToReal

/-- A single pre-cell constant pays the coefficients through order two
and the derivative of the diagonal product, on the same half mask. -/
theorem oneHole_trace_symbol_bounds {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hR : 0 < R) (hRo : R ≤ r_obs/4) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let a := δ / 2 / (l : ℝ)
      let L := (gateCLM S n (oneHoleSmoothRep z a n *
        E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
      let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
      let β := E.oneHoleIncrementRep η hη c
      let d := fun i => E.oneHoleLowerWord η hη c [i]
      let dd := fun i j => E.oneHoleLowerWord η hη c [j, i]
      let pay := fun (b : Phys → Rep n) => ∀ x ∈ ball (0:Phys) R,
        ∀ y : ColumnSpace S n, ‖L (columnMult S (b x) y)‖ ≤ C*‖y‖
      pay β ∧ (∀ i, pay (d i)) ∧ (∀ i j, pay (dd i j)) ∧
        ∀ (χ : Cutoff 3) (D B : ℝ), tsupport (⇑χ) ⊆ ball 0 R → OneHoleCutBudget χ D →
        ∀ (V : Column 3 (ColumnSpace S n)), ‖V‖ ≤ B → OneHoleGradient V B →
        ∀ (j : Fin 3) (f : Column 3 (ColumnSpace S n)),
          (∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (dd j j x) (V x)))) →
          OneHoleGradient f (3*(D*C*B)) := by
  obtain ⟨C,L₀,hC,word⟩ := oneHole_lower_four_half M c hc hδ η hη hr hfit hclear
  refine ⟨C,L₀,hC,?_⟩
  intro l hl hL E S n z a L e β d dd pay
  let H := fun t : SectorConfig n => E.oneHoleFieldFn η c r_obs (fun i => (t i).1)
  have price (b : Phys → Rep n) (cost : ∀ t, oneHoleSmoothRep z a n t ≠ 0 →
      ∀ x ∈ ball (0:Phys) R, |b x t| ≤ C * H t) : pay b :=
    fun x hx y => reciprocal_bound E η hη c r_obs z a (b x) hC (fun t ht => cost t ht x hx) y
  have bound (w : List (Fin 3)) (len : w.length ≤ 4) (t : SectorConfig n)
      (ht : oneHoleSmoothRep z a n t ≠ 0) (x : Phys) (hx : x ∈ ball 0 R) :
      |E.oneHoleLowerWord η hη c w x t| ≤ C * H t :=
    word l hl hL E t ht x ((mem_ball_zero_iff.mp hx).trans_le hRo) w len
  refine ⟨price β (bound [] (by simp)),fun i => price (d i) (bound [i] (by simp)),
    fun i j => price (dd i j) (bound [j, i] (by simp)),?_⟩
  intro χ D B sub cap V mass grad j f read
  refine oneHole_reciprocal_product_gradient E η hη c r_obs z a χ (dd j j)
    (E.oneHoleLowerWord_continuous η hη c [j, j])
    (fun t => oneHole_lower_smooth (E.contDiff_oneHoleIncrementRep η hη c t) [j, j]) hC sub cap
    (bound [j, j] (by simp)) ?_ V f mass grad read
  intro t ht x hx i
  exact bound [i, j, j] (by simp) t ht x hx

end ThermalCrystals.Ground

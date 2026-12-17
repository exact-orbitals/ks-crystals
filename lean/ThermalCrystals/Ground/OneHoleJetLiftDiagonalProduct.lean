import ThermalCrystals.Ground.OneHoleJetLiftLowerWord
import ThermalCrystals.Ground.OneHoleJetLiftPolePaid

/-! # Differentiating the diagonal symbol times a physical column

A scalar derivative on the active spectator set suffices. In the
difference quotient the coefficient step acts on a translated column,
and the column step meets the unshifted supported coefficient.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private multiplierOp from ThermalCrystals.Ground.OneHoleJetLiftProduct
open private cutProduct cutProduct_le cutProduct_ae
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond
open private scalar_step from ThermalCrystals.Ground.OneHoleJetLiftProjectedProduct
open private reciprocal_bound from ThermalCrystals.Ground.OneHoleJetLiftKinetic
attribute [local instance] InnerProductSpace.complexToReal

section
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) (r_obs : ℝ)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The two multiplier estimates are scalar and use a single field
power. The weak derivative is obtained directly on the product. -/
theorem oneHole_reciprocal_product_gradient (z : Cell) (a : ℝ) (χ : Cutoff 3)
    (β : Phys → Rep n) (cf : Continuous β) (sm : ∀ t, ContDiff ℝ ∞ (fun x => β x t))
    {R D C B : ℝ} (hC : 0 ≤ C) (sub : tsupport (⇑χ) ⊆ ball 0 R)
    (cap : OneHoleCutBudget χ D)
    (val : ∀ t, oneHoleSmoothRep z a n t ≠ 0 → ∀ x ∈ ball (0:Phys) R,
      |β x t| ≤ C * E.oneHoleFieldFn η c r_obs (fun j => (t j).1))
    (der : ∀ t, oneHoleSmoothRep z a n t ≠ 0 → ∀ x ∈ ball (0:Phys) R, ∀ i : Fin 3,
      |fderiv ℝ (fun y => β y t) x (EuclideanSpace.single i 1)| ≤
        C * E.oneHoleFieldFn η c r_obs (fun j => (t j).1))
    (u f : Column 3 (ColumnSpace S n)) (mass : ‖u‖ ≤ B) (grad : OneHoleGradient u B) :
    let L := (gateCLM S n (oneHoleSmoothRep z a n *
      E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
    (∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (β x) (u x)))) →
      OneHoleGradient f (3*(D*C*B)) := by
  intro L read
  have hD : 0 ≤ D := (abs_nonneg _).trans (cap.1 0)
  let J := D*C + D*C
  have hJ : 0 ≤ J := by unfold J; positivity
  let F := fun x => χ x • β x
  let X := multiplierOp S n
  let Y := fun x => (-L).comp (X (F x))
  have eval (g : Rep n) (v : ColumnSpace S n) : X g v = columnMult S g v := gateCLM_apply _ _
  have act (x : Phys) (v : ColumnSpace S n) : Y x v = -(χ x • L (columnMult S (β x) v)) := by
    change -L (X (F x) v) = _
    rw [eval,show F x = χ x • β x from rfl,columnMult_smul_rep,map_smul]
  rw [show 3*(D*C*B) = J*B + D*C*B by unfold J; ring]
  refine oneHole_product_steps Y u f hJ mass ?_ ?_ (T := D*C*B) ?_
  · exact read.mono fun x hx => hx.trans (act x _).symm
  · intro i x h v
    let y := x+h • EuclideanSpace.single i (1:ℝ)
    let g := h⁻¹ • (F y - F x)
    have cost (t : SectorConfig n) (ht : oneHoleSmoothRep z a n t ≠ 0) :
        |g t| ≤ J * E.oneHoleFieldFn η c r_obs (fun j => (t j).1) := by
      let H := E.oneHoleFieldFn η c r_obs (fun j => (t j).1)
      have pos : 0 ≤ H := zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _)
      have est := scalar_step χ (fun x => β x t) i (sm t) hD (mul_nonneg hC pos)
        (mul_nonneg hC pos) sub cap (val t ht) (fun w hw => der t ht w hw i) x h
      exact est.trans_eq (show D*(C*H)+D*(C*H) = J*H by unfold J; ring)
    have e : h⁻¹ • (Y y v - Y x v) = -L (columnMult S g v) := by
      rw [← eval]
      change h⁻¹ • ((-L) (X (F y) v) - (-L) (X (F x) v)) = (-L) (X g v)
      dsimp only [g]
      let atV : Rep n →L[ℝ] ColumnSpace S n := (-L).comp (X.flip v)
      have step (a b : Rep n) (t : ℝ) : t • (atV a - atV b) = atV (t • (a - b)) := by
        have sub : atV (a - b) = atV a - atV b := map_sub atV a b
        have scale : atV (t • (a - b)) = t • atV (a - b) := map_smul atV t (a - b)
        exact (congrArg (fun z : ColumnSpace S n => t • z) sub.symm).trans scale.symm
      exact step (F y) (F x) h⁻¹
    change ‖h⁻¹ • (Y y v - Y x v)‖ ≤ _
    rw [e,norm_neg]
    exact reciprocal_bound E η hη c r_obs z a g hJ cost v
  · intro i h
    obtain ⟨g,w,bd⟩ := grad
    let v := difference (EuclideanSpace.single i (1:ℝ)) h u
    have hv : ‖v‖ ≤ B := (difference_norm_le u g w i h).trans (bd i)
    have price (x : Phys) (hx : x ∈ ball 0 R) (y : ColumnSpace S n) :
        ‖L (columnMult S (β x) y)‖ ≤ C*‖y‖ :=
      reciprocal_bound E η hη c r_obs z a (β x) hC (fun t ht => val t ht x hx) y
    refine ⟨cutProduct L χ β v,cutProduct_le L χ β cf v hC sub cap.1 price hv,?_⟩
    filter_upwards [cutProduct_ae L χ β cf v] with x hx
    change cutProduct L χ β v x = Y x (v x)
    rw [hx,act,columnMult_smul_rep,map_smul]

end
end ThermalCrystals.Ground

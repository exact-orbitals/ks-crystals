import ThermalCrystals.Ground.OneHoleJetLiftAxisPrincipal

/-! # Two-step commutators on the principal Hessian product

First apply the one-step product estimate to a fixed difference of
the Hessian. Removing its two differentiated coefficient terms pays
the coefficient times the difference of the weak derivative. A second
one-step application then gives the whole product Hessian.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private compact_action from ThermalCrystals.Ground.OneHoleJetLiftDoubleHessian
open private cutProduct cutProduct_le cutDiff cutDiff_le cutProduct_weak
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond
attribute [local instance] InnerProductSpace.complexToReal

def oneHoleAxisCommCost (D C J X B : ℝ) : ℝ :=
  let V := D*C*X
  (3*V+3*V) + (J*X + ((J*X+B) + (V+V)))

section
variable {S : Lattice} {n : ℕ}
local notation "H" => ColumnSpace S n
local notation "X₀" => Column 3 (ColumnSpace S n)

theorem oneHole_axis_comm (L : H →L[ℝ] H) (ζ : Cutoff 3) (β : Phys → Rep n)
    (d : Fin 3 → Phys → Rep n) (dd : Fin 3 → Fin 3 → Phys → Rep n)
    (cf : Continuous β) (cd : ∀ i, Continuous (d i)) (cs : ∀ i j, Continuous (dd i j))
    (der : ∀ i x, HasLineDerivAt ℝ β (d i x) x (EuclideanSpace.single i (1:ℝ)))
    (der₂ : ∀ i j x, HasLineDerivAt ℝ (d i) (dd i j x) x (EuclideanSpace.single j (1:ℝ)))
    {R C D J X B : ℝ} (hC : 0 ≤ C) (sub : tsupport (⇑ζ) ⊆ ball 0 R)
    (cap : OneHoleCutBudget ζ D)
    (pay : ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (β x) y)‖ ≤ C * ‖y‖)
    (dpay : ∀ i, ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (d i x) y)‖ ≤ C * ‖y‖)
    (spay : ∀ i j, ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (dd i j x) y)‖ ≤ C * ‖y‖)
    (hJ : 0 ≤ J) (u z : X₀) (mass : ‖u‖ ≤ X) (grad : OneHoleGradient u X) :
    let M := oneHoleSignedCompactOp L ζ β
    (∀ᵐ x ∂volume, z x = M x (u x)) →
    (∀ (i : Fin 3) (x : Phys) (h : ℝ) (v : H),
      ‖h⁻¹ • (M (x+h • EuclideanSpace.single i 1) v - M x v)‖ ≤ J * ‖v‖) →
    (∀ (i k : Fin 3) (s h : ℝ), ∃ f : X₀, ‖f‖ ≤ B ∧
      ∀ᵐ x ∂volume, f x = M x (oneHoleDouble i k s h u x)) →
    OneHoleHessian z (oneHoleAxisCommCost D C J X B) := by
  intro M read step principal
  have eq : z = cutProduct L ζ β u := by
    apply Lp.ext
    filter_upwards [read,compact_action L ζ β cf u] with x a b
    exact a.trans b.symm
  obtain ⟨g,w,b⟩ := grad
  obtain ⟨hζ,dζ,ddζ⟩ := cap
  let V := D*C*X
  have si (i : Fin 3) : tsupport (⇑(cutDeriv i ζ)) ⊆ ball 0 R :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans sub
  have upper (k i : Fin 3) (s : ℝ) :
      ‖cutProduct L ζ β (difference (EuclideanSpace.single i 1) s (g k))‖ ≤
        (J*X+B) + (V+V) := by
    let e := EuclideanSpace.single i (1:ℝ)
    let y := difference e s u
    let r := fun j => difference e s (g j)
    have hy : ‖y‖ ≤ X := (difference_norm_le _ _ w i s).trans (b i)
    have dy := oneHole_difference_weak u g w e s
    have f := cutProduct_weak L ζ β d cf cd der y r dy
    obtain ⟨p,hp,bp⟩ := oneHole_product_steps M y (cutProduct L ζ β y) hJ hy
      (compact_action L ζ β cf y) step (T := B) (fun j h => principal i j s h)
    have same : cutDiff L ζ β d y r k = p k := tendsto_nhds_unique
      (difference_tendsto _ _ f k) (difference_tendsto _ _ hp k)
    unfold cutDiff at same
    have low : ‖cutProduct L ζ (d k) y + cutProduct L (cutDeriv k ζ) β y‖ ≤ V+V :=
      (norm_add_le _ _).trans (add_le_add
        (cutProduct_le L ζ _ (cd k) y hC sub hζ (dpay k) hy)
        (cutProduct_le L _ _ cf y hC (si k) (dζ k) pay hy))
    change ‖cutProduct L ζ β (r k)‖ ≤ _
    rw [eq_sub_of_add_eq' same]
    exact (norm_sub_le _ _).trans (add_le_add (bp k) low)
  rw [eq]
  let f := cutDiff L ζ β d u g
  have slot (k : Fin 3) : OneHoleGradient (f k) (oneHoleAxisCommCost D C J X B) := by
    have a : OneHoleGradient (cutProduct L ζ (d k) u) (3*V) :=
      ⟨_,cutProduct_weak L ζ _ _ (cd k) (cs k) (der₂ k) u g w,
        cutDiff_le L ζ _ _ (cd k) (cs k) u g hC sub hζ dζ (dpay k) (spay k) mass b⟩
    have a' : OneHoleGradient (cutProduct L (cutDeriv k ζ) β u) (3*V) :=
      ⟨_,cutProduct_weak L (cutDeriv k ζ) β d cf cd der u g w,
        cutDiff_le L (cutDeriv k ζ) β d cf cd u g hC (si k) (dζ k) (ddζ k) pay dpay mass b⟩
    refine oneHole_gradient_add (oneHole_gradient_add a a')
      (oneHole_product_steps M (g k) (cutProduct L ζ β (g k)) hJ (b k)
        (compact_action L ζ β cf (g k)) step (T := (J*X+B)+(V+V)) ?_)
    exact fun i s => ⟨_,upper k i s,compact_action L ζ β cf _⟩
  unfold OneHoleGradient at slot
  choose p h cost using slot
  exact ⟨f,p,cutProduct_weak L ζ β d cf cd der u g w,h,cost⟩

end
end ThermalCrystals.Ground

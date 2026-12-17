import ThermalCrystals.Ground.OneHoleJetLiftTraceSymbols

/-! # Differentiated lower terms of the signed physical kinetic trace

Separate the term with both derivatives on the physical column by
summing over the diagonal first. Its weak gradient is only needed for
the sum. The other eight terms per axis cost one product derivative
each, with multiplicity retained.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private cutProduct cutProduct_ae cutProduct_weak cutDiff cutDiff_le SymbolBound
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond
open private hessian_unique from ThermalCrystals.Ground.OneHoleJetLiftProjectedStep
variable {S : Lattice} {n : ℕ}
local notation "H" => ColumnSpace S n
local notation "X" => Column 3 (ColumnSpace S n)

private theorem signed_sum (L : H →L[ℝ] H) (φ : Cutoff 3) (f : Phys → Rep n)
    (cf : Continuous f) (p : Fin 3 → X) (z : X)
    (read : ∀ᵐ x ∂volume, z x = -(φ x • L (columnMult S (f x) ((∑ i, p i : X) x)))) :
    (∑ i, cutProduct L φ f (p i)) = z := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => cutProduct L φ f (p i)),
    ae_all_iff.mpr (fun i => cutProduct_ae L φ f cf (p i)),
    Lp.coeFn_finsetSum Finset.univ p,read] with x h e a b
  rw [h,Finset.sum_apply,b,a,Finset.sum_apply,← gateCLM_apply (f x),map_sum,map_sum,
    Finset.smul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e i,columnMult_smul_rep,map_smul,gateCLM_apply]

private theorem simple_product (L : H →L[ℝ] H) (φ : Cutoff 3) (f : Phys → Rep n)
    (df : Fin 3 → Phys → Rep n) (cf : Continuous f) (cd : ∀ i, Continuous (df i))
    (der : ∀ i x, HasLineDerivAt ℝ f (df i x) x (EuclideanSpace.single i (1:ℝ)))
    (v : X) (g : Fin 3 → X) (weak : HasHilbertWeakGradientN v (fun i => g i))
    {R C D B : ℝ} (hC : 0 ≤ C) (sub : tsupport (⇑φ) ⊆ ball 0 R)
    (hφ : ∀ x, |φ x| ≤ D) (dφ : ∀ i x, |cutDeriv i φ x| ≤ D)
    (pay : SymbolBound L R C f) (dpay : ∀ i, SymbolBound L R C (df i))
    (hv : ‖v‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B) :
    OneHoleGradient (cutProduct L φ f v) (3*(D*C*B)) :=
  ⟨cutDiff L φ f df v g,cutProduct_weak L φ f df cf cd der v g weak,
    cutDiff_le L φ f df cf cd v g hC sub hφ dφ pay dpay hv hg⟩

private def lowerEntry (L : H →L[ℝ] H) (φ : Cutoff 3)
    (f : Phys → Rep n) (df : Fin 3 → Phys → Rep n)
    (dd : Fin 3 → Fin 3 → Phys → Rep n) (v : X) (g : Fin 3 → X) (i : Fin 3) : X :=
  (cutDiff L φ (df i) (dd i) v g i + cutDiff L (cutDeriv i φ) f df v g i) +
    (cutProduct L φ (df i) (g i) + cutProduct L (cutDeriv i φ) f (g i))

private theorem lower_gradient (L : H →L[ℝ] H) (φ : Cutoff 3)
    (f : Phys → Rep n) (df : Fin 3 → Phys → Rep n)
    (dd : Fin 3 → Fin 3 → Phys → Rep n)
    (cf : Continuous f) (cd : ∀ i, Continuous (df i)) (cs : ∀ i j, Continuous (dd i j))
    (der : ∀ i x, HasLineDerivAt ℝ f (df i x) x (EuclideanSpace.single i (1:ℝ)))
    (der₂ : ∀ i j x, HasLineDerivAt ℝ (df i) (dd i j x) x (EuclideanSpace.single j (1:ℝ)))
    {R C D B : ℝ} (hC : 0 ≤ C) (sub : tsupport (⇑φ) ⊆ ball 0 R)
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (pay : SymbolBound L R C f) (dpay : ∀ i, SymbolBound L R C (df i))
    (spay : ∀ i j, SymbolBound L R C (dd i j))
    (v : X) (g : Fin 3 → X) (p : Fin 3 → Fin 3 → X)
    (h : HasHilbertWeakGradientN v (fun i => g i))
    (hg : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    (hv : ‖v‖ ≤ B) (bg : ∀ i, ‖g i‖ ≤ B) (bp : ∀ i j, ‖p i j‖ ≤ B)
    (i : Fin 3) (diag : OneHoleGradient (cutProduct L φ (dd i i) v) (3*(D*C*B))) :
    OneHoleGradient (lowerEntry L φ f df dd v g i) (24*(D*C*B)) := by
  let e := EuclideanSpace.single i (1:ℝ)
  let a := cutDeriv i φ
  let b := cutDeriv i a
  have sa : tsupport (⇑a) ⊆ ball 0 R := (tsupport_fderiv_apply_subset ℝ e).trans sub
  have sb : tsupport (⇑b) ⊆ ball 0 R := (tsupport_fderiv_apply_subset ℝ e).trans sa
  have cross := simple_product L a (df i) (dd i) (cd i) (cs i) (der₂ i) v g h hC sa
    (dcap i).1 (dcap i).2.1 (dpay i) (spay i) hv bg
  have cut := simple_product L b f df cf cd der v g h hC sb
    ((dcap i).2.1 i) ((dcap i).2.2 i) pay dpay hv bg
  have first := simple_product L φ (df i) (dd i) (cd i) (cs i) (der₂ i) (g i) (p i) (hg i) hC sub
    cap.1 cap.2.1 (dpay i) (spay i) (bg i) (bp i)
  have last := simple_product L a f df cf cd der (g i) (p i) (hg i) hC sa
    (dcap i).1 (dcap i).2.1 pay dpay (bg i) (bp i)
  let Y := 3*(D*C*B)
  rw [show 24*(D*C*B) = (((Y+Y)+Y)+((Y+Y)+Y))+(Y+Y) by unfold Y; ring]
  exact oneHole_gradient_add (oneHole_gradient_add
    (oneHole_gradient_add (oneHole_gradient_add diag cross) first)
    (oneHole_gradient_add (oneHole_gradient_add cross cut) last))
    (oneHole_gradient_add first last)

/-- Complete physical kinetic trace. The only input with two tag
derivatives on V is the signed sum f₀, taken before differentiation. -/
theorem oneHole_lower_kinetic (L : H →L[ℝ] H) (φ : Cutoff 3)
    (f : Phys → Rep n) (df : Fin 3 → Phys → Rep n)
    (dd : Fin 3 → Fin 3 → Phys → Rep n)
    (cf : Continuous f) (cd : ∀ i, Continuous (df i)) (cs : ∀ i j, Continuous (dd i j))
    (der : ∀ i x, HasLineDerivAt ℝ f (df i x) x (EuclideanSpace.single i (1:ℝ)))
    (der₂ : ∀ i j x, HasLineDerivAt ℝ (df i) (dd i j x) x (EuclideanSpace.single j (1:ℝ)))
    {R C D B T U Y : ℝ} (hC : 0 ≤ C) (sub : tsupport (⇑φ) ⊆ ball 0 R)
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (pay : ∀ x ∈ ball (0:Phys) R, ∀ y : H, ‖L (columnMult S (f x) y)‖ ≤ C * ‖y‖)
    (dpay : ∀ i, ∀ x ∈ ball (0:Phys) R, ∀ y : H, ‖L (columnMult S (df i x) y)‖ ≤ C * ‖y‖)
    (spay : ∀ i j, ∀ x ∈ ball (0:Phys) R, ∀ y : H, ‖L (columnMult S (dd i j x) y)‖ ≤ C * ‖y‖)
    (V v u f₀ : X) (row : OneHoleCoordRows φ V v B T)
    (read : ∀ᵐ x ∂volume, u x = -(φ x • L (columnMult S (f x) (V x))))
    (principal : ∀ᵐ x ∂volume, f₀ x = -(φ x • L (columnMult S (f x) (v x))))
    (hess : OneHoleHessian u Y) (paid : OneHoleGradient f₀ U)
    (diag : ∀ j (w : X),
      (∀ᵐ x ∂volume, w x = -(φ x • L (columnMult S (dd j j x) (V x)))) →
      OneHoleGradient w (3*(D*C*B))) :
    ∃ (du : Fin 3 → X) (k : X), HasHilbertWeakGradientN u (fun i => du i) ∧
      OneHoleKineticTrace R du k ∧ ‖k‖ ≤ (1/2)*(3*Y) ∧
      OneHoleGradient k ((1/2)*(3*(24*(D*C*B)) + U)) := by
  obtain ⟨g,p,h,hg,hv,bg,bp,eq,_⟩ := row
  let a := fun i => cutDiff L φ (df i) (dd i) V g
  let b := fun i => cutDiff L (cutDeriv i φ) f df V g
  let c := fun i => cutDiff L φ f df (g i) (p i)
  let t := fun i j => (a i j + b i j) + c i j
  let du := cutDiff L φ f df V g
  have weak : HasHilbertWeakGradientN u (fun i => du i) := by
    have same : u = cutProduct L φ f V := by
      apply Lp.ext
      filter_upwards [read,cutProduct_ae L φ f cf V] with x r w
      rw [r,w,columnMult_smul_rep,map_smul]
    rw [same]
    exact cutProduct_weak L φ f df cf cd der V g h
  have second (i : Fin 3) : HasHilbertWeakGradientN (du i) (fun j => t i j) :=
    gradient_add (gradient_add
      (cutProduct_weak L φ (df i) (dd i) (cd i) (cs i) (der₂ i) V g h)
      (cutProduct_weak L (cutDeriv i φ) f df cf cd der V g h))
      (cutProduct_weak L φ f df cf cd der (g i) (p i) (hg i))
  have bound (i : Fin 3) : ‖t i i‖ ≤ Y := by
    obtain ⟨d,s,w,ds,cost⟩ := hess
    have ht : OneHoleHessianRows u t := ⟨du,weak,second⟩
    have hs : OneHoleHessianRows u s := ⟨d,w,ds⟩
    rw [hessian_unique ht hs i i]
    exact cost i i
  let k := (-(1/2):ℝ) • ∑ i, t i i
  refine ⟨du,k,weak,oneHole_kinetic_of_second du t second,?_,?_⟩
  · have sum : ‖∑ i, t i i‖ ≤ 3*Y := by
      refine (norm_sum_le _ _).trans ?_
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
    unfold k
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left sum (by norm_num)
  · let r := lowerEntry L φ f df dd V g
    have lower (i : Fin 3) : OneHoleGradient (r i) (24*(D*C*B)) := by
      refine lower_gradient L φ f df dd cf cd cs der der₂ hC sub cap dcap pay dpay spay
        V g p h hg hv bg bp i (diag i _ ?_)
      filter_upwards [cutProduct_ae L φ (dd i i) (cs i i) V] with x e
      rw [e,columnMult_smul_rep,map_smul]
    have parts (i : Fin 3) : t i i = r i + cutProduct L φ f (p i i) := by
      simp only [t,a,b,c,r,lowerEntry,cutDiff,add_assoc]
    have lap : (∑ i, cutProduct L φ f (p i i)) = f₀ := by
      apply signed_sum L φ f cf (fun i => p i i) f₀
      rw [eq] at principal
      exact principal
    unfold k
    simp only [parts,Finset.sum_add_distrib,lap]
    exact oneHole_gradient_smul (oneHole_gradient_add (oneHole_gradient_sum r lower) paid)
      (by norm_num : |(-(1/2):ℝ)| ≤ 1/2)

end LiftRegularity
end ThermalCrystals.Ground

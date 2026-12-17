import ThermalCrystals.Ground.OneHoleJetLiftTagSecond

/-! # The signed tag product through order two

Apply the weak product rule once to each of the three terms in the
first derivative. The compact scalar cutoff keeps every multiplier in
the fixed-cell class. Bounds use only values on the original open ball.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private signed_product multiplierOp from ThermalCrystals.Ground.OneHoleJetLiftProduct
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource
variable {S : Lattice} {n : ℕ}
local notation "H" => ColumnSpace S n
local notation "X" => Column 3 (ColumnSpace S n)

private def cutProduct (L : H →L[ℝ] H) (φ : Cutoff 3) (f : Phys → Rep n) (v : X) : X :=
  jetColumn (fun x => -L (columnMult S (φ x • f x) (v x)))

private theorem cutProduct_ae (L : H →L[ℝ] H) (φ : Cutoff 3)
    (f : Phys → Rep n) (cf : Continuous f) (v : X) :
    ∀ᵐ x ∂volume, cutProduct L φ f v x = -L (columnMult S (φ x • f x) (v x)) := by
  let B := fun x : Phys => φ x • f x
  have m : MemLp (fun x => multiplierOp S n (B x) (v x)) 2 volume :=
    (multiplierOp S n).memLp_of_bilin 2
      ((φ.continuous.smul cf).memLp_top_of_hasCompactSupport φ.hasCompactSupport.smul_right volume)
      (Lp.memLp v)
  have e (a : Rep n) (w : H) : multiplierOp S n a w = columnMult S a w := gateCLM_apply _ _
  change ⇑(jetColumn (fun x => -L (columnMult S (B x) (v x)))) =ᵐ[volume]
    fun x => -L (columnMult S (B x) (v x))
  simp only [e] at m
  exact jetColumn_ae (L.comp_memLp' m).neg

private def cutDiff (L : H →L[ℝ] H) (φ : Cutoff 3) (f : Phys → Rep n)
    (df : Fin 3 → Phys → Rep n) (v : X) (g : Fin 3 → X) (i : Fin 3) : X :=
  (cutProduct L φ (df i) v + cutProduct L (cutDeriv i φ) f v) + cutProduct L φ f (g i)

private theorem cutProduct_weak (L : H →L[ℝ] H) (φ : Cutoff 3)
    (f : Phys → Rep n) (df : Fin 3 → Phys → Rep n)
    (cf : Continuous f) (cd : ∀ i, Continuous (df i))
    (der : ∀ i x, HasLineDerivAt ℝ f (df i x) x (EuclideanSpace.single i (1:ℝ)))
    (v : X) (g : Fin 3 → X) (weak : HasHilbertWeakGradientN v (fun i => g i)) :
    HasHilbertWeakGradientN (cutProduct L φ f v) (fun i => cutDiff L φ f df v g i) := by
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  let B := fun x => φ x • f x
  let A := fun i x => φ x • df i x + cutDeriv i φ x • f x
  have ca (i : Fin 3) : Continuous (A i) :=
    (φ.continuous.smul (cd i)).add ((cutDeriv i φ).continuous.smul cf)
  have sa (i : Fin 3) : HasCompactSupport (A i) :=
    φ.hasCompactSupport.smul_right.add (cutDeriv i φ).hasCompactSupport.smul_right
  have line (i : Fin 3) (x : Phys) : HasLineDerivAt ℝ B (A i x) x (e i) := by
    have a : HasDerivAt (fun t : ℝ => φ (x+t • e i)) (cutDeriv i φ x) 0 :=
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (e i)
    have b : HasDerivAt (fun t : ℝ => f (x+t • e i)) (df i x) 0 := der i x
    change HasDerivAt (fun t : ℝ => φ (x+t • e i) • f (x+t • e i)) _ 0
    have prod := a.smul b
    change HasDerivAt (fun t : ℝ => φ (x+t • e i) • f (x+t • e i)) _ 0 at prod
    simpa only [zero_smul,add_zero,A,add_comm] using prod
  obtain ⟨u,du,h,r,t⟩ := signed_product L B A (φ.continuous.smul cf) ca
    φ.hasCompactSupport.smul_right sa line v g weak
  have val : u = cutProduct L φ f v := by
    apply Lp.ext
    filter_upwards [r,cutProduct_ae L φ f cf v] with x hu hc
    have hx : u x = -L (columnMult S (φ x • f x) (v x)) := hu
    exact hx.trans hc.symm
  have slot (i : Fin 3) : du i = cutDiff L φ f df v g i := by
    let a := cutProduct L φ (df i) v
    let b := cutProduct L (cutDeriv i φ) f v
    let c := cutProduct L φ f (g i)
    change du i = (a+b)+c
    apply Lp.ext
    filter_upwards [t i,Lp.coeFn_add (a+b) c,Lp.coeFn_add a b,cutProduct_ae L φ (df i) (cd i) v,
      cutProduct_ae L (cutDeriv i φ) f cf v,cutProduct_ae L φ f cf (g i)] with x h₀ h₁ h₂ p q s
    rw [h₀,h₁,Pi.add_apply,h₂,Pi.add_apply]
    dsimp only [A,B,a,b,c]
    rw [p,q,s,columnMult_add_rep,map_add,map_add]
    abel
  rw [val] at h
  simpa only [slot] using h

private def SymbolBound (L : H →L[ℝ] H) (R C : ℝ) (f : Phys → Rep n) : Prop :=
  ∀ x ∈ ball (0 : Phys) R, ∀ v : H, ‖L (columnMult S (f x) v)‖ ≤ C * ‖v‖

private theorem cutProduct_le (L : H →L[ℝ] H) (φ : Cutoff 3) (f : Phys → Rep n)
    (cf : Continuous f) (v : X) {R C D T : ℝ} (hC : 0 ≤ C)
    (sub : tsupport (⇑φ) ⊆ ball 0 R) (hφ : ∀ x, |φ x| ≤ D)
    (pay : SymbolBound L R C f) (cost : ‖v‖ ≤ T) :
    ‖cutProduct L φ f v‖ ≤ D*C*T := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hφ 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (mul_nonneg hD hC))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cutProduct_ae L φ f cf v] with x e
  rw [e,norm_neg,columnMult_smul_rep,map_smul,norm_smul,Real.norm_eq_abs,mul_assoc]
  by_cases hx : x ∈ ball (0 : Phys) R
  · exact mul_le_mul (hφ x) (pay x hx _) (norm_nonneg _) hD
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (sub h)),abs_zero,zero_mul]
    positivity

private theorem cutDiff_le (L : H →L[ℝ] H) (φ : Cutoff 3)
    (f : Phys → Rep n) (df : Fin 3 → Phys → Rep n)
    (cf : Continuous f) (cd : ∀ i, Continuous (df i))
    (v : X) (g : Fin 3 → X) {R C D T : ℝ} (hC : 0 ≤ C)
    (sub : tsupport (⇑φ) ⊆ ball 0 R) (hφ : ∀ x, |φ x| ≤ D)
    (dφ : ∀ i x, |cutDeriv i φ x| ≤ D) (pay : SymbolBound L R C f)
    (dpay : ∀ i, SymbolBound L R C (df i)) (hv : ‖v‖ ≤ T) (hg : ∀ i, ‖g i‖ ≤ T) (i : Fin 3) :
    ‖cutDiff L φ f df v g i‖ ≤ 3*(D*C*T) := by
  have si : tsupport (⇑(cutDeriv i φ)) ⊆ ball 0 R :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans sub
  unfold cutDiff
  rw [show 3*(D*C*T) = (D*C*T+D*C*T)+D*C*T by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (cutProduct_le L φ _ (cd i) v hC sub hφ (dpay i) hv)
    (cutProduct_le L _ _ cf v hC si (dφ i) pay hv)))
    (cutProduct_le L φ _ cf (g i) hC sub hφ pay (hg i)))

/-- The physical kinetic input on any ball where the cutoff is one. The
three terms from each first derivative each cost at most 3 D C T. -/
theorem oneHole_cut_product_kinetic (L : H →L[ℝ] H)
    (φ : Cutoff 3) (f : Phys → Rep n) (df : Fin 3 → Phys → Rep n)
    (dd : Fin 3 → Fin 3 → Phys → Rep n)
    (cf : Continuous f) (cd : ∀ i, Continuous (df i)) (cs : ∀ i j, Continuous (dd i j))
    (der : ∀ i x, HasLineDerivAt ℝ f (df i x) x (EuclideanSpace.single i (1:ℝ)))
    (der₂ : ∀ i j x, HasLineDerivAt ℝ (df i) (dd i j x) x (EuclideanSpace.single j (1:ℝ)))
    {R r C D T : ℝ} (hC : 0 ≤ C) (sub : tsupport (⇑φ) ⊆ ball 0 R)
    (one : ∀ x ∈ ball (0 : Phys) r, φ x = 1) (cap : OneHoleCutBudget φ D)
    (pay : ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (f x) y)‖ ≤ C * ‖y‖)
    (dpay : ∀ i, ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (df i x) y)‖ ≤ C * ‖y‖)
    (spay : ∀ i j, ∀ x ∈ ball (0 : Phys) R, ∀ y : H, ‖L (columnMult S (dd i j x) y)‖ ≤ C * ‖y‖)
    (v : X) (paid : OneHolePhysicalTwo v T) :
    ∃ (u k : X) (du : Fin 3 → X), HasHilbertWeakGradientN u (fun i => du i) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 r → u x = -L (columnMult S (f x) (v x))) ∧
      OneHoleKineticTrace r du k ∧
      (∫⁻ x in ball (0 : Phys) r, ‖k x‖ₑ^2) ≤ ENNReal.ofReal ((1/2 * (3*(9*(D*C*T))))^2) := by
  obtain ⟨g,p,h,hg,hv,bg,bp⟩ := paid
  obtain ⟨hφ,dφ,ddφ⟩ := cap
  let a := fun i => cutDiff L φ (df i) (dd i) v g
  let b := fun i => cutDiff L (cutDeriv i φ) f df v g
  let c := fun i => cutDiff L φ f df (g i) (p i)
  let t := fun i j => (a i j + b i j) + c i j
  let du := cutDiff L φ f df v g
  have second (i : Fin 3) : HasHilbertWeakGradientN (du i) (fun j => t i j) :=
    gradient_add (gradient_add
      (cutProduct_weak L φ (df i) (dd i) (cd i) (cs i) (der₂ i) v g h)
      (cutProduct_weak L (cutDeriv i φ) f df cf cd der v g h))
      (cutProduct_weak L φ f df cf cd der (g i) (p i) (hg i))
  have cost (i : Fin 3) : ‖t i i‖ ≤ 9*(D*C*T) := by
    have si : tsupport (⇑(cutDeriv i φ)) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans sub
    have x : ‖a i i‖ ≤ 3*(D*C*T) :=
      cutDiff_le L φ _ _ (cd i) (cs i) v g hC sub hφ dφ (dpay i) (spay i) hv bg i
    have y : ‖b i i‖ ≤ 3*(D*C*T) :=
      cutDiff_le L _ f df cf cd v g hC si (dφ i) (ddφ i) pay dpay hv bg i
    have z : ‖c i i‖ ≤ 3*(D*C*T) :=
      cutDiff_le L φ f df cf cd (g i) (p i) hC sub hφ dφ pay dpay (bg i) (bp i) i
    dsimp only [t]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add x y)) z)).trans_eq (by ring)
  let k := (-(1/2):ℝ) • ∑ i, t i i
  refine ⟨cutProduct L φ f v,k,du,cutProduct_weak L φ f df cf cd der v g h,?_,
    oneHole_kinetic_of_second du t second,?_⟩
  · filter_upwards [cutProduct_ae L φ f cf v] with x e hx
    rw [e,one x hx,one_smul]
  · have sum : ‖∑ i, t i i‖ ≤ 3*(9*(D*C*T)) := by
      refine (norm_sum_le _ _).trans ?_
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => cost i)
    have bound : ‖k‖ ≤ 1/2 * (3*(9*(D*C*T))) := by
      unfold k
      rw [norm_smul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      exact mul_le_mul_of_nonneg_left sum (by norm_num)
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_enorm_sq_eq (Lp.memLp k),Lp.toLp_coeFn]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) bound 2)

end LiftRegularity
end ThermalCrystals.Ground

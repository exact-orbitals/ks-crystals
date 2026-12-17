import ThermalCrystals.Ground.LiftCutoffPlateau
import ThermalCrystals.Ground.OneHoleJetLiftLowerWord
import ThermalCrystals.Ground.OneHoleJetLiftRow

/-! # A weak tag product rule for the signed weighted increment

The compact cutoff ensures global H¹ membership on the fixed cell.
Only the derivative on its plateau enters the uniform estimate.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private dir_eq_sum from ThermalCrystals.Ground.HilbertSobolevCutoff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem matrix_weak_global (B : Phys → H →L[ℝ] H) (D : Fin 3 → Phys → H →L[ℝ] H)
    (cb : Continuous B) (cd : ∀ i, Continuous (D i))
    (sym : ∀ x, (B x).toLinearMap.IsSymmetric) (dsym : ∀ i x, (D i x).toLinearMap.IsSymmetric)
    (der : ∀ i x, HasLineDerivAt ℝ B (D i x) x (EuclideanSpace.single i (1:ℝ)))
    (u : Column 3 H) (du : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN u (fun i => du i))
    (mv : MemLp (fun x => B x (u x)) 2 volume)
    (m₁ : ∀ i, MemLp (fun x => D i x (u x)) 2 volume)
    (m₂ : ∀ i, MemLp (fun x => B x (du i x)) 2 volume) :
    HasHilbertWeakGradientN (fun x => B x (u x))
      (fun i x => D i x (u x) + B x (du i x)) := by
  intro φ hs hc d
  let e (i : Fin 3) := EuclideanSpace.single i (1:ℝ)
  let p (i : Fin 3) (x : Phys) := fderiv ℝ φ x (e i)
  let v := fun x => B x (u x)
  let g := fun i x => D i x (u x) + B x (du i x)
  have h1 (i : Fin 3) : Integrable (fun x => p i x • v x) :=
    (mv.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((hs.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (e i))
  have a (i : Fin 3) : Integrable (fun x => φ x • D i x (u x)) :=
    ((m₁ i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hs.continuous hc
  have b (i : Fin 3) : Integrable (fun x => φ x • B x (du i x)) :=
    ((m₂ i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hs.continuous hc
  have h2 (i : Fin 3) : Integrable (fun x => φ x • g i x) := by
    simp only [g,smul_add]
    exact (a i).add (b i)
  have ider (i : Fin 3) : (∫ x, p i x • v x) = -(∫ x, φ x • g i x) := by
    apply ext_inner_left ℝ
    intro z
    have h := weak_matrix_derivative univ B D cb cd sym dsym (fun j x _ => der j x)
      u du weak φ hs hc (subset_univ _) z i
    rw [← integral_inner (𝕜 := ℝ) (h1 i) z,inner_neg_right]
    simp only [g,smul_add]
    rw [integral_add (a i) (b i),inner_add_right,← integral_inner (𝕜 := ℝ) (a i) z,
      ← integral_inner (𝕜 := ℝ) (b i) z]
    have pair (r : ℝ) (w : H) : inner ℝ z (r • w) = r * inner ℝ w z := by
      rw [real_inner_smul_right,real_inner_comm]
    simp only [pair]
    exact h
  change (∫ x, fderiv ℝ φ x d • v x) = -(∫ x, φ x • ∑ i, d i • g i x)
  have lhs (x : Phys) : fderiv ℝ φ x d • v x = ∑ i, d i • (p i x • v x) := by
    rw [dir_eq_sum,Finset.sum_smul]
    simp only [mul_smul,p,e]
  have rhs (x : Phys) : φ x • ∑ i, d i • g i x = ∑ i, d i • (φ x • g i x) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  simp only [lhs,rhs]
  rw [integral_finsetSum Finset.univ (f := fun i x => d i • (p i x • v x))
      (fun i _ => (h1 i).smul (d i)),
    integral_finsetSum Finset.univ (f := fun i x => d i • (φ x • g i x))
      (fun i _ => (h2 i).smul (d i))]
  simp only [integral_smul,ider,smul_neg,Finset.sum_neg_distrib]

end LiftRegularity

section Symbol
variable {S : Lattice} {n : ℕ}

private def multiplierOp (S : Lattice) (n : ℕ) :
    Rep n →L[ℝ] ColumnSpace S n →L[ℝ] ColumnSpace S n :=
  LinearMap.mkContinuous₂
    { toFun := fun g =>
        ((gateCLM S n g).restrictScalars ℝ : ColumnSpace S n →L[ℝ] ColumnSpace S n)
      map_add' := fun g h => by
        ext v : 1
        show gateCLM S n (g + h) v = gateCLM S n g v + gateCLM S n h v
        rw [gateCLM_apply,gateCLM_apply,gateCLM_apply]
        exact columnMult_add_rep g h v
      map_smul' := fun a g => by
        ext v : 1
        show gateCLM S n (a • g) v = a • gateCLM S n g v
        rw [gateCLM_apply,gateCLM_apply]
        exact columnMult_smul_rep a g v }
    1 fun g v => by
      show ‖gateCLM S n g v‖ ≤ 1 * ‖g‖ * ‖v‖
      rw [gateCLM_apply,one_mul]
      exact norm_columnMult_le_rep g v

open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode

private theorem multiplier_sym (g : Rep n) : (multiplierOp S n g).toLinearMap.IsSymmetric := by
  intro u v
  -- The real inner product used by IsSymmetric need not be the native L² pairing.
  let actual : InnerProductSpace ℝ (ColumnSpace S n) := inferInstance
  let restricted : InnerProductSpace ℝ (ColumnSpace S n) := InnerProductSpace.complexToReal
  have pair (x y : ColumnSpace S n) :
      @inner ℝ _ actual.toInner x y = (inner ℂ x y).re :=
    (same_real_inner actual restricted x y).trans (real_inner_eq_re_inner ℂ x y)
  have h := ContinuousLinearMap.adjoint_inner_left (gateCLM S n g) v u
  rw [gateCLM_adjoint] at h
  exact (pair (gateCLM S n g u) v).trans
    ((congrArg Complex.re h).trans (pair u (gateCLM S n g v)).symm)

private theorem signed_product (K : ColumnSpace S n →L[ℝ] ColumnSpace S n)
    (B : Phys → Rep n) (D : Fin 3 → Phys → Rep n)
    (cb : Continuous B) (cd : ∀ i, Continuous (D i))
    (sb : HasCompactSupport B) (sd : ∀ i, HasCompactSupport (D i))
    (der : ∀ i x, HasLineDerivAt ℝ B (D i x) x (EuclideanSpace.single i (1:ℝ)))
    (P : Column 3 (ColumnSpace S n)) (g : Fin 3 → Column 3 (ColumnSpace S n))
    (weak : HasHilbertWeakGradientN P (fun i => g i)) :
    ∃ (u : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
      HasHilbertWeakGradientN u (fun i => du i) ∧
      (∀ᵐ x ∂volume, u x = -K (columnMult S (B x) (P x))) ∧
      ∀ i, ∀ᵐ x ∂volume, du i x = -K (columnMult S (D i x) (P x) + columnMult S (B x) (g i x)) := by
  let L := multiplierOp S n
  have mem (b : Phys → Rep n) (c : Continuous b) (s : HasCompactSupport b)
      (f : Column 3 (ColumnSpace S n)) : MemLp (fun x => L (b x) (f x)) 2 volume :=
    L.memLp_of_bilin 2 (c.memLp_top_of_hasCompactSupport s volume) (Lp.memLp f)
  have v := mem B cb sb P
  have a := fun i => mem (D i) (cd i) (sd i) P
  have b := fun i => mem B cb sb (g i)
  have h := LiftRegularity.matrix_weak_global (fun x => L (B x)) (fun i x => L (D i x))
    (L.continuous.comp cb) (fun i => L.continuous.comp (cd i))
    (fun x => multiplier_sym (S := S) (B x)) (fun i x => multiplier_sym (S := S) (D i x))
    (fun i x => L.hasFDerivAt.comp_hasDerivAt 0 (der i x)) P g weak v a b
  let df := fun i x => L (D i x) (P x) + L (B x) (g i x)
  have d (i : Fin 3) : MemLp (df i) 2 volume := (a i).add (b i)
  have map := HasHilbertWeakGradientN.map_real (-K) h v d
  have m := (-K).comp_memLp' v
  have md := fun i => (-K).comp_memLp' (d i)
  have eval (a : Rep n) (y : ColumnSpace S n) : L a y = columnMult S a y := gateCLM_apply _ _
  refine ⟨m.toLp _,fun i => (md i).toLp _,
    weakGradient_congr_ae map m.coeFn_toLp.symm (fun i => (md i).coeFn_toLp.symm),?_,?_⟩
  · filter_upwards [m.coeFn_toLp] with x e
    exact e.trans (by change -K (L (B x) (P x)) = _; rw [eval])
  · intro i
    filter_upwards [(md i).coeFn_toLp] with x e
    exact e.trans (by
      change -K (L (D i x) (P x) + L (B x) (g i x)) = _
      rw [eval,eval])

-- Localize the symbol and all three partials before specializing to the cell.
private theorem compact_tag_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 < R) (f : Phys → F) (df : Fin 3 → Phys → F)
    (cf : Continuous f) (cdf : ∀ i, Continuous (df i))
    (line : ∀ i x, HasLineDerivAt ℝ f (df i x) x (EuclideanSpace.single i (1:ℝ))) :
    ∃ (B : Phys → F) (D : Fin 3 → Phys → F),
      Continuous B ∧ (∀ i, Continuous (D i)) ∧
      HasCompactSupport B ∧ (∀ i, HasCompactSupport (D i)) ∧
      (∀ i x, HasLineDerivAt ℝ B (D i x) x (EuclideanSpace.single i (1:ℝ))) ∧
      (∀ x ∈ ball (0 : Phys) R, B x = f x) ∧
      ∀ i, ∀ x ∈ ball (0 : Phys) R, D i x = df i x := by
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  let crop : ContDiffBump (0 : Phys) := ⟨R,2*R,hR,by linarith⟩
  let χ : Cutoff 3 := ⟨crop,crop.contDiff,crop.hasCompactSupport,fun _ _ => trivial⟩
  let B := fun x => χ x • f x
  let D := fun i x => χ x • df i x + cutDeriv i χ x • f x
  have cd (i : Fin 3) : Continuous (D i) :=
    (χ.continuous.smul (cdf i)).add
      ((cutDeriv i χ).continuous.smul cf)
  have sd (i : Fin 3) : HasCompactSupport (D i) :=
    (χ.hasCompactSupport.smul_right (f' := df i)).add
      ((cutDeriv i χ).hasCompactSupport.smul_right (f' := f))
  have der (i : Fin 3) (x : Phys) : HasLineDerivAt ℝ B (D i x) x (e i) := by
    have a : HasDerivAt (fun t : ℝ => χ (x+t • e i)) (cutDeriv i χ x) 0 :=
      (χ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (e i)
    have b : HasDerivAt (fun t : ℝ => f (x+t • e i)) (df i x) 0 := line i x
    change HasDerivAt (fun t : ℝ => χ (x+t • e i) • f (x+t • e i)) _ 0
    have prod := a.smul b
    change HasDerivAt (fun t : ℝ => χ (x+t • e i) • f (x+t • e i)) _ 0 at prod
    simpa only [zero_smul,add_zero,D] using prod
  refine ⟨B,D,χ.continuous.smul cf,cd,χ.hasCompactSupport.smul_right (f' := f),sd,der,?_⟩
  have plateau (x : Phys) (hx : x ∈ ball 0 R) : ⇑χ =ᶠ[𝓝 x] fun _ => 1 :=
    crop.eventuallyEq_one_of_mem_ball hx
  constructor
  · intro x hx
    simp only [B,(plateau x hx).eq_of_nhds,one_smul]
  · intro i x hx
    have zero := (cutDeriv_eventuallyEq_zero χ i (plateau x hx)).eq_of_nhds
    simp only [D,zero,(plateau x hx).eq_of_nhds,zero_smul,one_smul,add_zero]

end Symbol

/-- On the whole row ball the signed weighted increment admits an H¹
representative with the genuine product rule. The auxiliary tag cutoff
is constant one throughout that ball. No cutoff term enters the readout. -/
theorem oneHole_increment_product {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) {R : ℝ} (hR : 0 < R)
    (K : ColumnSpace (Λ.supercell l hl) (spectators M l) →L[ℝ]
      ColumnSpace (Λ.supercell l hl) (spectators M l))
    (P : Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l)))
    (g : Fin 3 → Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l)))
    (weak : HasHilbertWeakGradientN P (fun i => g i)) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let f := E.oneHoleIncrementRep η hη c
    let df := fun i => E.oneHoleLowerWord η hη c [i]
    ∃ (u : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
      HasHilbertWeakGradientN u (fun i => du i) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 R → u x = -K (columnMult S (f x) (P x))) ∧
      ∀ i, ∀ᵐ x ∂volume, x ∈ ball 0 R →
        du i x = -K (columnMult S (df i x) (P x) + columnMult S (f x) (g i x)) := by
  intro S n f df
  obtain ⟨B,D,cb,cd,sb,sd,der,val,partialVal⟩ := compact_tag_extension hR f df
    (E.continuous_oneHoleIncrementRep η hη c)
    (fun i => E.oneHoleLowerWord_continuous η hη c [i])
    (fun i => E.oneHoleIncrementRep_line η hη c i)
  obtain ⟨u,du,h,v,r⟩ := signed_product (S := S) (n := n) K B D cb cd sb sd der P g weak
  refine ⟨u,du,h,?_,?_⟩
  · filter_upwards [v] with x hval hx
    rw [hval,val x hx]
  · intro i
    filter_upwards [r i] with x he hx
    rw [he,partialVal i x hx,val x hx]

end ThermalCrystals.Ground

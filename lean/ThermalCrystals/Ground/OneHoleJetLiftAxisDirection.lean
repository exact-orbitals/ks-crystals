import ThermalCrystals.Ground.OneHoleJetLiftAxisMixed
import ThermalCrystals.Ground.OneHoleJetLiftCoordinateRows
import ThermalCrystals.Ground.GenericAngularCuspDirection

/-! # Second derivatives of the coordinate-weighted radial drift

The coordinate cancels the inverse radius in the first derivative of
the radial unit vector. The remaining multipliers are compositions of
direction cosines on H¹, including the off-diagonal terms.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private def axisPart (i j k : Fin 3) (v y : Column 3 H) : Column 3 H :=
  ((if i=k then 1 else 0) : ℝ) • oneHoleAxisDir 1 j v -
    oneHoleAxisDir 1 i (oneHoleAxisDir 1 k (oneHoleAxisDir 1 j v)) +
    oneHoleAxisDir 1 i y

private theorem axis_part_ae (i j k : Fin 3) (v t y : Column 3 H)
    (rel : ∀ᵐ x ∂volume, t x = x j • v x) :
    ∀ᵐ x ∂volume, axisPart i j k v y x =
      cuspDirectionDerivative i k x • t x + cuspDirection i x • y x := by
  let a : ℝ := if i=k then 1 else 0
  let b := oneHoleAxisDir 1 j v
  let c := oneHoleAxisDir 1 k b
  let d := oneHoleAxisDir 1 i c
  let e := oneHoleAxisDir 1 i y
  filter_upwards [Lp.coeFn_add (a • b - d) e,Lp.coeFn_sub (a • b) d,Lp.coeFn_smul a b,
    oneHole_axis_dir_ae 1 i y,oneHole_axis_dir_ae 1 i c,oneHole_axis_dir_ae 1 k b,
    oneHole_axis_dir_ae 1 j v,rel] with x add sub sc ey ed ec eb eq
  change (a • b - d + e : Column 3 H) x = _
  change e x = _ at ey
  change d x = _ at ed
  change c x = _ at ec
  change b x = _ at eb
  rw [add,Pi.add_apply,sub,Pi.sub_apply,sc,Pi.smul_apply,ey,ed,ec,eb,eq]
  simp only [one_mul,smul_smul,← sub_smul]
  have id : a * cuspDirection j x -
      cuspDirection i x * (cuspDirection k x * cuspDirection j x) =
      cuspDirectionDerivative i k x * x j := by
    unfold a cuspDirectionDerivative cuspDirection
    ring
  rw [id]

def oneHoleAxisDirectionCost (Q T : ℝ) : ℝ :=
  let P := oneHolePoleCoordCost 1 Q
  1*P + oneHolePoleCoordCost 1 (oneHolePoleCoordCost 1 P) + oneHolePoleCoordCost 1 T

private theorem axis_dir_two (i j : Fin 3) (v t : Column 3 H)
    (rel : ∀ᵐ x ∂volume, t x = x j • v x) {Q T : ℝ}
    (hv : OneHoleGradient v Q) (ht : OneHoleHessian t T) :
    OneHoleHessian (oneHoleAxisDir 1 i t) (oneHoleAxisDirectionCost Q T) := by
  obtain ⟨y,p,w,g,cost⟩ := ht
  have hardy : MemLp (fun x => ‖x‖⁻¹ • t x) 2 volume := by
    refine (Lp.memLp (oneHoleAxisDir 1 j v)).ae_eq ?_
    filter_upwards [oneHole_axis_dir_ae 1 j v,rel] with x a b
    rw [a,b,smul_smul,one_mul,cuspDirection,div_eq_mul_inv,mul_comm]
  have h := (cuspDirection_weakGradient (by decide : 2 ≤ 3) i (Lp.memLp t)
    (fun k => Lp.memLp (y k)) w hardy).2
  have hd (k : Fin 3) : OneHoleGradient (axisPart i j k v (y k))
      (oneHoleAxisDirectionCost Q T) := by
    have hj := oneHole_axis_dir_gradient 1 j hv
    have hy : OneHoleGradient (y k) T := ⟨p k,g k,cost k⟩
    exact oneHole_gradient_add (oneHole_gradient_sub
      (oneHole_gradient_smul hj (show |(if i=k then 1 else 0 : ℝ)| ≤ 1 by split <;> simp))
      (oneHole_axis_dir_gradient 1 i (oneHole_axis_dir_gradient 1 k hj)))
      (oneHole_axis_dir_gradient 1 i hy)
  unfold OneHoleGradient at hd
  choose u weak bound using hd
  refine ⟨fun k => axisPart i j k v (y k),u,weakGradient_congr_ae h ?_ ?_,weak,bound⟩
  · filter_upwards [oneHole_axis_dir_ae 1 i t] with x a
    rw [a,one_mul]
  · intro k
    filter_upwards [axis_part_ae i j k v t (y k) rel] with x a
    exact a.symm

/-- Applied to u = ∂ᵢW. Neither the cutoff nor the proof of the
directional product rule uses a field factor. -/
theorem oneHole_axis_direction (Z : ℝ) (i j : Fin 3) (ζ : Cutoff 3) {D B : ℝ}
    (cap : OneHoleCutBudget ζ D) (axis : OneHoleCutBudget (oneHoleCoordCut ζ j) D)
    (u : Column 3 H) (g : Fin 3 → Column 3 H) (h : HasHilbertWeakGradientN u (fun k => g k))
    (m : ‖u‖ ≤ B) (b : ∀ k, ‖g k‖ ≤ B) (third : ∀ k, OneHoleGradient (g k) B) :
    OneHoleHessian (oneHoleAxisDir Z i (cutColumn (oneHoleCoordCut ζ j) u))
      (|Z| * oneHoleAxisDirectionCost (D*B+D*B) (4*D*B)) := by
  let v := cutColumn ζ u
  let t := cutColumn (oneHoleCoordCut ζ j) u
  have rel : ∀ᵐ x ∂volume, t x = x j • v x := by
    filter_upwards [cutColumn_ae ζ u,cutColumn_ae (oneHoleCoordCut ζ j) u] with x a b'
    unfold t v
    rw [a,b',smul_smul,mul_comm] <;> rfl
  have eq : oneHoleAxisDir Z i t = Z • oneHoleAxisDir 1 i t := by
    apply Lp.ext
    filter_upwards [oneHole_axis_dir_ae Z i t,oneHole_axis_dir_ae 1 i t,
      Lp.coeFn_smul Z (oneHoleAxisDir 1 i t)] with x a b' c
    rw [a,c,Pi.smul_apply,b',one_mul,smul_smul]
  unfold OneHoleGradient at third
  choose p w bd using third
  have dir := axis_dir_two i j v t rel (oneHole_gradient_cut ζ cap.1 cap.2.1 u g h m b)
    (oneHole_hessian_cut _ axis u g p h w m b bd)
  change OneHoleHessian (oneHoleAxisDir Z i t) _
  rw [eq]
  exact oneHole_hessian_smul dir le_rfl

end ThermalCrystals.Ground.LiftRegularity

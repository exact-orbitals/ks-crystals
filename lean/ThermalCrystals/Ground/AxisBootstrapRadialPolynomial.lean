import ThermalCrystals.Ground.AxisBootstrapHomogeneous
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # A tag-radial multilinear polynomial in the squared radius -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def TagRadialOn (u : Chart d → E) (Ω : Set (Chart d)) : Prop :=
  ∀ (x x' : Dim (2*d+1)) (y : Dim 1), (x,y)∈Ω → ‖x‖=‖x'‖ → u (x,y)=u (x',y)

theorem Coefficients.homogeneousTerm_tagRadial [CompleteSpace E] {u : Chart d → E} {L β : ℝ} {m k : ℕ}
    (hu : IntegrableOn u (ball 0 L)) {P : FormalMultilinearSeries ℝ (Chart d) E}
    (hP : Coefficients (dyadicAverage L u) P β m) (hk : k≤m) (hr : TagRadialOn u (ball 0 L)) :
    TagRadialOn (homogeneousTerm P k) univ := by
  intro x x' y _ heq
  let A := Submodule.reflection (ℝ ∙ (x-x'))ᗮ
  let B := LinearIsometryEquiv.refl ℝ (Dim 1)
  have rot (z : Chart d) (hz : z∈ball 0 L) : u (chartRotation A B z)=u z :=
    (hr z.1 (A z.1) z.2 hz (A.norm_map _).symm).symm
  have H := hP.rotation hu hk A B rot (fun _ => (x,y))
  change P k (fun _ => (A x,y))=P k (fun _ => (x,y)) at H
  rw [show A x=x' from Submodule.reflection_sub heq] at H
  exact congrArg (fun v : E => (k.factorial:ℝ)⁻¹ • v) H.symm

private def e (d : ℕ) : Dim (2*d+1) := EuclideanSpace.basisFun _ ℝ 0
private theorem e_norm (d : ℕ) : ‖e d‖=1 := (EuclideanSpace.basisFun _ ℝ).orthonormal.1 0

private def slot {k : ℕ} (s : Finset (Fin k)) (y : Dim 1) (i : Fin k) : Chart d :=
  if i∈s then (e d,0) else (0,y)

private def slotValue (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) (s : Finset (Fin k)) (y : Dim 1) :=
  (k.factorial:ℝ)⁻¹ • P k (slot s y)

private theorem slotValue_smooth (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) (s : Finset (Fin k)) :
    ContDiff ℝ ∞ (slotValue P k s) := by
  apply ContDiff.const_smul
  apply (P k).contDiff.comp
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i∈s
  · simpa only [slot,ite_eq_left hi] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Dim 1 => ((e d,0) : Chart d)))
  · simpa only [slot,ite_eq_right hi] using (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun y : Dim 1 => ((0,y) : Chart d)))

private theorem multilinearLine (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ) (r : ℝ) (y : Dim 1) :
    homogeneousTerm P k (r•e d,y) = ∑ s : Finset (Fin k), r^s.card • slotValue P k s y := by
  let X : Fin k → Chart d := fun _ => (r•e d,0)
  let Y : Fin k → Chart d := fun _ => (0,y)
  have split : (fun _ : Fin k => ((r•e d,y):Chart d))=X+Y := by ext1 i; simp [X,Y]
  rw [homogeneousTerm,split,(P k).map_add_univ,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have inputs : s.piecewise X Y=s.piecewise (fun i => r • slot (d := d) s y i) (slot s y) := by
    funext i
    by_cases hi : i∈s <;> simp [Finset.piecewise,hi,slot,X,Y]
  rw [inputs,(P k).map_piecewise_smul,Finset.prod_const,smul_comm]
  rfl

/-- Coefficient of the power `j` of the squared tag radius. It is a smooth
polynomial of the three spectator coordinates. -/
def radialCoefficient (P : FormalMultilinearSeries ℝ (Chart d) E) (k j : ℕ) (y : Dim 1) :=
  ∑ s : Finset (Fin k), if s.card=2*j then slotValue P k s y else 0

theorem radialCoefficient_smooth (P : FormalMultilinearSeries ℝ (Chart d) E) (k j : ℕ) :
    ContDiff ℝ ∞ (radialCoefficient P k j) := by
  apply ContDiff.sum
  intro s _
  by_cases h : s.card=2*j
  · simpa only [ite_eq_left h] using slotValue_smooth P k s
  · simpa only [ite_eq_right h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Dim 1 => (0:E)))

theorem homogeneousTerm_radialPolynomial (P : FormalMultilinearSeries ℝ (Chart d) E) (k : ℕ)
    (hr : TagRadialOn (homogeneousTerm P k) univ) (x : Dim (2*d+1)) (y : Dim 1) :
    homogeneousTerm P k (x,y) = ∑ j∈Finset.range (k+1), (‖x‖^2)^j • radialCoefficient P k j y := by
  let r := ‖x‖
  have rp : ‖r•e d‖=r := by rw [norm_smul,e_norm,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  have rn : ‖(-r)•e d‖=r := by rw [norm_smul,e_norm,mul_one,norm_neg,Real.norm_of_nonneg (norm_nonneg _)]
  have hpos := (hr x (r•e d) y trivial rp.symm).trans (multilinearLine P k r y)
  have hneg := (hr x ((-r)•e d) y trivial rn.symm).trans (multilinearLine P k (-r) y)
  have avg := congrArg₂ (· + ·) hpos hneg
  rw [← two_smul ℝ,← Finset.sum_add_distrib] at avg
  apply smul_right_injective E (by norm_num : (2:ℝ)≠0)
  dsimp only
  rw [avg,Finset.smul_sum]
  simp only [radialCoefficient,Finset.smul_sum,smul_ite,smul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hk : s.card≤k := by simpa using Finset.card_le_univ s
  by_cases he : Even s.card
  · obtain ⟨n,hn⟩ := he
    have hn' : s.card=2*n := by omega
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega)) (by
      intro j _ hj
      rw [ite_eq_right (by omega : s.card≠2*j)])]
    simp only [hn',ite_eq_left,← pow_mul,← mul_smul]
    rw [show (-r)^(2*n)=r^(2*n) by rw [pow_mul,pow_mul,neg_sq]]
    simp only [← two_smul ℝ,← mul_smul,r]
  · have ho : Odd s.card := Nat.not_even_iff_odd.mp he
    have nz (j : ℕ) : s.card≠2*j := fun h => he ⟨j,by omega⟩
    simp only [nz,ite_false,Finset.sum_const_zero,ho.neg_pow,neg_smul,add_neg_cancel]

end ThermalCrystals.Ground.AxisBootstrap

import ThermalCrystals.Ground.HilbertSobolevCutoff
import ThermalCrystals.Ground.PartialWavePuncture

/-! # Ordered weak product derivatives through the lifted origin -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace ThermalCrystals.Ground

private abbrev LiftSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem liftDerivative_germ {x : LiftSpace n} {f g : LiftSpace n → ℝ}
    (h : f =ᶠ[𝓝 x] g) (w : List (Fin n)) :
    hardyCartesianDerivative f w =ᶠ[𝓝 x] hardyCartesianDerivative g w := by
  induction w with
  | nil => exact h
  | cons j w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with z hz
    exact congrArg (fun L : LiftSpace n →L[ℝ] ℝ => L (EuclideanSpace.single j (1:ℝ))) hz

private theorem liftProduct_germ {x : LiftSpace n} {f g : LiftSpace n → ℝ}
    (h : f =ᶠ[𝓝 x] g) (J : List (Fin n) → LiftSpace n → H) (w : List (Fin n)) :
    chartCutoffJet f J w x = chartCutoffJet g J w x := by
  unfold chartCutoffJet
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact congrArg (fun c : ℝ => c • J t.2 x) (liftDerivative_germ h t.1).eq_of_nhds

/-- Replace a coefficient smooth off zero by a globally smooth compactly supported one
agreeing on a neighborhood of every point of a given compact punctured test support. -/
private theorem liftCoefficient_extension {c : LiftSpace n → ℝ}
    (smooth : ∀ x ≠ 0, ContDiffAt ℝ ∞ c x) {S : Set (LiftSpace n)} (compact : IsCompact S)
    (away : (0 : LiftSpace n) ∉ S) :
    ∃ d : LiftSpace n → ℝ, ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧
      ∀ x ∈ S, d =ᶠ[𝓝 x] c := by
  obtain ⟨r,hr,clear⟩ := Metric.isOpen_iff.mp compact.isClosed.isOpen_compl 0 away
  obtain ⟨R,bounded⟩ := compact.isBounded.subset_ball (0 : LiftSpace n)
  let innerB : ContDiffBump (0 : LiftSpace n) := ⟨r/4,r/2,by positivity,by linarith⟩
  let outerB : ContDiffBump (0 : LiftSpace n) := ⟨max 1 R,max 1 R+1,lt_of_lt_of_le one_pos (le_max_left _ _),by linarith⟩
  let d (z : LiftSpace n) := outerB z * ((1-innerB z)*c z)
  refine ⟨d,contDiff_iff_contDiffAt.mpr (fun z => ?_),outerB.hasCompactSupport.mul_right,?_⟩
  · by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [innerB.eventuallyEq_one] with z hz
      simp [d,show innerB z = 1 from hz]
    · exact outerB.contDiff.contDiffAt.mul ((contDiffAt_const.sub innerB.contDiff.contDiffAt).mul (smooth z hz))
  · intro x hx
    have far : r ≤ dist x 0 := le_of_not_gt (fun h => clear (mem_ball.mpr h) hx)
    have far' : innerB.rOut < dist x 0 := by change r/2 < dist x 0; linarith
    have near : x ∈ ball (0:LiftSpace n) outerB.rIn :=
      mem_ball.mpr ((mem_ball.mp (bounded hx)).trans_le (le_max_right _ _))
    filter_upwards [outerB.eventuallyEq_one_of_mem_ball near,
      (continuous_id.dist (continuous_const (y := (0 : LiftSpace n)))).continuousAt.eventually_const_lt far'] with z hz hfar
    simp [d,show outerB z = 1 from hz,show innerB z = 0 from innerB.zero_of_le_dist hfar.le]

/-- If the classical ordered Leibniz sums are square integrable, they are the actual weak
derivatives of the product on all of space. Only the scalar coefficient needs smoothness
away from zero. This applies to a localized Sobolev column and a singular drift component. -/
theorem IsHilbertSobolevJet.puncturedProduct {p : ℕ} {J : List (Fin n) → LiftSpace n → H}
    (jet : IsHilbertSobolevJet p J) (dimension : 2 ≤ n) {c : LiftSpace n → ℝ}
    (smooth : ∀ x ≠ 0, ContDiffAt ℝ ∞ c x)
    (bounds : ∀ w, w.length ≤ p → MemLp (chartCutoffJet c J w) 2 volume) :
    IsHilbertSobolevJet p (chartCutoffJet c J) := by
  refine ⟨bounds,fun w hw => hasHilbertWeakGradientN_of_offZero dimension (bounds w hw.le)
    (fun j => bounds (j::w) (by simpa using hw)) ?_⟩
  intro φ hd hc hzero v
  obtain ⟨d,hds,hdc,agree⟩ := liftCoefficient_extension smooth hc hzero
  have test := ((jet.chartCutoff hds hdc).weak w hw) φ hd hc v
  convert test using 1
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact congrArg (fun u : H => fderiv ℝ φ x v • u) (liftProduct_germ (agree x hx) J w).symm
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  · congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ tsupport φ
    · simp only [fun j => liftProduct_germ (agree x hx) J (j::w)]
    · simp [image_eq_zero_of_notMem_tsupport hx]

end ThermalCrystals.Ground

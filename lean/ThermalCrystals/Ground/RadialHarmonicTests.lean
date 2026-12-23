module

public import ThermalCrystals.Ground.SobolevTraceTaylor
public import ThermalCrystals.Ground.PolarIntegrationByParts
public import Mathlib
public import ThermalCrystals.EuclideanCalculus

/-!
# Test functions of the form radial function times solid harmonic

Let `P` be a solid harmonic of degree `d` and `η` a smooth function with compact support in
`(0, ∞)`. The test function `Φ(x) = η(|x|) P(x)` has the Laplacian `(η'' + (2 + 2d) η' / r) P`
(`lap_radTest`).
-/

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory MvPolynomial
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.CuspRadialTests

/-- The quotient `η(r) / r` is again smooth with compact support in `(0, ∞)`. -/
theorem div_radius {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ioi 0) :
    ContDiff ℝ ∞ (fun r => η r / r) ∧ HasCompactSupport (fun r => η r / r) ∧
      tsupport (fun r => η r / r) ⊆ tsupport η := by
  obtain ⟨h1, h2, h3⟩ := div_pow_radial_test hη hc hs 1
  simp only [pow_one] at h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  apply closure_mono
  exact fun r hr hz => hr (by simp [hz])

/-- The Laplacian of `η(|x|) P(x)` for a solid harmonic `P` of degree `d`. -/
theorem lap_radTest {d : ℕ} {p : Poly3} (hp : p ∈ harmSpace d) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioi 0) {x : Phys}
    (hx : x ≠ 0) :
    Laplacian.laplacian (radTest η p) x =
      (deriv (deriv η) ‖x‖ + (2 + 2 * d : ℝ) * deriv η ‖x‖ / ‖x‖) * peval p x := by
  obtain ⟨hhom, hlap⟩ := mem_harmSpace.1 hp
  have hh : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hhc : HasCompactSupport (deriv η) := hc.deriv
  have hhs : tsupport (deriv η) ⊆ Ioi 0 := tsupport_deriv_subset.trans hs
  obtain ⟨hθ, hθc, hθs⟩ := div_radius hh hhc hhs
  have hθs' : tsupport (fun r => deriv η r / r) ⊆ Ioi 0 := hθs.trans hhs
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  -- first derivatives as radial tests
  have hfirst : ∀ c : Fin 3, (fun y => fderiv ℝ (radTest η p) y (EuclideanSpace.single c 1)) =
      fun y => radTest (fun r => deriv η r / r) (X c * p) y + radTest η (pderiv c p) y := by
    intro c; funext y
    rw [fderiv_radTest hη hs hc]
    simp only [radTest, peval_mul, peval_X]
    ring
  rw [laplacian_eq_sum_fderiv (contDiff_radTest hη hs hc p) x]
  simp_rw [hfirst]
  have hd1 : ∀ c : Fin 3, Differentiable ℝ (radTest (fun r => deriv η r / r) (X c * p)) :=
    fun c => (contDiff_radTest hθ hθs' hθc _).differentiable (by simp)
  have hd2 : ∀ c : Fin 3, Differentiable ℝ (radTest η (pderiv c p)) :=
    fun c => (contDiff_radTest hη hs hc _).differentiable (by simp)
  have hdθ : deriv (fun r => deriv η r / r) ‖x‖ =
      (deriv (deriv η) ‖x‖ * ‖x‖ - deriv η ‖x‖ * 1) / ‖x‖ ^ 2 := by
    exact ((hh.differentiable (by simp) ‖x‖).hasDerivAt.div (hasDerivAt_id' ‖x‖) hxn.ne').deriv
  have he := peval_euler hhom x
  have hn := EuclideanSpace.real_norm_sq_eq x
  have hz : ∑ c : Fin 3, peval (pderiv c (pderiv c p)) x = 0 := by
    have h0 := congrArg (fun q => peval q x) hlap
    simp only [polyLap_apply, peval_sum, peval_zero] at h0
    exact h0
  have hterm : ∀ c : Fin 3,
      fderiv ℝ (fun y => radTest (fun r => deriv η r / r) (X c * p) y + radTest η (pderiv c p) y) x
        (EuclideanSpace.single c 1) =
      deriv (fun r => deriv η r / r) ‖x‖ * (x c / ‖x‖) * (x c * peval p x) +
        deriv η ‖x‖ / ‖x‖ * (peval p x + x c * peval (pderiv c p) x) +
      (deriv η ‖x‖ * (x c / ‖x‖) * peval (pderiv c p) x + η ‖x‖ * peval (pderiv c (pderiv c p)) x) := by
    intro c
    rw [show (fun y => radTest (fun r => deriv η r / r) (X c * p) y + radTest η (pderiv c p) y) =
        radTest (fun r => deriv η r / r) (X c * p) + radTest η (pderiv c p) from rfl,
      fderiv_add (hd1 c x) (hd2 c x), add_apply,
      fderiv_radTest hθ hθs' hθc, fderiv_radTest hη hs hc]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, peval_add, peval_mul, peval_X,
      Pi.single_eq_same, mul_one]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ c : Fin 3, deriv (fun r => deriv η r / r) ‖x‖ * (x c / ‖x‖) * (x c * peval p x) =
      deriv (fun r => deriv η r / r) ‖x‖ * peval p x / ‖x‖ * ‖x‖ ^ 2 := by
    rw [hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have s2 : ∑ c : Fin 3, deriv η ‖x‖ * (x c / ‖x‖) * peval (pderiv c p) x =
      deriv η ‖x‖ / ‖x‖ * (d * peval p x) := by
    rw [← he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [s1, s2, hz, hdθ, he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- The function `f` is smooth with compact support in `(0, R)`. -/
def IsRadialTest (R : ℝ) (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo 0 R

theorem IsRadialTest.deriv {R : ℝ} {f : ℝ → ℝ} (h : IsRadialTest R f) : IsRadialTest R (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2, h.2.1.deriv, tsupport_deriv_subset.trans h.2.2⟩

theorem IsRadialTest.div {R : ℝ} {f : ℝ → ℝ} (h : IsRadialTest R f) : IsRadialTest R (fun r => f r / r) := by
  obtain ⟨h1, h2, h3⟩ := div_radius h.1 h.2.1 (h.2.2.trans Ioo_subset_Ioi_self)
  exact ⟨h1, h2, h3.trans h.2.2⟩

theorem IsRadialTest.const_mul {R : ℝ} {f : ℝ → ℝ} (h : IsRadialTest R f) (c : ℝ) : IsRadialTest R (fun r => c * f r) := by
  refine ⟨contDiff_const.mul h.1, h.2.1.comp_left (g := fun y => c * y) (by simp), ?_⟩
  refine Subset.trans (closure_mono ?_) h.2.2
  intro r hr hz
  exact hr (by simp [hz])

theorem IsRadialTest.add {R : ℝ} {f g : ℝ → ℝ} (hf : IsRadialTest R f) (hg : IsRadialTest R g) :
    IsRadialTest R (fun r => f r + g r) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  have : tsupport (fun r => f r + g r) ⊆ tsupport f ∪ tsupport g := by
    refine closure_minimal ?_ (isClosed_closure.union isClosed_closure)
    refine (Function.support_add f g).trans ?_
    exact union_subset_union subset_closure subset_closure
  exact this.trans (union_subset hf.2.2 hg.2.2)

theorem tsupport_radTest_subset {θ : ℝ → ℝ} (p : Poly3) :
    tsupport (radTest θ p) ⊆ {x : Phys | ‖x‖ ∈ tsupport θ} := by
  refine (tsupport_mul_subset_left (f := fun y : Phys => θ ‖y‖) (g := peval p)).trans ?_
  refine closure_minimal ?_ ((isClosed_tsupport θ).preimage continuous_norm)
  intro x hx
  exact subset_tsupport θ (fun h => hx (by simp [h]))

end ThermalCrystals.Ground.CuspRadialTests


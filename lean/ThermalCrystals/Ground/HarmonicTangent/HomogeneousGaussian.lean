import ThermalCrystals.Ground.HarmonicTangent.PolynomialIntegrability

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

set_option maxHeartbeats 800000

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology BigOperators

def gExp (b : ℝ) (x : Space) : ℂ := (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) : ℂ)

lemma gExp_one_smul {b : ℝ} (hb : 0 < b) (x : Space) :
    gExp b (b • x) = gExp 1 x := by
  unfold gExp
  congr 2
  rw [norm_smul, Real.norm_of_nonneg hb.le]
  field_simp [hb.ne']

lemma gaussian_integral_scale (H : Space → ℂ) {b : ℝ} (hb : 0 < b) :
    (∫ x, gExp b x * H x) = (b ^ 3 : ℝ) • ∫ x, gExp 1 x * H (b • x) := by
  have hs := Measure.integral_comp_smul_of_nonneg (μ := volume) (fun x => gExp b x * H x) b
    (hR := hb.le)
  have hr : Module.finrank ℝ Space = 3 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [hr] at hs
  have hpoint : (fun x => gExp b (b • x) * H (b • x)) = fun x => gExp 1 x * H (b • x) := by
    funext x
    rw [gExp_one_smul hb]
  rw [hpoint] at hs
  rw [hs]
  simp [smul_smul, hb.ne']

lemma eval_smul_homogeneous_sum {N : ℕ} (D : MvPolynomial (Fin 3) ℂ)
    (hD : D.totalDegree ≤ N) (s : ℝ) (x : Space) :
    MvPolynomial.eval (fun i => (((s • x) : Space) i : ℂ)) D =
      ∑ j ∈ Finset.range (N + 1), (s : ℂ) ^ j *
        MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (MvPolynomial.homogeneousComponent j D) := by
  have hDsum : D = ∑ j ∈ Finset.range (N + 1), MvPolynomial.homogeneousComponent j D := by
    calc
      D = ∑ j ∈ Finset.range (D.totalDegree + 1), MvPolynomial.homogeneousComponent j D :=
        (MvPolynomial.sum_homogeneousComponent D).symm
      _ = _ := by
        apply Finset.sum_subset
        · intro j hj
          exact Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega))
        · intro j _ hj
          apply MvPolynomial.homogeneousComponent_eq_zero
          by_contra hn
          apply hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hn))
  conv_lhs => rw [hDsum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hsx : (fun i => (((s • x) : Space) i : ℂ)) =
      (s : ℂ) • fun i => ((x i : ℝ) : ℂ) := by
    funext i
    simp
  rw [hsx, (MvPolynomial.homogeneousComponent_isHomogeneous j D).eval_smul]

lemma gaussian_scaled_component_sum {N : ℕ} (D : MvPolynomial (Fin 3) ℂ)
    (hD : D.totalDegree ≤ N) {b : ℝ} (hb : 0 < b) :
    (∫ x, gExp b x * MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D) =
      ∑ j ∈ Finset.range (N + 1), (b : ℂ) ^ (3 + j) *
        ∫ x, gExp 1 x * MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
          (MvPolynomial.homogeneousComponent j D) := by
  rw [gaussian_integral_scale (fun x => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) D) hb]
  rw [← integral_smul]
  have hsum := eval_smul_homogeneous_sum D hD
  simp_rw [hsum]
  simp_rw [Finset.mul_sum, Finset.smul_sum]
  have hint (j : ℕ) : Integrable (fun x => (b ^ 3 : ℝ) •
      (gExp 1 x * ((b : ℂ) ^ j * MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
        (MvPolynomial.homogeneousComponent j D)))) := by
    have hi := ((integrable_gaussian_eval (MvPolynomial.homogeneousComponent j D)).const_mul
      ((b : ℂ) ^ j)).smul (b ^ 3 : ℝ)
    apply hi.congr
    filter_upwards with x
    dsimp [gExp]
    ring
  rw [integral_finsetSum _ (fun j _ => hint j)]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∫ x, (b ^ 3 : ℝ) • ((b : ℂ) ^ j *
        (gExp 1 x * MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
          (MvPolynomial.homogeneousComponent j D))) := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = (b ^ 3 : ℝ) • ((b : ℂ) ^ j *
        ∫ x, gExp 1 x * MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ))
          (MvPolynomial.homogeneousComponent j D)) := by
      rw [integral_smul, integral_const_mul]
    _ = _ := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      rw [pow_add]
      push_cast
      ring_nf
      rfl

end ThermalCrystals.Ground.HarmonicTangent

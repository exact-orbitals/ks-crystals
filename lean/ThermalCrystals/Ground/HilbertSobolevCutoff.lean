module

public import ThermalCrystals.Ground.HilbertHardyIteration

/-! # Products of smooth and weakly differentiable functions -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H]

section FirstOrder
variable [NormedSpace ℝ H]

theorem fderiv_eq_sum_axes (χ : Euclid n → ℝ) (x v : Euclid n) :
    fderiv ℝ χ x v = ∑ i, v i * fderiv ℝ χ x (EuclideanSpace.single i (1:ℝ)) := by
  have h : v = ∑ i, v i • EuclideanSpace.single i (1:ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  conv_lhs => rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The product rule for a smooth function and a weakly differentiable function with values in a
Hilbert space. -/
theorem HasHilbertWeakGradientN.smooth_smul {f : Euclid n → H} {g : Fin n → Euclid n → H}
    (hg : HasHilbertWeakGradientN f g) (hf : LocallyIntegrable f volume)
    (hgi : ∀ j, LocallyIntegrable (g j) volume) {χ : Euclid n → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    HasHilbertWeakGradientN (fun x => χ x • f x) (fun j x =>
      (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ))) • f x + χ x • g j x) := by
  intro φ hφ hc v
  let d := fun (a : Euclid n → ℝ) (x : Euclid n) => fderiv ℝ a x v
  have hd (a : Euclid n → ℝ) (ha : ContDiff ℝ ∞ a) : Continuous (d a) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have htest := hg (fun x => φ x * χ x) (hφ.mul hχ) hc.mul_right v
  let A := fun x => (d φ x * χ x) • f x
  let B := fun x => (φ x * d χ x) • f x
  let C := fun x => (φ x * χ x) • ∑ j, v j • g j x
  have hiA : Integrable A := hf.integrable_smul_left_of_hasCompactSupport
    ((hd φ hφ).mul hχ.continuous) (hc.fderiv_apply ℝ v).mul_right
  have hiB : Integrable B := hf.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul (hd χ hχ)) hc.mul_right
  have ht : ∫ x, A x + B x = -∫ x, C x := by
    convert htest using 1
    congr 1
    funext x
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hχ.differentiable (by simp) x)]
    simp [A,B,d, add_smul, add_comm, mul_comm]
  rw [integral_add hiA hiB] at ht
  have hs (x : Euclid n) :
      φ x • ∑ j, v j • (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ)) • f x + χ x • g j x) =
        B x + C x := by
    simp only [B,C,d, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [fderiv_eq_sum_axes]
    simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hl : (fun x => fderiv ℝ φ x v • χ x • f x) = A := by
    funext x
    exact smul_smul _ _ _
  simp_rw [hs]
  rw [hl]
  have hsum : LocallyIntegrable (fun x => ∑ j, v j • g j x) volume := by
    apply locallyIntegrable_finsetSum
    exact fun j _ => (hgi j).smul _
  have hiC : Integrable C := hsum.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul hχ.continuous) hc.mul_right
  rw [integral_add hiB hiC]
  rw [← add_eq_zero_iff_eq_neg] at ht ⊢
  rwa [← add_assoc]

end FirstOrder

variable [InnerProductSpace ℝ H]

theorem compact_mul_memLp {a : Euclid n → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    {u : Euclid n → H} (hu : MemLp u 2 volume) : MemLp (fun x => a x • u x) 2 volume := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous ha
  exact hu.of_le_mul (ha.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

theorem HasHilbertWeakGradientN_add {u v : Euclid n → H} {g h : Fin n → Euclid n → H}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hg : ∀ j, MemLp (g j) 2 volume)
    (hh : ∀ j, MemLp (h j) 2 volume) (wu : HasHilbertWeakGradientN u g)
    (wv : HasHilbertWeakGradientN v h) :
    HasHilbertWeakGradientN (fun x => u x + v x) (fun j x => g j x + h j x) := by
  intro φ hd hc z
  have hA (f : Euclid n → H) (hm : MemLp f 2 volume) : Integrable (fun x => (fderiv ℝ φ x z) • f x) :=
    (hm.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ z)
  have hB (G : Fin n → Euclid n → H) (hm : ∀ j, MemLp (G j) 2 volume) :
      Integrable (fun x => φ x • ∑ j, z j • G j x) := by
    apply LocallyIntegrable.integrable_smul_left_of_hasCompactSupport _ hd.continuous hc
    apply locallyIntegrable_finsetSum
    exact fun j _ => ((hm j).locallyIntegrable (by norm_num)).smul _
  simp only [smul_add, Finset.sum_add_distrib, integral_add (hA u hu) (hA v hv),
    integral_add (hB g hg) (hB h hh), wu φ hd hc z, wv φ hd hc z, neg_add]

end ThermalCrystals.Ground

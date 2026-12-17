import ThermalCrystals.InteriorOscillation
import ThermalCrystals.AdjointCoulombRegularity

/-! Interior regularity of the actual harmonic comparison gradient. -/
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Laplacian ContDiff
noncomputable section
namespace ThermalCrystals.InteriorOscillation
open CoulombSystems AdjointCoulomb
local notation "eb" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem laplacian_tsupport {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    tsupport (Δ φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  rw [LocalH1.laplacian_eq_sum_dir (hφ.of_le (by simp))]
  apply Finset.sum_eq_zero
  intro i _
  exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ (fun y => fderiv ℝ φ y (eb i)) z (eb i)) (fun h => hn
    ((tsupport_fderiv_apply_subset ℝ (eb i)).trans (tsupport_fderiv_apply_subset ℝ (eb i)) h))

private theorem pair_laplacian_zero {B : Set Phys} (hB : IsOpen B) {u : Phys → ℝ} {H : Phys → Phys}
    (h : ∀ i, HasWeakPartialOn u (fun x => H x i) B i)
    (hh : ∀ φ ∈ testFns B, (∫ x, ⟪gradient φ x,H x⟫_ℝ) = 0) {φ : Phys → ℝ}
    (hφ : φ ∈ testFns B) : (∫ x, Δ φ x * u x) = 0 := by
  let f i (x : Phys) := fderiv ℝ φ x (eb i)
  let d i (x : Phys) := fderiv ℝ (f i) x (eb i)
  have hf i : f i ∈ testFns B :=
    ⟨LocalH1.contDiff_dir hφ.1 _,hφ.2.1.fderiv_apply ℝ _,(tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2⟩
  have hd i : d i ∈ testFns B :=
    ⟨LocalH1.contDiff_dir (hf i).1 _,(hf i).2.1.fderiv_apply ℝ _,(tsupport_fderiv_apply_subset ℝ _).trans (hf i).2.2⟩
  have h1 i : Integrable (fun x => d i x*u x) volume :=
    integrable_local_test hB (h i).1 (hd i).1.continuous (hd i).2.1 (hd i).2.2
  have h2 i : Integrable (fun x => f i x*H x i) volume :=
    integrable_local_test hB (h i).2.1 (hf i).1.continuous (hf i).2.1 (hf i).2.2
  have h3 i : (∫ x, d i x*u x) = -(∫ x, f i x*H x i) :=
    (h i).2.2 _ (hf i).1 (hf i).2.1 (hf i).2.2
  have hh' (x : Phys) : ⟪gradient φ x,H x⟫_ℝ = ∑ i, f i x*H x i := by
    rw [← (eb).sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_gradient_left,← EuclideanSpace.inner_basisFun_real (Fin 3) (H x) i]
    exact congrArg ((f i x) * ·) (real_inner_comm _ _)
  have hz := hh φ hφ
  simp_rw [hh'] at hz
  rw [integral_finsetSum _ fun i _ => h2 i] at hz
  simp_rw [LocalH1.laplacian_eq_sum_dir (hφ.1.of_le (by simp)),Finset.sum_mul]
  change (∫ x, ∑ i, d i x*u x) = _
  rw [integral_finsetSum _ fun i _ => h1 i]
  simp_rw [h3]
  rw [Finset.sum_neg_distrib,hz,neg_zero]

/-- Each Cartesian derivative of a weak harmonic comparison is itself distributionally
harmonic. Neither global harmonicity nor a smooth representative is needed. -/
theorem comparison_derivative_harmonic {B : Set Phys} (hB : IsOpen B) {u : Phys → ℝ} {H : Phys → Phys}
    (h : ∀ i, HasWeakPartialOn u (fun x => H x i) B i)
    (hh : ∀ φ ∈ testFns B, (∫ x, ⟪gradient φ x,H x⟫_ℝ) = 0) (i : Fin 3) {φ : Phys → ℝ}
    (hφ : φ ∈ testFns B) : (∫ x, Δ φ x * H x i) = 0 := by
  let ψ := fun x => fderiv ℝ φ x (eb i)
  have hψ : ψ ∈ testFns B := ⟨LocalH1.contDiff_dir hφ.1 _,hφ.2.1.fderiv_apply ℝ _,
    (tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2⟩
  have hΔ := laplacian_test hφ.1 hφ.2.1
  have hs := (laplacian_tsupport hφ.1).trans hφ.2.2
  have hw := (h i).2.2 (Δ φ) hΔ.1 hΔ.2 hs
  simp only [smul_eq_mul,partial_laplacian_commute hφ.1] at hw
  change (∫ x, Δ ψ x * u x) = -_ at hw
  rw [pair_laplacian_zero hB h hh hψ] at hw
  linarith

end ThermalCrystals.InteriorOscillation

import ThermalCrystals.LocalElliptic
import Common.Analysis.MultipliedEnsemble

/-!
# Quantitative smooth localization for the adjoint Coulomb estimate

All cutoffs below are genuine smooth compactly supported functions. Product
identities are proved from ordinary calculus and the existing weak-gradient
product rule; no boundary data are imposed on the localized function.
-/

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian
noncomputable section
namespace ThermalCrystals.AdjointCoulomb
open RealAnalysis.C2WeakGradient

theorem directional_mul {a b : Phys → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (x v : Phys) : fderiv ℝ (a * b) x v =
      a x * fderiv ℝ b x v + b x * fderiv ℝ a x v := by
  have hd := (((ha.differentiable (by simp)) x).hasFDerivAt).mul
    (((hb.differentiable (by simp)) x).hasFDerivAt)
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    using congrArg (fun L : Phys →L[ℝ] ℝ => L v) hd.fderiv

theorem second_directional_mul {a b : Phys → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (x v : Phys) :
    fderiv ℝ (fun y => fderiv ℝ (a * b) y v) x v =
      a x * fderiv ℝ (fun y => fderiv ℝ b y v) x v +
        b x * fderiv ℝ (fun y => fderiv ℝ a y v) x v +
          2 * fderiv ℝ a x v * fderiv ℝ b x v := by
  let Da := fun y => fderiv ℝ a y v
  let Db := fun y => fderiv ℝ b y v
  have hDa : ContDiff ℝ ∞ Da := CoulombSystems.LocalH1.contDiff_dir ha v
  have hDb : ContDiff ℝ ∞ Db := CoulombSystems.LocalH1.contDiff_dir hb v
  have he : (fun y => fderiv ℝ (a * b) y v) = a * Db + b * Da :=
    funext (fun y => directional_mul ha hb y v)
  have hd : HasFDerivAt (a * Db + b * Da)
      (fderiv ℝ (a * Db) x + fderiv ℝ (b * Da) x) x :=
    (((ha.mul hDb).differentiable (by simp) x).hasFDerivAt).add
      (((hb.mul hDa).differentiable (by simp) x).hasFDerivAt)
  rw [he, hd.fderiv]
  simp only [ContinuousLinearMap.add_apply]
  rw [directional_mul ha hDb, directional_mul hb hDa]
  dsimp [Da, Db]
  ring

/-- The fully expanded ordinary Laplacian product rule. -/
theorem laplacian_mul {a b : Phys → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : Phys) :
    Δ (a * b) x = a x * Δ b x + b x * Δ a x + 2 * ⟪gradient a x, gradient b x⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  calc
    _ = ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (a * b) y (e i)) x (e i) :=
      CoulombSystems.LocalH1.laplacian_eq_sum_dir ((ha.mul hb).of_le (by simp)) x
    _ = ∑ i : Fin 3, (a x * fderiv ℝ (fun y => fderiv ℝ b y (e i)) x (e i) +
        b x * fderiv ℝ (fun y => fderiv ℝ a y (e i)) x (e i) +
          2 * (fderiv ℝ a x (e i) * fderiv ℝ b x (e i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [second_directional_mul ha hb]
      ring
    _ = a x * Δ b x + b x * Δ a x + 2 * ⟪gradient a x, gradient b x⟫_ℝ := by
      rw [CoulombSystems.LocalH1.laplacian_eq_sum_dir (hb.of_le (by simp)),
        CoulombSystems.LocalH1.laplacian_eq_sum_dir (ha.of_le (by simp)),
        CoulombSystems.LocalH1.inner_gradient_eq_sum]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e]

/-- All derivatives of a test vanish off its support, including its Laplacian. -/
theorem laplacian_eq_zero_off_support {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {x : Phys} (hx : x ∉ tsupport φ) : Δ φ x = 0 := by
  rw [CoulombSystems.LocalH1.laplacian_eq_sum_dir (hφ.of_le (by simp))]
  apply Finset.sum_eq_zero
  intro i _
  apply image_eq_zero_of_notMem_tsupport
    (f := fun y : Phys => fderiv ℝ (fun z => fderiv ℝ φ z
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) y (EuclideanSpace.basisFun (Fin 3) ℝ i))
  exact fun hi => hx ((tsupport_fderiv_apply_subset ℝ _)
    ((tsupport_fderiv_apply_subset ℝ _) hi))

/-- Fixed smooth compact cutoffs have one positive bound on their first two derivatives. -/
theorem smooth_cutoff_bounds {χ : Phys → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : ∃ C : ℝ, 0 < C ∧
      ∀ x, |χ x| ≤ C ∧ ‖gradient χ x‖ ≤ C ∧ |Δ χ x| ≤ C := by
  obtain ⟨A, hA, hAb⟩ := (hc.isCompact_range hχ.continuous).isBounded.exists_pos_norm_lt
  obtain ⟨B, hB, hBb⟩ := ((CoulombSystems.LocalH1.hasCompactSupport_gradient hc).isCompact_range
    (CoulombSystems.LocalH1.continuous_gradient hχ)).isBounded.exists_pos_norm_lt
  obtain ⟨D, hD, hDb⟩ := ((laplacian_test hχ hc).2.isCompact_range
    (laplacian_test hχ hc).1.continuous).isBounded.exists_pos_norm_lt
  refine ⟨A + B + D, by positivity, fun x => ?_⟩
  have ha := hAb (χ x) ⟨x, rfl⟩
  have hb := hBb (gradient χ x) ⟨x, rfl⟩
  have hd := hDb (Δ χ x) ⟨x, rfl⟩
  rw [Real.norm_eq_abs] at ha hd
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Green's formula requires only a genuine locally integrable weak gradient. -/
theorem weak_green {f : Phys → ℝ} {g : Phys → Phys}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hw : HasWeakGradient f g) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    (∫ x, f x * Δ φ x) = -(∫ x, ⟪g x, gradient φ x⟫_ℝ) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hli (i : Fin 3) := integrable_test_direction hf
    (CoulombSystems.LocalH1.contDiff_dir hφ (e i)) (hc.fderiv_apply ℝ (e i)) (e i)
  have hri (i : Fin 3) := integrable_gradient_test hg
    (CoulombSystems.LocalH1.contDiff_dir hφ (e i)).continuous (hc.fderiv_apply ℝ (e i)) (e i)
  have he (x : Phys) : ⟪g x, gradient φ x⟫_ℝ =
      ∑ i, ⟪g x, e i⟫_ℝ * fderiv ℝ φ x (e i) := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    simp [e, inner_gradient_right]
  simp_rw [CoulombSystems.LocalH1.laplacian_eq_sum_dir (hφ.of_le (by simp)), Finset.mul_sum, he]
  rw [integral_finsetSum _ (fun i _ => hli i), integral_finsetSum _ (fun i _ => hri i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hw _ (CoulombSystems.LocalH1.contDiff_dir hφ (e i))
    (hc.fderiv_apply ℝ (e i)) (e i))

/-- Coordinate expansion for pairing a vector field with a smooth gradient. -/
theorem inner_field_gradient_sum (g : Phys → Phys) (χ : Phys → ℝ) (x : Phys) :
    ⟪g x, gradient χ x⟫_ℝ = ∑ i : Fin 3,
      ⟪g x, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ *
        fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  simp [inner_gradient_right]

/-- Integration by parts for a rough scalar against a smooth vector field
of the form φ∇χ. Every test integral is justified by local integrability. -/
theorem weak_cross_pair {f χ φ : Phys → ℝ} {g : Phys → Phys}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hw : HasWeakGradient f g) (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, f x * ⟪gradient χ x, gradient φ x⟫_ℝ) =
      -(∫ x, ⟪g x, gradient χ x⟫_ℝ * φ x) - (∫ x, f x * (Δ χ x * φ x)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun i (x : Phys) => fderiv ℝ χ x (e i)
  let DD := fun i (x : Phys) => fderiv ℝ (D i) x (e i)
  let P := fun i (x : Phys) => fderiv ℝ φ x (e i)
  have hD (i : Fin 3) : ContDiff ℝ ∞ (D i) := CoulombSystems.LocalH1.contDiff_dir hχ (e i)
  have hDD (i : Fin 3) : ContDiff ℝ ∞ (DD i) := CoulombSystems.LocalH1.contDiff_dir (hD i) (e i)
  have hP (i : Fin 3) : ContDiff ℝ ∞ (P i) := CoulombSystems.LocalH1.contDiff_dir hφ (e i)
  have hiA (i : Fin 3) : Integrable (fun x => f x * (D i x * P i x)) volume := by
    have hh := hf.integrable_smul_left_of_hasCompactSupport ((hD i).continuous.mul (hP i).continuous)
      (hc.fderiv_apply ℝ (e i)).mul_left
    simpa only [Pi.mul_apply, smul_eq_mul, mul_comm] using hh
  have hiB (i : Fin 3) : Integrable (fun x => f x * (DD i x * φ x)) volume := by
    have hh := hf.integrable_smul_left_of_hasCompactSupport ((hDD i).continuous.mul hφ.continuous)
      hc.mul_left
    simpa only [Pi.mul_apply, smul_eq_mul, mul_comm] using hh
  have hiC (i : Fin 3) : Integrable (fun x => ⟪g x, e i⟫_ℝ * (D i x * φ x)) volume :=
    integrable_gradient_test hg ((hD i).continuous.mul hφ.continuous) hc.mul_left (e i)
  have heach (i : Fin 3) :
      (∫ x, f x * (D i x * P i x)) + (∫ x, f x * (DD i x * φ x)) =
        -(∫ x, ⟪g x, e i⟫_ℝ * (D i x * φ x)) := by
    have hh := hw (D i * φ) ((hD i).mul hφ) hc.mul_left (e i)
    have he : (fun x => f x * fderiv ℝ (D i * φ) x (e i)) =
        (fun x => f x * (D i x * P i x) + f x * (DD i x * φ x)) := by
      funext x
      rw [directional_mul (hD i) hφ]
      dsimp [D, DD, P]
      ring
    have hs := integral_add (hiA i) (hiB i)
    rw [he, hs] at hh
    exact hh
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => heach i)
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  rw [← integral_finsetSum _ (fun i _ => hiA i),
    ← integral_finsetSum _ (fun i _ => hiB i),
    ← integral_finsetSum _ (fun i _ => hiC i)] at hsum
  have heA : (fun x => ∑ i : Fin 3, f x * (D i x * P i x)) =
      (fun x => f x * ⟪gradient χ x, gradient φ x⟫_ℝ) := by
    funext x
    rw [CoulombSystems.LocalH1.inner_gradient_eq_sum, Finset.mul_sum]
  have heB : (fun x => ∑ i : Fin 3, f x * (DD i x * φ x)) =
      (fun x => f x * (Δ χ x * φ x)) := by
    funext x
    rw [CoulombSystems.LocalH1.laplacian_eq_sum_dir (hχ.of_le (by simp)), Finset.sum_mul, Finset.mul_sum]
  have heC : (fun x => ∑ i : Fin 3, ⟪g x, e i⟫_ℝ * (D i x * φ x)) =
      (fun x => ⟪g x, gradient χ x⟫_ℝ * φ x) := by
    funext x
    rw [inner_field_gradient_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [D, e]; ring)
  rw [heA, heB, heC] at hsum
  linarith

end ThermalCrystals.AdjointCoulomb

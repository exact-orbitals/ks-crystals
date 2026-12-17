import ThermalCrystals.SpectatorAdjointTail
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The adjoint step for tests embedded through a possibly non-injective map

`transfer_adjoint_distribution` takes its tests as a submodule of the spatial
Hilbert space. In the physical application the tests are Euclidean functions
in a chart and enter the supercell Hilbert space through the chart embedding
`ι`. The graph defect is measured in the norm of `ι v`. That bound already
forces the tested functional to vanish on the kernel of `ι`, so the functional
factors through the range of `ι` without any injectivity hypothesis. Then
Hahn–Banach and the Riesz representation give the right-hand side exactly as
in `transfer_adjoint_distribution`. The vector `w` only needs a graph bound; it
need not be a test.
-/

open scoped InnerProductSpace
noncomputable section
namespace ThermalCrystals

theorem transfer_adjoint_tests {V X H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Submodule ℂ H) (A : D →ₗ[ℂ] H)
    (hsym : ∀ x y : D, inner ℂ (A x) (y : H) = inner ℂ (x : H) (A y))
    (ι h : V →ₗ[ℂ] X) (T : X →L[ℂ] H)
    (hT : ∀ v, T (ι v) ∈ D) {C Cw R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hdefect : ∀ v, ‖A ⟨T (ι v), hT v⟩ - T (h v)‖ ≤ C * ‖ι v‖)
    (w : X) (hwD : T w ∈ D) (hw : ‖A ⟨T w, hwD⟩‖ ≤ Cw)
    (P : H →L[ℂ] H) (hP : SpectatorTailCutoff D A P R) :
    ‖T.adjoint (P (T w))‖ ≤ ‖T‖ * Cw / R ∧
    ∃ rhs : X, ‖rhs‖ ≤ Cw * (‖T‖ + C) ∧ ∀ v,
      inner ℂ (h v) (T.adjoint (P (T w))) = inner ℂ (ι v) rhs := by
  let xw : D := ⟨T w, hwD⟩
  let Y : H := P (T w)
  let y : D := ⟨Y, hP.maps_domain xw⟩
  let F : X := T.adjoint Y
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hCw : 0 ≤ Cw := (norm_nonneg _).trans hw
  have hY : ‖Y‖ ≤ Cw / R := (hP.control hR0 xw hw).1
  have hAy : ‖A y‖ ≤ Cw := (hP.control hR0 xw hw).2
  have hYsmall : ‖Y‖ ≤ Cw := hY.trans (div_le_self hCw hR)
  have hF : ‖F‖ ≤ ‖T‖ * Cw / R := by
    calc
      ‖F‖ ≤ ‖T.adjoint‖ * ‖Y‖ := T.adjoint.le_opNorm Y
      _ = ‖T‖ * ‖Y‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖T‖ * (Cw / R) := mul_le_mul_of_nonneg_left hY (norm_nonneg _)
      _ = _ := by ring
  let k : ℝ := Cw * (‖T‖ + C)
  have hk : 0 ≤ k := mul_nonneg hCw (add_nonneg (norm_nonneg T) hC)
  let ℓ : V →ₗ[ℂ] ℂ := (innerSL ℂ Y).toLinearMap.comp (T.toLinearMap.comp h)
  have hpair (v : V) : ℓ v = inner ℂ (A y) (T (ι v)) -
      inner ℂ Y (A ⟨T (ι v), hT v⟩ - T (h v)) := by
    change inner ℂ Y (T (h v)) = _
    have hh := hsym y ⟨T (ι v), hT v⟩
    change inner ℂ (A y) (T (ι v)) = inner ℂ Y (A ⟨T (ι v), hT v⟩) at hh
    rw [inner_sub_right, ← hh]
    ring
  have hbound (v : V) : ‖ℓ v‖ ≤ k * ‖ι v‖ := by
    rw [hpair]
    calc
      _ ≤ ‖inner ℂ (A y) (T (ι v))‖ +
          ‖inner ℂ Y (A ⟨T (ι v), hT v⟩ - T (h v))‖ := norm_sub_le _ _
      _ ≤ ‖A y‖ * ‖T (ι v)‖ + ‖Y‖ * ‖A ⟨T (ι v), hT v⟩ - T (h v)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ Cw * (‖T‖ * ‖ι v‖) + Cw * (C * ‖ι v‖) :=
        add_le_add (mul_le_mul hAy (T.le_opNorm _) (norm_nonneg _) hCw)
          (mul_le_mul hYsmall (hdefect v) (norm_nonneg _) hCw)
      _ = _ := by
        change _ = Cw * (‖T‖ + C) * ‖ι v‖
        ring
  -- the functional vanishes on the kernel of the embedding
  have hker : LinearMap.ker ι ≤ LinearMap.ker ℓ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hb := hbound v
    rw [hv, norm_zero, mul_zero] at hb
    exact norm_le_zero_iff.mp hb
  let K : Subspace ℂ X := LinearMap.range ι
  let e := ι.quotKerEquivRange
  let ℓK : K →ₗ[ℂ] ℂ := ((LinearMap.ker ι).liftQ ℓ hker).comp e.symm.toLinearMap
  have hℓK (v : V) : ℓK ⟨ι v, LinearMap.mem_range_self ι v⟩ = ℓ v := by
    change (LinearMap.ker ι).liftQ ℓ hker (e.symm ⟨ι v, _⟩) = ℓ v
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hKbound (z : K) : ‖ℓK z‖ ≤ k * ‖z‖ := by
    obtain ⟨_, v, rfl⟩ := z
    rw [hℓK]
    exact hbound v
  let ℓc : StrongDual ℂ K := ℓK.mkContinuous k hKbound
  obtain ⟨L, hL, hLn⟩ := exists_extension_norm_eq K ℓc
  let rhs : X := (InnerProductSpace.toDual ℂ X).symm L
  have hn : ‖rhs‖ ≤ k := by
    have heq : ‖rhs‖ = ‖L‖ := (InnerProductSpace.toDual ℂ X).symm.norm_map L
    rw [heq, hLn]
    exact ℓc.opNorm_le_bound hk hKbound
  refine ⟨hF, rhs, hn, ?_⟩
  intro v
  have hrepr : inner ℂ rhs (ι v) = L (ι v) := by
    change (InnerProductSpace.toDual ℂ X rhs) (ι v) = L (ι v)
    dsimp only [rhs]
    rw [(InnerProductSpace.toDual ℂ X).apply_symm_apply]
  have hext : L (ι v) = ℓ v := by
    have h1 := hL ⟨ι v, LinearMap.mem_range_self ι v⟩
    change L (ι v) = ℓK ⟨ι v, _⟩ at h1
    rw [h1, hℓK]
  have heq : inner ℂ F (h v) = inner ℂ rhs (ι v) := by
    calc
      inner ℂ F (h v) = inner ℂ Y (T (h v)) := T.adjoint_inner_left _ _
      _ = ℓ v := rfl
      _ = inner ℂ rhs (ι v) := by rw [hrepr, hext]
  have hc := congrArg (starRingEnd ℂ) heq
  simpa only [inner_conj_symm] using hc

end ThermalCrystals

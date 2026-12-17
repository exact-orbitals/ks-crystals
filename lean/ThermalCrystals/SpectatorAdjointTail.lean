import ThermalCrystals.Defs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# An interior adjoint distribution from a high-transfer tail

The explicit cutoff hypotheses below stand in for an unbounded spectral theorem
that is not available. The proof works on a symmetric operator domain and
for any linear test operator, so it applies in particular to the
formally symmetric scalar Coulomb operator on compact smooth tests.

Hahn–Banach extends the bounded test functional and the proved Hilbert-space
Riesz representation gives its `L²` representative. No boundary condition on
`F = T* P_R T w` is imposed, and no physical graph defect is inferred here.
-/

open Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace ThermalCrystals

/-- Explicit cutoff assumptions, in complex Hilbert-space generality. This is input data, not an
assertion of an unbounded spectral theorem. Domain invariance makes every
operator application meaningful. -/
structure SpectatorTailCutoff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (A : D →ₗ[ℂ] H) (P : H →L[ℂ] H) (R : ℝ) : Prop where
  maps_domain : ∀ x : D, P (x : H) ∈ D
  commutes : ∀ x : D, A ⟨P (x : H), maps_domain x⟩ = P (A x)
  tail_bound : ∀ x : D, ‖P (x : H)‖ ≤ ‖A x‖ / R
  graph_bound : ∀ x : D, ‖A ⟨P (x : H), maps_domain x⟩‖ ≤ ‖A x‖

/-- The two tail estimates needed by the adjoint argument. -/
theorem SpectatorTailCutoff.control {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} {A : D →ₗ[ℂ] H}
    {P : H →L[ℂ] H} {R Cw : ℝ} (hP : SpectatorTailCutoff D A P R)
    (hR : 0 < R) (x : D) (hx : ‖A x‖ ≤ Cw) :
    ‖P (x : H)‖ ≤ Cw / R ∧ ‖A ⟨P (x : H), hP.maps_domain x⟩‖ ≤ Cw := by
  exact ⟨(hP.tail_bound x).trans (div_le_div_of_nonneg_right hx hR.le),
    (hP.graph_bound x).trans hx⟩

/-- The adjoint step, with explicit constants uniform in `R ≥ 1`.
`K` is the linear space of tests in the spatial Hilbert space `X`; `h` is their
scalar operator. The result is stronger than the Coulomb specialization:
formal symmetry of `h` is unnecessary for this bounded-functional argument.
The last pairing says precisely that `h* F` has an `X` representative. When
`h` is the formally symmetric scalar operator on compact smooth tests, this
is its interior distributional equation, without boundary data for `F`. -/
theorem transfer_adjoint_distribution {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Submodule ℂ H) (A : D →ₗ[ℂ] H)
    (hsym : ∀ x y : D, inner ℂ (A x) (y : H) = inner ℂ (x : H) (A y))
    (K : Submodule ℂ X) (h : K →ₗ[ℂ] X) (T : X →L[ℂ] H)
    (hT : ∀ f : K, T (f : X) ∈ D) {C Cw R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hdefect : ∀ f : K, ‖A ⟨T (f : X), hT f⟩ - T (h f)‖ ≤ C * ‖(f : X)‖)
    (w : K) (hw : ‖A ⟨T (w : X), hT w⟩‖ ≤ Cw)
    (P : H →L[ℂ] H) (hP : SpectatorTailCutoff D A P R) :
    ‖T.adjoint (P (T (w : X)))‖ ≤ ‖T‖ * Cw / R ∧
    ∃ rhs : X, ‖rhs‖ ≤ Cw * (‖T‖ + C) ∧ ∀ f : K,
      inner ℂ (h f) (T.adjoint (P (T (w : X)))) = inner ℂ (f : X) rhs := by
  let xw : D := ⟨T (w : X), hT w⟩
  let Y : H := P (T (w : X))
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
  let ℓ : K →ₗ[ℂ] ℂ := (innerSL ℂ Y).toLinearMap.comp (T.toLinearMap.comp h)
  have hpair (f : K) : ℓ f = inner ℂ (A y) (T (f : X)) -
      inner ℂ Y (A ⟨T (f : X), hT f⟩ - T (h f)) := by
    change inner ℂ Y (T (h f)) = _
    have hh := hsym y ⟨T (f : X), hT f⟩
    change inner ℂ (A y) (T (f : X)) = inner ℂ Y (A ⟨T (f : X), hT f⟩) at hh
    rw [inner_sub_right, ← hh]
    ring
  have hbound (f : K) : ‖ℓ f‖ ≤ k * ‖f‖ := by
    rw [hpair]
    calc
      _ ≤ ‖inner ℂ (A y) (T (f : X))‖ +
          ‖inner ℂ Y (A ⟨T (f : X), hT f⟩ - T (h f))‖ := norm_sub_le _ _
      _ ≤ ‖A y‖ * ‖T (f : X)‖ + ‖Y‖ * ‖A ⟨T (f : X), hT f⟩ - T (h f)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ Cw * (‖T‖ * ‖(f : X)‖) + Cw * (C * ‖(f : X)‖) :=
        add_le_add (mul_le_mul hAy (T.le_opNorm _) (norm_nonneg _) hCw)
          (mul_le_mul hYsmall (hdefect f) (norm_nonneg _) hCw)
      _ = _ := by
        change _ = Cw * (‖T‖ + C) * ‖(f : X)‖
        ring
  let ℓc : K →L[ℂ] ℂ := ℓ.mkContinuous k hbound
  obtain ⟨L, hL, hLn⟩ := exists_extension_norm_eq K ℓc
  let rhs : X := (InnerProductSpace.toDual ℂ X).symm L
  have hn : ‖rhs‖ ≤ k := by
    have heq : ‖rhs‖ = ‖L‖ := (InnerProductSpace.toDual ℂ X).symm.norm_map L
    rw [heq, hLn]
    exact ℓc.opNorm_le_bound hk hbound
  refine ⟨hF, rhs, hn, ?_⟩
  intro f
  have hrepr : inner ℂ rhs (f : X) = L (f : X) := by
    change (InnerProductSpace.toDual ℂ X rhs) (f : X) = L (f : X)
    dsimp only [rhs]
    rw [(InnerProductSpace.toDual ℂ X).apply_symm_apply]
  have heq : inner ℂ F (h f) = inner ℂ rhs (f : X) := by
    calc
      inner ℂ F (h f) = inner ℂ Y (T (h f)) := T.adjoint_inner_left _ _
      _ = ℓ f := rfl
      _ = L (f : X) := (hL f).symm
      _ = inner ℂ rhs (f : X) := hrepr.symm
  have hc := congrArg (starRingEnd ℂ) heq
  simpa only [inner_conj_symm] using hc

end ThermalCrystals

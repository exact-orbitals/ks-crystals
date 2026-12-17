import ThermalCrystals.Ground.LiftSecondTagVaryingForm

/-! # Keep the X kinetic energy when changing receiver coefficients -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity

variable {X Q : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Change the spectator part of an X-reference energy and keep all the other
energy terms fixed. For the X-energy graph, `P` reads its spectator column. -/
def receiverSeedFiberOp (P : X →L[ℝ] Q) (B : Q →L[ℝ] Q) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X + P.adjoint.comp ((B - ContinuousLinearMap.id ℝ Q).comp P)

/-- The difference of the physical fibre forms has no X-kinetic term. -/
theorem receiver_seed_fiber_sub (P : X →L[ℝ] Q) (B₁ B₀ : Q →L[ℝ] Q) :
    receiverSeedFiberOp P B₁ - receiverSeedFiberOp P B₀ = P.adjoint.comp ((B₁ - B₀).comp P) := by
  ext1 x
  simp only [receiverSeedFiberOp, add_apply, comp_apply, sub_apply, map_sub]
  abel_nf

/-- The lower and upper physical comparison constants transfer unchanged
when the reference spectator projection is contractive. -/
theorem receiver_seed_fiber_comparison (P : X →L[ℝ] Q) (hP : ‖P‖ ≤ 1) (B : Q →L[ℝ] Q)
    {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b)
    (bounds : ∀ v : Q, a * ‖v‖ ^ 2 ≤ inner ℝ (B v) v ∧ inner ℝ (B v) v ≤ b * ‖v‖ ^ 2)
    (x : X) : a * ‖x‖ ^ 2 ≤ inner ℝ (receiverSeedFiberOp P B x) x ∧
      inner ℝ (receiverSeedFiberOp P B x) x ≤ b * ‖x‖ ^ 2 := by
  have p : ‖P x‖ ≤ ‖x‖ := (P.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have ps := pow_le_pow_left₀ (norm_nonneg _) p 2
  have eq : inner ℝ (receiverSeedFiberOp P B x) x =
      ‖x‖ ^ 2 - ‖P x‖ ^ 2 + inner ℝ (B (P x)) (P x) := by
    simp only [receiverSeedFiberOp, add_apply, comp_apply, id_apply, inner_add_left,
      adjoint_inner_left, sub_apply, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  rw [eq]
  exact ⟨by nlinarith only [(bounds (P x)).1, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ps)],
    by nlinarith only [(bounds (P x)).2, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ps)]⟩

/-- The bound on the finite coefficient difference is inherited with no
factor from the spectator gate or the number of X derivatives. -/
theorem receiver_seed_fiber_difference_norm (P : X →L[ℝ] Q) (hP : ‖P‖ ≤ 1)
    (B₁ B₀ : Q →L[ℝ] Q) (h : ℝ) (L : ℝ) (cap : ‖h⁻¹ • (B₁ - B₀)‖ ≤ L) :
    ‖h⁻¹ • (receiverSeedFiberOp P B₁ - receiverSeedFiberOp P B₀)‖ ≤ L := by
  rw [receiver_seed_fiber_sub]
  have hp : ‖P.adjoint‖ ≤ 1 := by simpa using hP
  have eq : h⁻¹ • P.adjoint.comp ((B₁ - B₀).comp P) =
      P.adjoint.comp ((h⁻¹ • (B₁ - B₀)).comp P) := by
    ext1 x
    simp only [smul_apply, comp_apply, map_smul]
  rw [eq]
  calc
    _ ≤ ‖P.adjoint‖ * ‖(h⁻¹ • (B₁ - B₀)).comp P‖ := P.adjoint.opNorm_comp_le _
    _ ≤ ‖(h⁻¹ • (B₁ - B₀)).comp P‖ := mul_le_of_le_one_left (norm_nonneg _) hp
    _ ≤ ‖h⁻¹ • (B₁ - B₀)‖ * ‖P‖ := opNorm_comp_le _ _
    _ ≤ ‖h⁻¹ • (B₁ - B₀)‖ := mul_le_of_le_one_right (norm_nonneg _) hP
    _ ≤ L := cap

/-- The same lifted gate crosses the fibre coefficient difference using
only the corresponding crossing on the spectator component. -/
theorem receiver_seed_fiber_difference_cross (P : X →L[ℝ] Q) (A : X →L[ℝ] X) (R : Q →L[ℝ] Q)
    (read : P.comp A = R.comp P) (B₁ B₀ : Q →L[ℝ] Q) (h : ℝ)
    (cross : ∀ u v : Q, inner ℝ ((h⁻¹ • (B₁ - B₀)) u) (R v) =
      inner ℝ ((h⁻¹ • (B₁ - B₀)) (R u)) v) (x z : X) :
    let Δ := h⁻¹ • (receiverSeedFiberOp P B₁ - receiverSeedFiberOp P B₀)
    inner ℝ (Δ x) (A z) = inner ℝ (Δ (A x)) z := by
  intro Δ
  have read' (v : X) : P (A v) = R (P v) := DFunLike.congr_fun read v
  dsimp only [Δ]
  rw [receiver_seed_fiber_sub]
  simp only [smul_apply, comp_apply, real_inner_smul_left, adjoint_inner_left, read']
  simpa only [smul_apply, real_inner_smul_left] using cross (P x) (P z)

section EnergyFiber
variable {m : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One receiver slice keeps the original half X kinetic coefficient and
changes only the spectator matrix. -/
theorem receiver_seed_x_fiber_pair (I : F →L[ℝ] H) (B : Column m F →L[ℝ] Column m F)
    (w θ : energyGraph m I) :
    inner ℝ (receiverSeedFiberOp (energyTransverse I) B w) θ =
      inner ℝ (B (energyTransverse I w)) (energyTransverse I θ) +
        (1 / 2 : ℝ) * ∑ i, inner ℝ (energyGradient I i w) (energyGradient I i θ) := by
  simp only [receiverSeedFiberOp, add_apply, comp_apply, id_apply, inner_add_left,
    adjoint_inner_left, sub_apply, inner_sub_left]
  rw [energy_inner I w θ]
  ring

/-- Lift the original physical IMS error to the X-energy fibre. No norm of
the form lift of the spectator gate is used. -/
theorem receiver_seed_x_fiber_mask_ims (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (E : H →L[ℝ] V) (compat : I.comp A = K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (B : Column m F →L[ℝ] Column m F)
    (ims : ∀ v : Column m F,
      inner ℝ (B (A.compLpL 2 volume v)) (A.compLpL 2 volume v) ≤
        inner ℝ (B v) (A.compLpL 2 volume (A.compLpL 2 volume v)) +
          ‖E.compLpL 2 volume (I.compLpL 2 volume v)‖ ^ 2)
    (w : energyGraph m I) :
    let T := transverseMask I A K compat
    let M := receiverSeedFiberOp (energyTransverse I) B
    inner ℝ (M (T w)) (T w) ≤ inner ℝ (M w) (T (T w)) +
      ‖E.compLpL 2 volume (energyValue I w)‖ ^ 2 := by
  intro T M
  dsimp only [M]
  rw [receiver_seed_x_fiber_pair, receiver_seed_x_fiber_pair]
  have kin (i : Fin m) := symmetric_column_pair K sym (energyGradient I i w)
    (K.compLpL 2 volume (energyGradient I i w))
  simp only [T, transverseMask_transverse, transverseMask_gradient, kin]
  have h := ims (energyTransverse I w)
  change _ ≤ _ + ‖E.compLpL 2 volume (energyValue I w)‖ ^ 2 at h
  linarith only [h]

end EnergyFiber

end ThermalCrystals.Ground.LiftRegularity

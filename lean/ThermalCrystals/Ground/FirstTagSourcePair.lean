module

public import ThermalCrystals.Ground.FirstTagSourceTaylor

/-!
# The interaction of the two tags in the increment of the first

Let `L` be the periodic Green function on space. When the first tag moves by `x` and the second is
displaced by `y`, their interaction changes by `L(v − x) − L(v)` with `v = R − c + y`. The
derivatives of this function of `x` are those of `L`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open Interacting Transport

/-- The change of the interaction of the two tags in terms of the Green function on space. -/
theorem twoHoleSelectedPairIncrement_eq_lift {S : Lattice} {G : Cell → ℝ}
    (g : GreenLocalRepresentative S G) (c R x y : Phys) :
    twoHoleSelectedPairIncrement g (reducePosition S c) (reducePosition S R) x y =
      S.lift g.value (R - c + y - x) - S.lift g.value (R - c) := by
  unfold twoHoleSelectedPairIncrement
  have e1 : (reducePosition S R + greenProjection S y) - (reducePosition S c + greenProjection S x) =
      reducePosition S (R - c + y - x) := by
    show (reducePosition S R + reducePosition S y) - (reducePosition S c + reducePosition S x) = _
    rw [reducePosition_sub, reducePosition_add, reducePosition_sub]
    abel
  have e2 : reducePosition S R - reducePosition S c = reducePosition S (R - c) := (reducePosition_sub S R c).symm
  rw [e1, e2]
  rfl

/-- The change `L(v − x) − L(v)` of the interaction as a function of the displacement of the first
tag. -/
def pairDifferenceFn (L : Phys → ℝ) (v : Phys) (x : Phys) : ℝ := L (v - x) - L v

theorem pairDifferenceFn_zero (L : Phys → ℝ) (v : Phys) : pairDifferenceFn L v 0 = 0 := by
  simp [pairDifferenceFn]

/-- The change of the interaction of the two tags in the increment of the first. -/
theorem firstTag_pair_eq {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (c R x y : Phys) :
    twoHoleSelectedPairIncrement g (reducePosition S c) (reducePosition S R) x y -
        twoHoleSelectedPairIncrement g (reducePosition S c) (reducePosition S R) 0 y =
      pairDifferenceFn (S.lift g.value) (R - c + y) x := by
  rw [twoHoleSelectedPairIncrement_eq_lift, twoHoleSelectedPairIncrement_eq_lift, pairDifferenceFn,
    sub_zero]
  ring

theorem contDiffAt_pairDifferenceFn {L : Phys → ℝ} {v x : Phys} {m : ℕ}
    (h : ContDiffAt ℝ m L (v - x)) : ContDiffAt ℝ m (pairDifferenceFn L v) x :=
  (h.comp x (contDiffAt_const.sub contDiffAt_id)).sub contDiffAt_const

/-- The derivatives of the change of the interaction. -/
theorem iteratedFDeriv_pairDifferenceFn {L : Phys → ℝ} {v x : Phys} {j : ℕ} (hj : j ≠ 0)
    (h : ContDiffAt ℝ j L (v - x)) :
    iteratedFDeriv ℝ j (pairDifferenceFn L v) x =
      (iteratedFDeriv ℝ j L (v - x)).compContinuousLinearMap
        fun _ => ((ContinuousLinearEquiv.neg ℝ : Phys ≃L[ℝ] Phys) : Phys →L[ℝ] Phys) := by
  have hQ : ContDiffAt ℝ j (fun x => L (v - x)) x := h.comp x (contDiffAt_const.sub contDiffAt_id)
  have e0 : pairDifferenceFn L v = (fun x => L (v - x)) - fun _ => L v := rfl
  rw [e0, iteratedFDeriv_sub_apply hQ contDiffAt_const, iteratedFDeriv_const_of_ne hj, Pi.zero_apply,
    sub_zero]
  have e1 : (fun x => L (v - x)) =
      (fun w => L (v + w)) ∘ (ContinuousLinearEquiv.neg ℝ : Phys ≃L[ℝ] Phys) := by
    funext w; simp [sub_eq_add_neg]
  rw [e1, ← iteratedFDerivWithin_univ]
  have := (ContinuousLinearEquiv.neg ℝ : Phys ≃L[ℝ] Phys).iteratedFDerivWithin_comp_right
    (fun w => L (v + w)) uniqueDiffOn_univ (mem_univ (-x)) j
  rw [preimage_univ] at this
  rw [this, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_left]
  simp [sub_eq_add_neg]

theorem norm_iteratedFDeriv_pairDifferenceFn_le {L : Phys → ℝ} {v x : Phys} {j : ℕ} (hj : j ≠ 0)
    (h : ContDiffAt ℝ j L (v - x)) :
    ‖iteratedFDeriv ℝ j (pairDifferenceFn L v) x‖ ≤ ‖iteratedFDeriv ℝ j L (v - x)‖ := by
  rw [iteratedFDeriv_pairDifferenceFn hj h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ?_)
  exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp).trans le_rfl

/-- The Taylor coefficients of the change of the interaction at `0`. -/
theorem iteratedFDeriv_pairDifferenceFn_zero {L : Phys → ℝ} {v : Phys} {j : ℕ} (hj : j ≠ 0)
    (h : ContDiffAt ℝ j L v) (ι : Fin j → Fin 3) :
    iteratedFDeriv ℝ j (pairDifferenceFn L v) 0 (unitVecs ι) =
      (-1) ^ j * iteratedFDeriv ℝ j L v (unitVecs ι) := by
  rw [iteratedFDeriv_pairDifferenceFn hj (by simpa using h), sub_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have e : (fun t => ((ContinuousLinearEquiv.neg ℝ : Phys ≃L[ℝ] Phys) : Phys →L[ℝ] Phys)
      (unitVecs ι t)) = fun t => (-1 : ℝ) • unitVecs ι t := by
    funext t; simp
  rw [e, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

end ThermalCrystals.Ground

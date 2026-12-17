import ThermalCrystals.Ground.TheoremJBSourceTaylor

/-!
# Theorem J (R-inst-B): the pair part of the first-tag increment

* `cellPoint_sub_phys`, `twoHoleSelectedPairIncrement_eq_lift`: the selected pair increment is
  `L(R − c + y − x) − L(R − c)` with `L = S.lift g.value` the lifted Green representative.
* `pairTaylorFn L v x = L(v − x) − L(v)`; with `v = R − c + y` the pair part of `B(x, y)` is
  `pairTaylorFn L v` (`firstTag_pair_eq`).
* `iteratedFDeriv_pairTaylorFn`: for `j ≥ 1` its `j`-th derivative at `x` is `D^j L(v − x)`
  composed with `−id`; so its norm is at most `‖D^j L(v − x)‖`, its coefficients at `0` are
  `(−1)^j D^j L(v)[e_ι]`, and two such functions differ by at most `‖D^j L(v₁ − x) − D^j L(v₂ − x)‖`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

theorem cellPoint_sub_phys (S : Lattice) (a b : Phys) :
    cellPoint S (a - b) = cellPoint S a - cellPoint S b := by
  have h := cellPoint_add_phys S (a - b) b
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The selected pair increment through the lifted Green representative. -/
theorem twoHoleSelectedPairIncrement_eq_lift {S : Lattice} {G : Cell → ℝ}
    (g : GreenLocalRepresentative S G) (c R x y : Phys) :
    twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) x y =
      S.lift g.value (R - c + y - x) - S.lift g.value (R - c) := by
  unfold twoHoleSelectedPairIncrement
  have e1 : (cellPoint S R + greenProjection S y) - (cellPoint S c + greenProjection S x) =
      cellPoint S (R - c + y - x) := by
    show (cellPoint S R + cellPoint S y) - (cellPoint S c + cellPoint S x) = _
    rw [cellPoint_sub_phys, cellPoint_add_phys, cellPoint_sub_phys]
    abel
  have e2 : cellPoint S R - cellPoint S c = cellPoint S (R - c) := (cellPoint_sub_phys S R c).symm
  rw [e1, e2]
  rfl

/-- The pair part of the first-tag increment as a function of the first tag. -/
def pairTaylorFn (L : Phys → ℝ) (v : Phys) (x : Phys) : ℝ := L (v - x) - L v

theorem pairTaylorFn_zero (L : Phys → ℝ) (v : Phys) : pairTaylorFn L v 0 = 0 := by
  simp [pairTaylorFn]

/-- The pair part of `B(x, y)`. -/
theorem firstTag_pair_eq {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (c R x y : Phys) :
    twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) x y -
        twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) 0 y =
      pairTaylorFn (S.lift g.value) (R - c + y) x := by
  rw [twoHoleSelectedPairIncrement_eq_lift, twoHoleSelectedPairIncrement_eq_lift, pairTaylorFn,
    sub_zero]
  ring

theorem contDiffAt_pairTaylorFn {L : Phys → ℝ} {v x : Phys} {m : ℕ}
    (h : ContDiffAt ℝ m L (v - x)) : ContDiffAt ℝ m (pairTaylorFn L v) x :=
  (h.comp x (contDiffAt_const.sub contDiffAt_id)).sub contDiffAt_const

/-- The derivatives of the pair part. -/
theorem iteratedFDeriv_pairTaylorFn {L : Phys → ℝ} {v x : Phys} {j : ℕ} (hj : j ≠ 0)
    (h : ContDiffAt ℝ j L (v - x)) :
    iteratedFDeriv ℝ j (pairTaylorFn L v) x =
      (iteratedFDeriv ℝ j L (v - x)).compContinuousLinearMap
        fun _ => ((ContinuousLinearEquiv.neg ℝ : Phys ≃L[ℝ] Phys) : Phys →L[ℝ] Phys) := by
  have hQ : ContDiffAt ℝ j (fun x => L (v - x)) x := h.comp x (contDiffAt_const.sub contDiffAt_id)
  have e0 : pairTaylorFn L v = (fun x => L (v - x)) - fun _ => L v := rfl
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

theorem norm_iteratedFDeriv_pairTaylorFn_le {L : Phys → ℝ} {v x : Phys} {j : ℕ} (hj : j ≠ 0)
    (h : ContDiffAt ℝ j L (v - x)) :
    ‖iteratedFDeriv ℝ j (pairTaylorFn L v) x‖ ≤ ‖iteratedFDeriv ℝ j L (v - x)‖ := by
  rw [iteratedFDeriv_pairTaylorFn hj h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ?_)
  exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp).trans le_rfl

theorem norm_iteratedFDeriv_pairTaylorFn_sub_le {L : Phys → ℝ} {v₁ v₂ x : Phys} {j : ℕ}
    (hj : j ≠ 0) (h₁ : ContDiffAt ℝ j L (v₁ - x)) (h₂ : ContDiffAt ℝ j L (v₂ - x)) :
    ‖iteratedFDeriv ℝ j (pairTaylorFn L v₁) x - iteratedFDeriv ℝ j (pairTaylorFn L v₂) x‖ ≤
      ‖iteratedFDeriv ℝ j L (v₁ - x) - iteratedFDeriv ℝ j L (v₂ - x)‖ := by
  rw [iteratedFDeriv_pairTaylorFn hj h₁, iteratedFDeriv_pairTaylorFn hj h₂]
  have e : (iteratedFDeriv ℝ j L (v₁ - x)).compContinuousLinearMap
        (fun _ => ((ContinuousLinearEquiv.neg ℝ : Phys ≃L[ℝ] Phys) : Phys →L[ℝ] Phys)) -
      (iteratedFDeriv ℝ j L (v₂ - x)).compContinuousLinearMap
        (fun _ => ((ContinuousLinearEquiv.neg ℝ : Phys ≃L[ℝ] Phys) : Phys →L[ℝ] Phys)) =
      (iteratedFDeriv ℝ j L (v₁ - x) - iteratedFDeriv ℝ j L (v₂ - x)).compContinuousLinearMap
        (fun _ => ((ContinuousLinearEquiv.neg ℝ : Phys ≃L[ℝ] Phys) : Phys →L[ℝ] Phys)) := by
    ext m; simp
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ?_)
  exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp).trans le_rfl

/-- The Taylor coefficients of the pair part at `0`. -/
theorem iteratedFDeriv_pairTaylorFn_zero {L : Phys → ℝ} {v : Phys} {j : ℕ} (hj : j ≠ 0)
    (h : ContDiffAt ℝ j L v) (ι : Fin j → Fin 3) :
    iteratedFDeriv ℝ j (pairTaylorFn L v) 0 (unitVecs ι) =
      (-1) ^ j * iteratedFDeriv ℝ j L v (unitVecs ι) := by
  rw [iteratedFDeriv_pairTaylorFn hj (by simpa using h), sub_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have e : (fun t => ((ContinuousLinearEquiv.neg ℝ : Phys ≃L[ℝ] Phys) : Phys →L[ℝ] Phys)
      (unitVecs ι t)) = fun t => (-1 : ℝ) • unitVecs ι t := by
    funext t; simp
  rw [e, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

end ThermalCrystals.Ground

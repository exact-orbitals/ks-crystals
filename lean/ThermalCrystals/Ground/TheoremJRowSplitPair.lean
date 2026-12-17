import ThermalCrystals.Ground.TheoremJBSourcePhysPair
import ThermalCrystals.Ground.TheoremJStatements
import ThermalCrystals.Ground.TheoremJPhysicalStatements
import ThermalCrystals.PhysicalSpectatorCoulombAssembly

/-!
# Theorem J (row splitting): the pair field limit

Let `L_n` be the lifted supercell Green functions near `v₀ = R − c`, with derivatives of orders
`1 … 4` bounded by `C_L` on `B(v₀, ρ)` uniformly in `n` (the shape of `pairLift_bounds`).

* `equicontinuousOn_of_dist_le`: a uniformly Lipschitz family is equicontinuous.
* `exists_subseq_tendsto_of_equicontinuousOn` (Arzelà–Ascoli): an equicontinuous sequence on a
  compact set with values in a compact set converges pointwise there, along a subsequence, to a
  function continuous there. Applied once to a product-valued sequence, it extracts all pair
  limits along one subsequence.
* `abs_taylor3_le`, `iteratedFDeriv_one_taylor`, `pairCoeff_taylor`: the second-order Taylor
  expansion of `E_i(y) = −DL(v₀ + y)[e_i]` with remainder `≤ C_L ‖y‖³` for `‖y‖ < ρ`.
* `ballRetract`: the radial retraction `y ↦ (r / max r ‖y‖) • y` onto `closedBall 0 r`.
* `pairField_limit`: along one subsequence, the pair field `E_i(y) = lim −DL_n(v₀ + y)[e_i]`
  (`‖y‖ ≤ L_c`, extended to `Phys` through `ballRetract`), `E₀ = lim −DL_n(v₀)[e_i]`,
  `H = lim D²L_n(v₀)[e_i, e_j]` (also as `fderiv` of `fderiv`), `T3 = lim D³L_n(v₀)` and
  `Q_i(y) = −½ Σ_{a,b} T3_{abi} y_a y_b` satisfy `PairFieldExpansion E E₀ H Q`, with the
  explicit remainder `≤ C_L ‖y‖³` on `‖y‖ ≤ L_c`, `|Q_i(y)| ≤ (9/2) C_L ‖y‖²`, `|E_i| ≤ C_L`,
  `E_i` `C_L`-Lipschitz on `‖y‖ ≤ L_c`; and the pair increment
  `w(y) = lim L_n(v₀ + y) − L_n(v₀)` is continuous with `|w(y)| ≤ C_L ‖y‖` on all of `Phys`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private isOpen_greenOffPole from ThermalCrystals.GreenLocalRepresentative

/-! ## 1. Extraction -/

/-- A family that is uniformly Lipschitz on `K` is equicontinuous on `K`. -/
theorem equicontinuousOn_of_dist_le {α β ι : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {K : Set α} (f : ι → α → β) {C : ℝ}
    (h : ∀ n, ∀ x ∈ K, ∀ y ∈ K, dist (f n x) (f n y) ≤ C * dist x y) :
    EquicontinuousOn f K := by
  refine (LipschitzOnWith.uniformEquicontinuousOn f (Real.toNNReal C) fun n =>
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_).equicontinuousOn
  exact (h n x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) dist_nonneg)

/-- **Extraction** (Arzelà–Ascoli). An equicontinuous sequence of functions on a compact set `K`
with values in a compact set `T` converges pointwise on `K`, along a subsequence, to a function
continuous on `K`. -/
theorem exists_subseq_tendsto_of_equicontinuousOn {α β : Type*} [PseudoMetricSpace α]
    [MetricSpace β] {K : Set α} (hK : IsCompact K) {T : Set β} (hT : IsCompact T)
    (f : ℕ → α → β) (heq : EquicontinuousOn f K) (hfT : ∀ n, ∀ x ∈ K, f n x ∈ T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : α → β, ContinuousOn g K ∧
      ∀ x ∈ K, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : ℕ → BoundedContinuousFunction K β := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨K.domRestrict (f n), (heq.continuousOn n).domRestrict⟩
  have hF : ∀ n (x : K), F n x = f n x := fun _ _ => rfl
  set A := range F
  have hAs : ∀ (h : BoundedContinuousFunction K β) (x : K), h ∈ A → h x ∈ T := by
    rintro h x ⟨n, rfl⟩
    rw [hF]
    exact hfT n x x.2
  have hAeq : Equicontinuous ((↑) : A → K → β) := by
    have h0 : Equicontinuous (K.domRestrict ∘ f) := (equicontinuous_restrict_iff f).mpr heq
    let u : A → ℕ := fun h => h.2.choose
    have e : ((↑) : A → K → β) = (K.domRestrict ∘ f) ∘ u := by
      funext h x
      have hh : F (u h) = h.1 := h.2.choose_spec
      simp only [Function.comp_apply]
      rw [← hh, hF]
      rfl
    rw [e]
    exact h0.comp u
  have hKA : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli T hT A hAs hAeq
  obtain ⟨F₀, -, φ, hφ, hlim⟩ := hKA.tendsto_subseq (x := F) fun n => subset_closure ⟨n, rfl⟩
  classical
  let g : α → β := fun x => if h : x ∈ K then F₀ ⟨x, h⟩ else f 0 x
  refine ⟨φ, hφ, g, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : K.domRestrict g = F₀ := by
      funext x
      exact dite_eq_left x.2
    rw [e]
    exact F₀.continuous
  · have h1 := ((BoundedContinuousFunction.lipschitz_eval_const (β := β)
      (⟨x, hx⟩ : K)).continuous.tendsto F₀).comp hlim
    have e : g x = F₀ ⟨x, hx⟩ := dite_eq_left hx
    rw [e]
    exact h1

/-! ## 2. The pair field limit -/

section PairTaylor

/-- The derivative of an iterated derivative along a line. -/
theorem hasDerivAt_iteratedFDeriv_line {L : Phys → ℝ} {k : ℕ} {x y : Phys} {t : ℝ}
    (h : ContDiffAt ℝ (k + 1 : ℕ) L (x + t • y)) (m : Fin k → Phys) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k L (x + s • y) m)
      (iteratedFDeriv ℝ (k + 1) L (x + t • y) (Matrix.vecCons y m)) t := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k L) (x + t • y) :=
    h.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hl : HasDerivAt (fun s : ℝ => x + s • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x
  have hc := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Phys) ℝ m).hasFDerivAt.comp_hasDerivAt
    t (hd.hasFDerivAt.comp_hasDerivAt t hl)
  have e : iteratedFDeriv ℝ (k + 1) L (x + t • y) (Matrix.vecCons y m) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Phys) ℝ m)
        (fderiv ℝ (iteratedFDeriv ℝ k L) (x + t • y) y) := by
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  rw [e]
  exact hc

/-- **Third-order Taylor bound on `[0, 1]`** from a bound on the third derivative. -/
theorem abs_taylor3_le {f0 f1 f2 f3 : ℝ → ℝ} {M : ℝ}
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f0 (f1 t) t)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f1 (f2 t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f2 (f3 t) t) (h3 : ∀ t ∈ Icc (0 : ℝ) 1, |f3 t| ≤ M) :
    |f0 1 - f0 0 - f1 0 - f2 0 / 2| ≤ M := by
  have hIco : ∀ t ∈ Ico (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => Ico_subset_Icc_self ht
  have hM : 0 ≤ M := (abs_nonneg _).trans (h3 0 ⟨le_rfl, zero_le_one⟩)
  have b2 : ∀ t ∈ Icc (0 : ℝ) 1, |f2 t - f2 0| ≤ M := fun t ht => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f2) (f' := f3) (C := M)
      (fun s hs => (h2 s hs).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact h3 s (hIco s hs)) t ht
    rw [Real.norm_eq_abs, sub_zero] at this
    exact this.trans (by nlinarith [ht.1, ht.2])
  have b1 : ∀ t ∈ Icc (0 : ℝ) 1, |f1 t - f1 0 - t * f2 0| ≤ M := fun t ht => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => f1 s - s * f2 0)
      (f' := fun s => f2 s - f2 0) (C := M)
      (fun s hs => by
        have h := (h1 s hs).sub ((hasDerivAt_id s).mul_const (f2 0))
        simp only [id, one_mul] at h
        exact h.hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact b2 s (hIco s hs)) t ht
    rw [Real.norm_eq_abs, sub_zero, zero_mul, sub_zero,
      show f1 t - t * f2 0 - f1 0 = f1 t - f1 0 - t * f2 0 by ring] at this
    exact this.trans (by nlinarith [ht.1, ht.2])
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => f0 s - s * f1 0 - s ^ 2 / 2 * f2 0)
    (f' := fun s => f1 s - f1 0 - s * f2 0) (C := M)
    (fun s hs => by
      have h := ((h0 s hs).sub ((hasDerivAt_id s).mul_const (f1 0))).sub
        (((hasDerivAt_pow 2 s).div_const 2).mul_const (f2 0))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp only [one_mul, Nat.cast_ofNat]
      ring)
    (fun s hs => by rw [Real.norm_eq_abs]; exact b1 s (hIco s hs)) 1 ⟨zero_le_one, le_rfl⟩
  rw [Real.norm_eq_abs, sub_zero, mul_one] at this
  convert this using 2
  ring

/-- A multilinear map applied to unit-bounded vectors. -/
theorem abs_apply_le_of_norm_le_one {j : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Phys) ℝ) {m : Fin j → Phys}
    (hm : ∀ t, ‖m t‖ ≤ 1) : |T m| ≤ ‖T‖ := by
  rw [← Real.norm_eq_abs]
  refine (T.le_opNorm m).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t _ => hm t

/-- Expansion of the first slot of a multilinear map in the coordinate basis. -/
theorem multilinear_cons_expand {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Phys) ℝ) (y : Phys)
    (m : Fin k → Phys) :
    T (Matrix.vecCons y m) =
      ∑ j : Fin 3, y j * T (Matrix.vecCons (EuclideanSpace.single j 1) m) := by
  have hy : ∑ j : Fin 3, y j • EuclideanSpace.single j (1 : ℝ) = y := by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y]
    simp
  calc T (Matrix.vecCons y m) = T.curryLeft y m := rfl
    _ = T.curryLeft (∑ j : Fin 3, y j • EuclideanSpace.single j (1 : ℝ)) m := by rw [hy]
    _ = _ := by
      rw [map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, _root_.smul_apply, smul_eq_mul]
      rfl

variable {L : Phys → ℝ} {v₀ : Phys} {ρ CL : ℝ}

/-- **Taylor expansion of `DL(v₀ + y)[e]` to second order**, with remainder bounded by the
fourth derivative. -/
theorem iteratedFDeriv_one_taylor
    (hL : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ w ∈ ball v₀ ρ,
      ContDiffAt ℝ j L w ∧ ‖iteratedFDeriv ℝ j L w‖ ≤ CL)
    {y : Phys} (hy : ‖y‖ < ρ) (e : Phys) (he : ‖e‖ ≤ 1) :
    |iteratedFDeriv ℝ 1 L (v₀ + y) ![e] - iteratedFDeriv ℝ 1 L v₀ ![e] -
      iteratedFDeriv ℝ 2 L v₀ ![y, e] - iteratedFDeriv ℝ 3 L v₀ ![y, y, e] / 2| ≤
        CL * ‖y‖ ^ 3 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, v₀ + t • y ∈ ball v₀ ρ := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < ρ := by rwa [one_mul]
  have key := abs_taylor3_le (f0 := fun t => iteratedFDeriv ℝ 1 L (v₀ + t • y) ![e])
    (f1 := fun t => iteratedFDeriv ℝ 2 L (v₀ + t • y) ![y, e])
    (f2 := fun t => iteratedFDeriv ℝ 3 L (v₀ + t • y) ![y, y, e])
    (f3 := fun t => iteratedFDeriv ℝ 4 L (v₀ + t • y) ![y, y, y, e]) (M := CL * ‖y‖ ^ 3)
    (fun t ht => hasDerivAt_iteratedFDeriv_line (k := 1)
      (hL 2 (by norm_num) (by norm_num) _ (hmem t ht)).1 _)
    (fun t ht => hasDerivAt_iteratedFDeriv_line (k := 2)
      (hL 3 (by norm_num) (by norm_num) _ (hmem t ht)).1 _)
    (fun t ht => hasDerivAt_iteratedFDeriv_line (k := 3)
      (hL 4 (by norm_num) (by norm_num) _ (hmem t ht)).1 _)
    (fun t ht => by
      have h4 := (hL 4 (by norm_num) le_rfl _ (hmem t ht)).2
      have hCL : 0 ≤ CL := (norm_nonneg _).trans h4
      have h := (iteratedFDeriv ℝ 4 L (v₀ + t • y)).le_opNorm ![y, y, y, e]
      rw [Real.norm_eq_abs] at h
      simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.prod_univ_zero, mul_one] at h
      refine h.trans ?_
      have hy0 := norm_nonneg y
      have hp : ‖y‖ * (‖y‖ * (‖y‖ * ‖e‖)) ≤ ‖y‖ ^ 3 := by
        have : ‖y‖ * (‖y‖ * (‖y‖ * ‖e‖)) = ‖y‖ ^ 3 * ‖e‖ := by ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) he
      exact mul_le_mul h4 hp (by positivity) hCL)
  simpa using key

end PairTaylor

/-- The mixed second derivative as an iterated derivative. -/
theorem fderiv_fderiv_apply_eq {L : Phys → ℝ} {x : Phys} (h : ContDiffAt ℝ 2 L x) (u v : Phys) :
    fderiv ℝ (fun z => fderiv ℝ L z v) x u = iteratedFDeriv ℝ 2 L x ![u, v] := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ L) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd : HasFDerivAt (fun z => fderiv ℝ L z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ L) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h1.hasFDerivAt
  rw [hd.fderiv, iteratedFDeriv_two_apply]
  simp

/-- **The pair coefficient to second order**, `n`-uniform remainder. With
`E(y) = −DL(v₀ + y)[e_i]`: `E(y) = −DL(v₀)[e_i] − Σ_j D²L(v₀)[e_i, e_j] y_j
− ½ Σ_{a,b} D³L(v₀)[e_a, e_b, e_i] y_a y_b + O(C_L ‖y‖³)`. -/
theorem pairCoeff_taylor {L : Phys → ℝ} {v₀ : Phys} {ρ CL : ℝ}
    (hL : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ w ∈ ball v₀ ρ,
      ContDiffAt ℝ j L w ∧ ‖iteratedFDeriv ℝ j L w‖ ≤ CL)
    {y : Phys} (hy : ‖y‖ < ρ) (i : Fin 3) :
    |pairCoeff L v₀ y 1 (fun _ => i) -
      (-iteratedFDeriv ℝ 1 L v₀ ![EuclideanSpace.single i 1] -
        ∑ j, iteratedFDeriv ℝ 2 L v₀
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] * y j +
        -(1 / 2) * ∑ a, ∑ b, iteratedFDeriv ℝ 3 L v₀
          ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single i 1] *
            y a * y b)| ≤ CL * ‖y‖ ^ 3 := by
  have hρ : 0 < ρ := (norm_nonneg y).trans_lt hy
  have hv : v₀ + y ∈ ball v₀ ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy
  have h2s : ContDiffAt ℝ 2 L v₀ := by
    exact_mod_cast (hL 2 (by norm_num) (by norm_num) v₀ (mem_ball_self hρ)).1
  have hs : ∀ u v, iteratedFDeriv ℝ 2 L v₀ ![u, v] = iteratedFDeriv ℝ 2 L v₀ ![v, u] :=
    fun u v => by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      simpa using h2s.isSymmSndFDerivAt (by simp) u v
  rw [pairCoeff_eq one_ne_zero (hL 1 le_rfl (by norm_num) _ hv).1]
  have hu : unitVecs (fun _ : Fin 1 => i) = ![EuclideanSpace.single i 1] := by
    funext t; fin_cases t; rfl
  have h2 : iteratedFDeriv ℝ 2 L v₀ ![y, EuclideanSpace.single i 1] =
      ∑ j, iteratedFDeriv ℝ 2 L v₀ ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
        y j := by
    rw [multilinear_cons_expand]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    exact congrArg (· * y j) (hs _ _)
  have h3 : iteratedFDeriv ℝ 3 L v₀ ![y, y, EuclideanSpace.single i 1] =
      ∑ a, ∑ b, iteratedFDeriv ℝ 3 L v₀
        ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single i 1] *
          y a * y b := by
    rw [multilinear_cons_expand]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := multilinear_cons_expand
      ((iteratedFDeriv ℝ 3 L v₀).curryLeft (EuclideanSpace.single a 1)) y
      ![EuclideanSpace.single i 1]
    change y a * (iteratedFDeriv ℝ 3 L v₀).curryLeft (EuclideanSpace.single a 1)
      ![y, EuclideanSpace.single i 1] = _
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change y a * (y b * iteratedFDeriv ℝ 3 L v₀
      ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single i 1]) = _
    ring
  have key := iteratedFDeriv_one_taylor hL hy (EuclideanSpace.single i 1) (by simp)
  rw [h2, h3] at key
  rw [hu, show ∀ a b c d : ℝ, (-1) ^ 1 * a - (-b - c + -(1 / 2) * d) = -(a - b - c - d / 2) by
    intros; ring, abs_neg]
  exact key

/-- The radial retraction onto `closedBall 0 r`. -/
def ballRetract (r : ℝ) (y : Phys) : Phys := (r / max r ‖y‖) • y

theorem continuous_ballRetract {r : ℝ} (hr : 0 < r) : Continuous (ballRetract r) :=
  (continuous_const.div (continuous_const.max continuous_norm) fun _ =>
    (hr.trans_le (le_max_left _ _)).ne').smul continuous_id

theorem norm_ballRetract {r : ℝ} (hr : 0 < r) (y : Phys) :
    ‖ballRetract r y‖ = r / max r ‖y‖ * ‖y‖ := by
  have hm : 0 < max r ‖y‖ := hr.trans_le (le_max_left _ _)
  rw [ballRetract, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hm)]

theorem norm_ballRetract_le {r : ℝ} (hr : 0 < r) (y : Phys) : ‖ballRetract r y‖ ≤ r := by
  have hm : 0 < max r ‖y‖ := hr.trans_le (le_max_left _ _)
  rw [norm_ballRetract hr, div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

theorem norm_ballRetract_le_norm {r : ℝ} (hr : 0 < r) (y : Phys) :
    ‖ballRetract r y‖ ≤ ‖y‖ := by
  have hm : 0 < max r ‖y‖ := hr.trans_le (le_max_left _ _)
  rw [norm_ballRetract hr]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hm).2 (le_max_left _ _))

theorem ballRetract_of_norm_le {r : ℝ} (hr : 0 < r) {y : Phys} (hy : ‖y‖ ≤ r) :
    ballRetract r y = y := by
  rw [ballRetract, max_eq_left hy, div_self hr.ne', one_smul]

/-- **The pair field limit.** From derivative bounds of orders `1 … 4` on `B(v₀, ρ)`, uniform in
`n`, along one subsequence: the pair field `E_i(y) = lim −DL_n(v₀ + y)[e_i]` on `‖y‖ ≤ L_c`
(extended continuously to `Phys` through the radial retraction), with
`E₀ = lim −DL_n(v₀)`, `H = lim D²L_n(v₀)`, `Q_i(y) = −½ lim D³L_n(v₀)[y, y, e_i]` and
`PairFieldExpansion E E₀ H Q`; and the pair increment `w(y) = lim L_n(v₀ + y) − L_n(v₀)`. -/
theorem pairField_limit {Ls : ℕ → Phys → ℝ} {v₀ : Phys} {ρ CL Lc : ℝ}
    (hL : ∀ n, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ w ∈ ball v₀ ρ,
      ContDiffAt ℝ j (Ls n) w ∧ ‖iteratedFDeriv ℝ j (Ls n) w‖ ≤ CL)
    (hLc : 0 < Lc) (hLcρ : Lc < ρ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (E : Fin 3 → Phys → ℝ) (E₀ : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ) (Q : Fin 3 → Phys → ℝ)
      (T3 : Fin 3 → Fin 3 → Fin 3 → ℝ) (w : Phys → ℝ),
      PairFieldExpansion E E₀ H Q ∧
      (∀ i y, ‖y‖ ≤ Lc →
        Tendsto (fun n => pairCoeff (Ls (φ n)) v₀ y 1 (fun _ => i)) atTop (𝓝 (E i y))) ∧
      (∀ i, Tendsto (fun n => -iteratedFDeriv ℝ 1 (Ls (φ n)) v₀ ![EuclideanSpace.single i 1])
        atTop (𝓝 (E₀ i))) ∧
      (∀ i j, Tendsto (fun n => iteratedFDeriv ℝ 2 (Ls (φ n)) v₀
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) atTop (𝓝 (H i j))) ∧
      (∀ i j, Tendsto (fun n => fderiv ℝ (fun x => fderiv ℝ (Ls (φ n)) x
        (EuclideanSpace.single j 1)) v₀ (EuclideanSpace.single i 1)) atTop (𝓝 (H i j))) ∧
      (∀ a b c, Tendsto (fun n => iteratedFDeriv ℝ 3 (Ls (φ n)) v₀
        ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single c 1])
        atTop (𝓝 (T3 a b c))) ∧
      (∀ i y, Q i y = -(1 / 2) * ∑ a, ∑ b, T3 a b i * y a * y b) ∧
      (∀ i y, ‖y‖ ≤ Lc → |E i y - (E₀ i - ∑ j, H i j * y j + Q i y)| ≤ CL * ‖y‖ ^ 3) ∧
      (∀ i y, |Q i y| ≤ 9 / 2 * CL * ‖y‖ ^ 2) ∧
      (∀ i y, |E i y| ≤ CL) ∧
      (∀ i y y', ‖y‖ ≤ Lc → ‖y'‖ ≤ Lc → |E i y - E i y'| ≤ CL * ‖y - y'‖) ∧
      (∀ y, ‖y‖ ≤ Lc →
        Tendsto (fun n => Ls (φ n) (v₀ + y) - Ls (φ n) v₀) atTop (𝓝 (w y))) ∧
      Continuous w ∧ (∀ y, |w y| ≤ CL * ‖y‖) := by
  have hρ : 0 < ρ := hLc.trans hLcρ
  have hv₀ : v₀ ∈ ball v₀ ρ := mem_ball_self hρ
  have hKρ : ∀ y ∈ closedBall (0 : Phys) Lc, ‖y‖ < ρ := fun y hy =>
    (mem_closedBall_zero_iff.1 hy).trans_lt hLcρ
  have hball : ∀ y : Phys, ‖y‖ < ρ → v₀ + y ∈ ball v₀ ρ := fun y hy => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy
  have hCL : 0 ≤ CL := (norm_nonneg _).trans (hL 0 1 le_rfl (by norm_num) v₀ hv₀).2
  have hK0 : (0 : Phys) ∈ closedBall (0 : Phys) Lc := mem_closedBall_self hLc.le
  -- scalar bounds for each `n`
  have hc1 : ∀ n i, |iteratedFDeriv ℝ 1 (Ls n) v₀ ![EuclideanSpace.single i 1]| ≤ CL :=
    fun n i => (abs_apply_le_of_norm_le_one _ fun t => by fin_cases t; simp).trans
      (hL n 1 le_rfl (by norm_num) v₀ hv₀).2
  have hc2 : ∀ n i j, |iteratedFDeriv ℝ 2 (Ls n) v₀
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ CL :=
    fun n i j => (abs_apply_le_of_norm_le_one _ fun t => by fin_cases t <;> simp).trans
      (hL n 2 (by norm_num) (by norm_num) v₀ hv₀).2
  have hc3 : ∀ n a b d, |iteratedFDeriv ℝ 3 (Ls n) v₀
      ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single d 1]| ≤ CL :=
    fun n a b d => (abs_apply_le_of_norm_le_one _ fun t => by fin_cases t <;> simp).trans
      (hL n 3 (by norm_num) (by norm_num) v₀ hv₀).2
  have hE1 : ∀ n i y, ‖y‖ < ρ → |pairCoeff (Ls n) v₀ y 1 (fun _ => i)| ≤ CL :=
    fun n i y hy => pairCoeff_le one_ne_zero (fun w hw => (hL n 1 le_rfl (by norm_num) w hw).1)
      (fun w hw => (hL n 1 le_rfl (by norm_num) w hw).2) hy _
  have hElip : ∀ n i y y', ‖y‖ < ρ → ‖y'‖ < ρ →
      |pairCoeff (Ls n) v₀ y 1 (fun _ => i) - pairCoeff (Ls n) v₀ y' 1 (fun _ => i)| ≤
        CL * ‖y - y'‖ :=
    fun n i y y' hy hy' => pairCoeff_sub_le one_ne_zero
      (fun w hw => by exact_mod_cast (hL n 2 (by norm_num) (by norm_num) w hw).1)
      (fun w hw => (hL n 2 (by norm_num) (by norm_num) w hw).2) hy hy' _
  have hLip0 : ∀ n, ∀ w ∈ ball v₀ ρ, ∀ w' ∈ ball v₀ ρ, |Ls n w - Ls n w'| ≤ CL * ‖w - w'‖ := by
    intro n w hw w' hw'
    have h := iteratedFDeriv_sub_le_of_ball (m := 0)
      (fun w hw => by exact_mod_cast (hL n 1 le_rfl (by norm_num) w hw).1)
      (fun w hw => (hL n 1 le_rfl (by norm_num) w hw).2) hw hw'
    have h' := norm_apply_unitVecs_le
      (iteratedFDeriv ℝ 0 (Ls n) w - iteratedFDeriv ℝ 0 (Ls n) w') Fin.elim0
    rw [_root_.sub_apply, iteratedFDeriv_zero_apply,
      iteratedFDeriv_zero_apply] at h'
    exact h'.trans h
  have hincr : ∀ n y, ‖y‖ < ρ → |Ls n (v₀ + y) - Ls n v₀| ≤ CL * ‖y‖ := fun n y hy => by
    have h := hLip0 n _ (hball y hy) v₀ hv₀
    rwa [add_sub_cancel_left] at h
  -- the sequence
  let c : ℕ → (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → Fin 3 → ℝ) := fun n =>
    (fun i => iteratedFDeriv ℝ 1 (Ls n) v₀ ![EuclideanSpace.single i 1],
     fun i j => iteratedFDeriv ℝ 2 (Ls n) v₀
       ![EuclideanSpace.single i 1, EuclideanSpace.single j 1],
     fun a b d => iteratedFDeriv ℝ 3 (Ls n) v₀
       ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single d 1])
  let P : ℕ → Phys → (Fin 3 → ℝ) × ℝ := fun n y =>
    (fun i => pairCoeff (Ls n) v₀ y 1 (fun _ => i), Ls n (v₀ + y) - Ls n v₀)
  let F : ℕ → Phys → ((Fin 3 → ℝ) × ℝ) ×
      ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → Fin 3 → ℝ)) :=
    fun n y => (P n y, c n)
  set B := CL * (1 + Lc) with hBdef
  have hB : 0 ≤ B := by positivity
  have hCLB : CL ≤ B := by nlinarith
  have hCLcB : CL * Lc ≤ B := by nlinarith
  have hFT : ∀ n, ∀ y ∈ closedBall (0 : Phys) Lc, F n y ∈ closedBall 0 B := by
    intro n y hy
    have hy' := mem_closedBall_zero_iff.1 hy
    rw [mem_closedBall_zero_iff]
    refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hB).2 fun i => ?_,
      ?_⟩, norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hB).2 fun i => ?_,
      norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hB).2 fun i =>
        (pi_norm_le_iff_of_nonneg hB).2 fun j => ?_, (pi_norm_le_iff_of_nonneg hB).2 fun a =>
        (pi_norm_le_iff_of_nonneg hB).2 fun b => (pi_norm_le_iff_of_nonneg hB).2 fun d => ?_⟩⟩⟩
    · rw [Real.norm_eq_abs]; exact (hE1 n i y (hKρ y hy)).trans hCLB
    · rw [Real.norm_eq_abs]
      exact (hincr n y (hKρ y hy)).trans
        ((mul_le_mul_of_nonneg_left hy' hCL).trans hCLcB)
    · rw [Real.norm_eq_abs]; exact (hc1 n i).trans hCLB
    · rw [Real.norm_eq_abs]; exact (hc2 n i j).trans hCLB
    · rw [Real.norm_eq_abs]; exact (hc3 n a b d).trans hCLB
  have hFl : ∀ n, ∀ y ∈ closedBall (0 : Phys) Lc, ∀ y' ∈ closedBall (0 : Phys) Lc,
      dist (F n y) (F n y') ≤ CL * dist y y' := by
    intro n y hy y' hy'
    rw [Prod.dist_eq, dist_self, Prod.dist_eq]
    refine max_le (max_le ((dist_pi_le_iff (by positivity)).2 fun i => ?_) ?_) (by positivity)
    · rw [Real.dist_eq, dist_eq_norm]
      exact hElip n i y y' (hKρ y hy) (hKρ y' hy')
    · rw [Real.dist_eq, dist_eq_norm, show Ls n (v₀ + y) - Ls n v₀ - (Ls n (v₀ + y') - Ls n v₀) =
        Ls n (v₀ + y) - Ls n (v₀ + y') by ring]
      have h := hLip0 n _ (hball y (hKρ y hy)) _ (hball y' (hKρ y' hy'))
      rwa [show v₀ + y - (v₀ + y') = y - y' by abel] at h
  obtain ⟨φ, hφ, g, hg, hconv⟩ := exists_subseq_tendsto_of_equicontinuousOn
    (isCompact_closedBall (0 : Phys) Lc) (isCompact_closedBall _ B) F
    (equicontinuousOn_of_dist_le F hFl) hFT
  -- the limits
  let Et : Fin 3 → Phys → ℝ := fun i y => (g y).1.1 i
  let wt : Phys → ℝ := fun y => (g y).1.2
  let A : Fin 3 → ℝ := fun i => (g 0).2.1 i
  let Hm : Fin 3 → Fin 3 → ℝ := fun i j => (g 0).2.2.1 i j
  let T3 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b d => (g 0).2.2.2 a b d
  have tE : ∀ i, ∀ y ∈ closedBall (0 : Phys) Lc,
      Tendsto (fun n => pairCoeff (Ls (φ n)) v₀ y 1 (fun _ => i)) atTop (𝓝 (Et i y)) :=
    fun i y hy => (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).tendsto
      (g y)).comp (hconv y hy)
  have tw : ∀ y ∈ closedBall (0 : Phys) Lc,
      Tendsto (fun n => Ls (φ n) (v₀ + y) - Ls (φ n) v₀) atTop (𝓝 (wt y)) :=
    fun y hy => ((continuous_snd.comp continuous_fst).tendsto (g y)).comp (hconv y hy)
  have tA : ∀ i, Tendsto (fun n => iteratedFDeriv ℝ 1 (Ls (φ n)) v₀
      ![EuclideanSpace.single i 1]) atTop (𝓝 (A i)) :=
    fun i => (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).tendsto
      (g 0)).comp (hconv 0 hK0)
  have tH : ∀ i j, Tendsto (fun n => iteratedFDeriv ℝ 2 (Ls (φ n)) v₀
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) atTop (𝓝 (Hm i j)) :=
    fun i j => by
      have hp : Continuous fun x : ((Fin 3 → ℝ) × ℝ) ×
          ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → Fin 3 → ℝ)) => x.2.2.1 i j := by
        fun_prop
      exact (hp.tendsto (g 0)).comp (hconv 0 hK0)
  have tT : ∀ a b d, Tendsto (fun n => iteratedFDeriv ℝ 3 (Ls (φ n)) v₀
      ![EuclideanSpace.single a 1, EuclideanSpace.single b 1, EuclideanSpace.single d 1])
      atTop (𝓝 (T3 a b d)) :=
    fun a b d => by
      have hp : Continuous fun x : ((Fin 3 → ℝ) × ℝ) ×
          ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → Fin 3 → ℝ)) =>
            x.2.2.2 a b d := by
        fun_prop
      exact (hp.tendsto (g 0)).comp (hconv 0 hK0)
  have h2s : ∀ n, ContDiffAt ℝ 2 (Ls n) v₀ := fun n => by
    exact_mod_cast (hL n 2 (by norm_num) (by norm_num) v₀ hv₀).1
  have hsymm : ∀ i j, Hm i j = Hm j i := fun i j => by
    refine tendsto_nhds_unique (tH i j) ((tH j i).congr fun n => ?_)
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simpa using ((h2s (φ n)).isSymmSndFDerivAt (by simp) _ _).symm
  let Q : Fin 3 → Phys → ℝ := fun i y => -(1 / 2) * ∑ a, ∑ b, T3 a b i * y a * y b
  -- limits of the bounds on the closed ball
  have hEt_b : ∀ i, ∀ y ∈ closedBall (0 : Phys) Lc, |Et i y| ≤ CL := fun i y hy =>
    le_of_tendsto' (tE i y hy).abs fun n => hE1 _ i y (hKρ y hy)
  have hEt_l : ∀ i, ∀ y ∈ closedBall (0 : Phys) Lc, ∀ y' ∈ closedBall (0 : Phys) Lc,
      |Et i y - Et i y'| ≤ CL * ‖y - y'‖ := fun i y hy y' hy' =>
    le_of_tendsto' ((tE i y hy).sub (tE i y' hy')).abs fun n =>
      hElip _ i y y' (hKρ y hy) (hKρ y' hy')
  have hwt : ∀ y ∈ closedBall (0 : Phys) Lc, |wt y| ≤ CL * ‖y‖ := fun y hy =>
    le_of_tendsto' (tw y hy).abs fun n => hincr _ y (hKρ y hy)
  have hT3 : ∀ a b d, |T3 a b d| ≤ CL := fun a b d =>
    le_of_tendsto' (tT a b d).abs fun n => hc3 _ a b d
  have hrem : ∀ i, ∀ y ∈ closedBall (0 : Phys) Lc,
      |Et i y - (-A i - ∑ j, Hm i j * y j + Q i y)| ≤ CL * ‖y‖ ^ 3 := fun i y hy => by
    have h1 := tendsto_finsetSum Finset.univ fun j _ => (tH i j).mul_const (y j)
    have h2 := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ
      fun b _ => ((tT a b i).mul_const (y a)).mul_const (y b)
    have h := ((tE i y hy).sub (((tA i).neg.sub h1).add (h2.const_mul (-(1 / 2))))).abs
    exact le_of_tendsto' h fun n => pairCoeff_taylor (hL (φ n)) (hKρ y hy) i
  -- the extension through the retraction
  set r := ballRetract Lc
  have hr : Continuous r := continuous_ballRetract hLc
  have hrK : ∀ y, r y ∈ closedBall (0 : Phys) Lc := fun y =>
    mem_closedBall_zero_iff.2 (norm_ballRetract_le hLc y)
  have hrid : ∀ y : Phys, ‖y‖ ≤ Lc → r y = y := fun y hy => ballRetract_of_norm_le hLc hy
  let E : Fin 3 → Phys → ℝ := fun i y => Et i (r y)
  let w : Phys → ℝ := fun y => wt (r y)
  have hEeq : ∀ i y, ‖y‖ ≤ Lc → E i y = Et i y := fun i y hy => by
    simp only [E]; rw [hrid y hy]
  have hya : ∀ (y : Phys) a, |y a| ≤ ‖y‖ := fun y a => by
    have := PiLp.norm_apply_le y a
    rwa [Real.norm_eq_abs] at this
  have hQb : ∀ i y, |Q i y| ≤ 9 / 2 * CL * ‖y‖ ^ 2 := by
    intro i y
    have ht : ∀ a b, |T3 a b i * y a * y b| ≤ CL * ‖y‖ ^ 2 := fun a b => by
      rw [abs_mul, abs_mul, sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (hT3 a b i) (hya y a) (abs_nonneg _) hCL) (hya y b)
        (abs_nonneg _) (by positivity)
    calc |Q i y| = 1 / 2 * |∑ a, ∑ b, T3 a b i * y a * y b| := by
          simp only [Q]; rw [abs_mul]; norm_num
      _ ≤ 1 / 2 * ∑ _a : Fin 3, ∑ _b : Fin 3, CL * ‖y‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun b _ => ht a b))) (by norm_num)
      _ = 9 / 2 * CL * ‖y‖ ^ 2 := by simp; ring
  refine ⟨φ, hφ, E, fun i => -A i, Hm, Q, T3, w, ⟨fun i => ?_, hsymm, fun i y => ?_,
    ⟨9 / 2 * CL, hQb⟩, fun i => ?_⟩, fun i y hy => ?_, fun i => (tA i).neg, tH,
    fun i j => (tH i j).congr fun n => (fderiv_fderiv_apply_eq (h2s (φ n)) _ _).symm, tT,
    fun i y => rfl, fun i y hy => ?_, hQb, fun i y => hEt_b i _ (hrK y),
    fun i y y' hy hy' => ?_, fun y hy => ?_, ?_, fun y => ?_⟩
  · exact (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).comp_continuousOn
      hg).comp_continuous hr hrK
  · simp only [Q, PiLp.neg_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · refine Asymptotics.IsBigO.of_bound CL ?_
    filter_upwards [closedBall_mem_nhds (0 : Phys) hLc] with y hy
    have hy' := mem_closedBall_zero_iff.1 hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_ofNat, abs_of_nonneg (pow_nonneg (norm_nonneg y) 3),
      hEeq i y hy']
    exact hrem i y hy
  · rw [hEeq i y hy]
    exact tE i y (mem_closedBall_zero_iff.2 hy)
  · rw [hEeq i y hy]
    exact hrem i y (mem_closedBall_zero_iff.2 hy)
  · rw [hEeq i y hy, hEeq i y' hy']
    exact hEt_l i y (mem_closedBall_zero_iff.2 hy) y' (mem_closedBall_zero_iff.2 hy')
  · show Tendsto _ atTop (𝓝 (wt (r y)))
    rw [hrid y hy]
    exact tw y (mem_closedBall_zero_iff.2 hy)
  · exact ((continuous_snd.comp continuous_fst).comp_continuousOn hg).comp_continuous hr hrK
  · exact (hwt _ (hrK y)).trans (mul_le_mul_of_nonneg_left (norm_ballRetract_le_norm hLc y) hCL)

end ThermalCrystals.Ground

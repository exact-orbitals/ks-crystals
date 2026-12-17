import ThermalCrystals.Ground.SolenoidalFlowBasic

/-!
# Differentiability of a flow in the initial point

Second part of the general ODE layer. For the flow `φ` of a field `v` in the class
`FlowField v K K₂` on a real Banach space `E`:

* `IsFlowOf.exists_variational`: the variational equation `Y' = Dv(φ t x) ∘ Y`, `Y 0 = id` has a
  global solution.
* `IsFlowOf.hasFDerivAt_of_variational`: that solution is the derivative of `φ t` at `x`. The
  proof compares `φ t (x + h) - φ t x` with `Y t h` by Grönwall's inequality; the defect is
  bounded by the first-order Taylor remainder of `v`, which is quadratic in `h`.
* `IsFlowOf.differentiable`, `IsFlowOf.hasDerivAt_fderiv`, `IsFlowOf.fderiv_zero`: `φ t` is
  differentiable and `t ↦ D(φ t)(x)` solves the variational equation with value `id` at `0`.
* `IsFlowOf.norm_fderiv_sub_id_le`, `IsFlowOf.norm_fderiv_le`: `‖D(φ t) - id‖ ≤ exp (K |t|) - 1`
  and `‖D(φ t)‖ ≤ exp (K |t|)`.
* `IsFlowOf.norm_fderiv_sub_le`: `D(φ t)` is Lipschitz in the base point with constant
  `K₂ |t| exp (3 K |t|)`.
* `IsFlowOf.continuous_fderiv_uncurry`, `IsFlowOf.contDiff_one`: joint continuity of the
  derivative and `C¹` regularity of each `φ t`.
* `IsFlowOf.fderiv_add_apply`: chain rule along the group law.
* `IsFlowOf.fderiv_add_of_periodic`, `IsFlowOf.fderiv_of_eventually_eq_zero`: the derivative is
  invariant under translations that leave `v` invariant, and is the identity where `v` vanishes
  on a neighbourhood.

Estimates are proved for nonnegative times first; negative times follow from the reversed flow
`IsFlowOf.neg` of the reversed field `FlowField.neg`.
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace ThermalCrystals.Ground

/-! ## Grönwall estimates in the form used below -/

section Gronwall

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Forward-time Grönwall comparison of an approximate solution `f` and an exact solution `g`
of `z' = w t z` with the same initial value, when `w t` is `K`-Lipschitz for every `t`. -/
private lemma norm_sub_le_gronwallBound {w : ℝ → G → G} {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ t x y, ‖w t x - w t y‖ ≤ K * ‖x - y‖) {f g f' : ℝ → G} {ε T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hfb : ∀ t ∈ Ico 0 T, ‖f' t - w t (f t)‖ ≤ ε)
    (hg : ∀ t, HasDerivAt g (w t (g t)) t) (h0 : f 0 = g 0) :
    ‖f T - g T‖ ≤ gronwallBound 0 K ε T := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have h := dist_le_of_approx_trajectories_ODE (v := w) (K := K.toNNReal) (f := f) (g := g)
    (f' := f') (g' := fun t => w t (g t)) (a := 0) (b := T) (εf := ε) (εg := 0) (δ := 0)
    (fun t => LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
      exact hw t x y)
    hcf.continuousOn (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => by rw [dist_eq_norm]; exact hfb t ht)
    hcg.continuousOn (fun t _ => (hg t).hasDerivWithinAt)
    (fun t _ => by rw [dist_self])
    (by rw [h0, dist_self]) T ⟨hT, le_rfl⟩
  rwa [dist_eq_norm, Real.coe_toNNReal K hK, add_zero, sub_zero] at h

private lemma gronwallBound_zero_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (T : ℝ) :
    gronwallBound 0 K ε T ≤ ε * (T * Real.exp (K * T)) := by
  rcases hK.eq_or_lt with rfl | hK'
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK'.ne']
    have h1 : Real.exp (K * T) - 1 ≤ K * T * Real.exp (K * T) := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * T)))
        (Real.exp_pos (K * T)).le
      have he : Real.exp (-(K * T)) * Real.exp (K * T) = 1 := by
        rw [← Real.exp_add]
        simp
      rw [he] at h
      linarith
    have h2 : ε / K * (Real.exp (K * T) - 1) ≤ ε / K * (K * T * Real.exp (K * T)) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hε hK'.le)
    calc 0 * Real.exp (K * T) + ε / K * (Real.exp (K * T) - 1)
        ≤ ε / K * (K * T * Real.exp (K * T)) := by simpa using h2
      _ = ε * (T * Real.exp (K * T)) := by field_simp

private lemma gronwallBound_zero_self (K T : ℝ) :
    gronwallBound 0 K K T = Real.exp (K * T) - 1 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK, div_self hK]
    ring

end Gronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E} {K K₂ : ℝ}
  {φ : ℝ → E → E}

/-- A quadratic bound on the first-order remainder gives the derivative. -/
private lemma hasFDerivAt_of_sq_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} {C : ℝ}
    (h : ∀ y, ‖f (x + y) - f x - f' y‖ ≤ C * ‖y‖ ^ 2) : HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun y => f (x + y) - f x - f' y) =O[𝓝 0] fun y : E => ‖y‖ ^ 2 :=
    Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun y => by
      rw [norm_pow, norm_norm]
      exact h y)
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

private lemma norm_comp_sub_comp_le (hv : FlowField v K K₂) (p : E) (Y Z : E →L[ℝ] E) :
    ‖(fderiv ℝ v p).comp Y - (fderiv ℝ v p).comp Z‖ ≤ K * ‖Y - Z‖ := by
  rw [← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hv.fderiv_le p) (norm_nonneg _))

namespace IsFlowOf

/-! ## The variational equation and differentiability -/

/-- The variational equation along the orbit of `x` has a global solution starting at the
identity. -/
theorem exists_variational [CompleteSpace E] (hφ : IsFlowOf v φ) (hv : FlowField v K K₂)
    (x : E) :
    ∃ Y : ℝ → E →L[ℝ] E, Y 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t, HasDerivAt Y ((fderiv ℝ v (φ t x)).comp (Y t)) t := by
  refine exists_forall_hasDerivAt_of_lipschitzWith (F := E →L[ℝ] E)
    (f := fun t Y => (fderiv ℝ v (φ t x)).comp Y) (K := K.toNNReal) (fun t => ?_) (fun Y => ?_)
    0 _
  · refine LipschitzWith.of_dist_le_mul fun Y Z => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hv.nonneg]
    exact norm_comp_sub_comp_le hv _ Y Z
  · exact (hv.continuous_fderiv.comp (hφ.continuous_curve x)).clm_comp continuous_const

private lemma hasFDerivAt_of_variational_of_nonneg (hφ : IsFlowOf v φ) (hv : FlowField v K K₂)
    (x : E) {Y : ℝ → E →L[ℝ] E} (hY0 : Y 0 = ContinuousLinearMap.id ℝ E)
    (hY : ∀ t, HasDerivAt Y ((fderiv ℝ v (φ t x)).comp (Y t)) t) {T : ℝ} (hT : 0 ≤ T) :
    HasFDerivAt (φ T) (Y T) x := by
  have hK := hv.nonneg
  have hK₂ := hv.nonneg₂
  refine hasFDerivAt_of_sq_bound
    (C := K₂ * Real.exp (K * T) ^ 2 * (T * Real.exp (K * T))) fun h => ?_
  have hw : ∀ (t : ℝ) (y z : E),
      ‖fderiv ℝ v (φ t x) y - fderiv ℝ v (φ t x) z‖ ≤ K * ‖y - z‖ := by
    intro t y z
    rw [← map_sub]
    exact ((fderiv ℝ v (φ t x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hv.fderiv_le _) (norm_nonneg _))
  have hfb : ∀ t ∈ Ico 0 T, ‖v (φ t (x + h)) - v (φ t x) -
      fderiv ℝ v (φ t x) (φ t (x + h) - φ t x)‖ ≤ K₂ * Real.exp (K * T) ^ 2 * ‖h‖ ^ 2 := by
    intro t ht
    refine (hv.norm_sub_sub_fderiv_le (φ t x) (φ t (x + h))).trans ?_
    have h1 : ‖φ t (x + h) - φ t x‖ ≤ Real.exp (K * T) * ‖h‖ := by
      refine (hφ.norm_sub_le hv t (x + h) x).trans ?_
      rw [abs_of_nonneg ht.1, add_sub_cancel_left]
      have := ht.2.le
      gcongr
    calc K₂ * ‖φ t (x + h) - φ t x‖ ^ 2 ≤ K₂ * (Real.exp (K * T) * ‖h‖) ^ 2 := by gcongr
      _ = K₂ * Real.exp (K * T) ^ 2 * ‖h‖ ^ 2 := by ring
  have hg : ∀ t, HasDerivAt (fun t => Y t h) (fderiv ℝ v (φ t x) (Y t h)) t := by
    intro t
    simpa using (hY t).clm_apply (hasDerivAt_const t h)
  have hbound := norm_sub_le_gronwallBound (w := fun t z => fderiv ℝ v (φ t x) z) hK hw
    (f := fun t => φ t (x + h) - φ t x) (f' := fun t => v (φ t (x + h)) - v (φ t x))
    (g := fun t => Y t h) hT
    (fun t => (hφ.hasDerivAt t (x + h)).sub (hφ.hasDerivAt t x)) hfb hg
    (by simp [hφ.zero, hY0])
  exact hbound.trans ((gronwallBound_zero_le hK (by positivity) T).trans
    (le_of_eq (by ring)))

/-- **The solution of the variational equation is the derivative of the flow.** -/
theorem hasFDerivAt_of_variational (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (x : E)
    {Y : ℝ → E →L[ℝ] E} (hY0 : Y 0 = ContinuousLinearMap.id ℝ E)
    (hY : ∀ t, HasDerivAt Y ((fderiv ℝ v (φ t x)).comp (Y t)) t) (t : ℝ) :
    HasFDerivAt (φ t) (Y t) x := by
  rcases le_total 0 t with ht | ht
  · exact hφ.hasFDerivAt_of_variational_of_nonneg hv x hY0 hY ht
  · have hZ : ∀ s, HasDerivAt (fun s => Y (-s))
        ((fderiv ℝ (fun x => -v x) (φ (-s) x)).comp (Y (-s))) s := by
      intro s
      have h := (hY (-s)).scomp s (hasDerivAt_neg s)
      rw [fderiv_fun_neg]
      simpa [Function.comp_def] using h
    have h := hφ.neg.hasFDerivAt_of_variational_of_nonneg hv.neg x (Y := fun s => Y (-s))
      (by simpa using hY0) hZ (T := -t) (by linarith)
    simpa using h

/-- The derivative of the flow is invariant under every translation that leaves the field
invariant. -/
theorem fderiv_add_of_periodic (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {τ : E}
    (hτ : ∀ y, v (y + τ) = v y) (t : ℝ) (x : E) :
    fderiv ℝ (φ t) (x + τ) = fderiv ℝ (φ t) x := by
  have h : (fun y => φ t (y + τ)) = fun y => φ t y + τ :=
    funext fun y => hφ.apply_add_of_periodic hv hτ t y
  rw [← fderiv_comp_add_right (f := φ t) τ, h, fderiv_add_const]

/-- Where the field vanishes on a neighbourhood, the derivative of the flow is the identity. -/
theorem fderiv_of_eventually_eq_zero (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) {x : E}
    (hx : ∀ᶠ y in 𝓝 x, v y = 0) (t : ℝ) :
    fderiv ℝ (φ t) x = ContinuousLinearMap.id ℝ E := by
  have h : φ t =ᶠ[𝓝 x] id := hx.mono fun y hy => hφ.apply_of_eq_zero hv hy t
  rw [h.fderiv_eq]
  exact fderiv_id

variable [CompleteSpace E]

/-- **Differentiability of the flow in the initial point.** -/
theorem differentiable (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) :
    Differentiable ℝ (φ t) := fun x => by
  obtain ⟨Y, hY0, hY⟩ := hφ.exists_variational hv x
  exact (hφ.hasFDerivAt_of_variational hv x hY0 hY t).differentiableAt

/-- The time-`t` map has its `fderiv` as derivative at every point. -/
theorem hasFDerivAt (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : E) :
    HasFDerivAt (φ t) (fderiv ℝ (φ t) x) x :=
  (hφ.differentiable hv t x).hasFDerivAt

omit [CompleteSpace E] in
/-- The derivative of the time-zero map is the identity. -/
theorem fderiv_zero (hφ : IsFlowOf v φ) (x : E) :
    fderiv ℝ (φ 0) x = ContinuousLinearMap.id ℝ E := by
  have h : φ 0 = id := funext hφ.zero
  rw [h]
  exact fderiv_id

/-- **Variational equation.** The derivative of the flow in the initial point solves
`Y' = Dv(φ t x) ∘ Y`. -/
theorem hasDerivAt_fderiv (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : E) :
    HasDerivAt (fun s => fderiv ℝ (φ s) x)
      ((fderiv ℝ v (φ t x)).comp (fderiv ℝ (φ t) x)) t := by
  obtain ⟨Y, hY0, hY⟩ := hφ.exists_variational hv x
  have hYe : ∀ s, fderiv ℝ (φ s) x = Y s := fun s =>
    (hφ.hasFDerivAt_of_variational hv x hY0 hY s).fderiv
  simp only [hYe]
  exact hY t

/-- Chain rule along the group law. -/
theorem fderiv_add_apply (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (s t : ℝ) (x : E) :
    fderiv ℝ (φ (s + t)) x = (fderiv ℝ (φ s) (φ t x)).comp (fderiv ℝ (φ t) x) := by
  have h : φ (s + t) = φ s ∘ φ t := funext fun y => hφ.add_apply hv s t y
  rw [h]
  exact fderiv_comp x (hφ.differentiable hv s _) (hφ.differentiable hv t x)

/-! ## Bounds on the derivative -/

private lemma norm_fderiv_sub_id_le_of_nonneg (hφ : IsFlowOf v φ) (hv : FlowField v K K₂)
    {T : ℝ} (hT : 0 ≤ T) (x : E) :
    ‖fderiv ℝ (φ T) x - ContinuousLinearMap.id ℝ E‖ ≤ Real.exp (K * T) - 1 := by
  have h := norm_sub_le_gronwallBound (G := E →L[ℝ] E)
    (w := fun t Z => (fderiv ℝ v (φ t x)).comp Z) hv.nonneg
    (fun t Y Z => norm_comp_sub_comp_le hv _ Y Z)
    (f := fun _ => ContinuousLinearMap.id ℝ E) (f' := fun _ => 0)
    (g := fun t => fderiv ℝ (φ t) x) (ε := K) hT
    (fun t => hasDerivAt_const t _)
    (fun t _ => by simpa using hv.fderiv_le (φ t x))
    (fun t => hφ.hasDerivAt_fderiv hv t x) (by rw [hφ.fderiv_zero])
  rw [gronwallBound_zero_self, norm_sub_rev] at h
  exact h

/-- **The derivative of the flow is close to the identity.** -/
theorem norm_fderiv_sub_id_le (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : E) :
    ‖fderiv ℝ (φ t) x - ContinuousLinearMap.id ℝ E‖ ≤ Real.exp (K * |t|) - 1 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hφ.norm_fderiv_sub_id_le_of_nonneg hv ht x
  · have h := hφ.neg.norm_fderiv_sub_id_le_of_nonneg hv.neg (T := -t) (by linarith) x
    rw [abs_of_nonpos ht]
    simpa using h

/-- Bound on the derivative of the flow. -/
theorem norm_fderiv_le (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x : E) :
    ‖fderiv ℝ (φ t) x‖ ≤ Real.exp (K * |t|) := by
  have h := hφ.norm_fderiv_sub_id_le hv t x
  calc ‖fderiv ℝ (φ t) x‖
      = ‖(fderiv ℝ (φ t) x - ContinuousLinearMap.id ℝ E) + ContinuousLinearMap.id ℝ E‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖fderiv ℝ (φ t) x - ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E‖ :=
        norm_add_le _ _
    _ ≤ (Real.exp (K * |t|) - 1) + 1 := add_le_add h ContinuousLinearMap.norm_id_le
    _ = Real.exp (K * |t|) := by ring

private lemma norm_fderiv_sub_le_of_nonneg (hφ : IsFlowOf v φ) (hv : FlowField v K K₂)
    {T : ℝ} (hT : 0 ≤ T) (x y : E) :
    ‖fderiv ℝ (φ T) x - fderiv ℝ (φ T) y‖ ≤ K₂ * T * Real.exp (3 * K * T) * ‖x - y‖ := by
  have hK := hv.nonneg
  have hK₂ := hv.nonneg₂
  have hb : ∀ t ∈ Ico 0 T, ‖(fderiv ℝ v (φ t x)).comp (fderiv ℝ (φ t) x) -
      (fderiv ℝ v (φ t y)).comp (fderiv ℝ (φ t) x)‖ ≤
        K₂ * Real.exp (K * T) ^ 2 * ‖x - y‖ := by
    intro t ht
    have htT := ht.2.le
    rw [← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖fderiv ℝ v (φ t x) - fderiv ℝ v (φ t y)‖ ≤
        K₂ * (Real.exp (K * T) * ‖x - y‖) := by
      refine (hv.norm_fderiv_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hK₂)
      refine (hφ.norm_sub_le hv t x y).trans ?_
      rw [abs_of_nonneg ht.1]
      gcongr
    have h2 : ‖fderiv ℝ (φ t) x‖ ≤ Real.exp (K * T) := by
      refine (hφ.norm_fderiv_le hv t x).trans ?_
      rw [abs_of_nonneg ht.1]
      gcongr
    calc ‖fderiv ℝ v (φ t x) - fderiv ℝ v (φ t y)‖ * ‖fderiv ℝ (φ t) x‖
        ≤ K₂ * (Real.exp (K * T) * ‖x - y‖) * Real.exp (K * T) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = K₂ * Real.exp (K * T) ^ 2 * ‖x - y‖ := by ring
  have h := norm_sub_le_gronwallBound (G := E →L[ℝ] E)
    (w := fun t Z => (fderiv ℝ v (φ t y)).comp Z) hK
    (fun t Y Z => norm_comp_sub_comp_le hv _ Y Z)
    (f := fun t => fderiv ℝ (φ t) x)
    (f' := fun t => (fderiv ℝ v (φ t x)).comp (fderiv ℝ (φ t) x))
    (g := fun t => fderiv ℝ (φ t) y) hT
    (fun t => hφ.hasDerivAt_fderiv hv t x) hb (fun t => hφ.hasDerivAt_fderiv hv t y)
    (by rw [hφ.fderiv_zero, hφ.fderiv_zero])
  refine h.trans ((gronwallBound_zero_le hK (by positivity) T).trans (le_of_eq ?_))
  have he : Real.exp (3 * K * T) = Real.exp (K * T) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  ring

/-- **The derivative of the flow is Lipschitz in the base point.** -/
theorem norm_fderiv_sub_le (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) (x y : E) :
    ‖fderiv ℝ (φ t) x - fderiv ℝ (φ t) y‖ ≤
      K₂ * |t| * Real.exp (3 * K * |t|) * ‖x - y‖ := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hφ.norm_fderiv_sub_le_of_nonneg hv ht x y
  · have h := hφ.neg.norm_fderiv_sub_le_of_nonneg hv.neg (T := -t) (by linarith) x y
    rw [abs_of_nonpos ht]
    simpa using h

/-! ## Continuity of the derivative -/

/-- **Joint continuity of the derivative** of the flow in time and base point. -/
theorem continuous_fderiv_uncurry (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) :
    Continuous fun p : ℝ × E => fderiv ℝ (φ p.1) p.2 := by
  have hK := hv.nonneg
  have hK₂ := hv.nonneg₂
  refine continuous_uncurry_of_lipschitzWith (g := fun t x => fderiv ℝ (φ t) x)
    (fun x => continuous_iff_continuousAt.mpr fun t =>
      (hφ.hasDerivAt_fderiv hv t x).continuousAt)
    fun T => ⟨(K₂ * |T| * Real.exp (3 * K * |T|)).toNNReal, fun t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _
    (mul_nonneg (mul_nonneg hK₂ (abs_nonneg T)) (Real.exp_pos _).le)]
  refine (hφ.norm_fderiv_sub_le hv t x y).trans ?_
  have ht' : |t| ≤ |T| := ht.trans (le_abs_self T)
  gcongr

/-- The derivative of `φ t` is continuous in the base point. -/
theorem continuous_fderiv (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) :
    Continuous (fderiv ℝ (φ t)) :=
  (hφ.continuous_fderiv_uncurry hv).comp (continuous_const.prodMk continuous_id)

/-- **Each time-`t` map of the flow is `C¹`.** -/
theorem contDiff_one (hφ : IsFlowOf v φ) (hv : FlowField v K K₂) (t : ℝ) :
    ContDiff ℝ 1 (φ t) :=
  contDiff_one_iff_fderiv.mpr ⟨hφ.differentiable hv t, hφ.continuous_fderiv hv t⟩

end IsFlowOf

end ThermalCrystals.Ground

import ThermalCrystals.Ground.TransportObjects

/-!
# Moving-smear Piola comparison: definitions, transport derivative, pointwise current bound

Euclidean core of the moving-smear comparison, first part. Everything here lives on
`Phys`; the lattice does not appear.

* `piolaPush φ τ F`: the Piola push `(Dφ_τ F) ∘ φ_τ⁻¹` of a vector field by a flow map.
* `movingCurrent η v z`: the moving-smear current `j(x) = ∑ η(x - z_i) (v(z_i) - v(x))`.
* `smearCorrection η v φ t z`: the correction field `p = ∫₀ᵗ Piola_{φ_{t-s}} j_s ds`.
* `ballCount z x r`: the number of points `z i` in the closed ball of radius `r` about `x`.
* `isFlowOf_transport_hasDerivAt` (D2): the path `σ ↦ φ_{t-σ}(φ_σ y + u)` has velocity
  `Dφ_{t-s}(v(φ_s y) - v(φ_s y + u))` at `σ = s`.
* `piola_test` (D3): `∫ D(Ψ ∘ φ_τ) F = ∫ DΨ (Piola_τ F)` for every field `F`.
* `movingCurrent_bound` (D6): `‖j(x)‖ ≤ K a B N_a(x)`, and `j = 0` at distance `R + a` from the
  centre of the flow ball.

Supporting lemmas used by the later files: `movingSmear_fderiv_comp`, `continuous_movingCurrent`,
`continuous_piolaPush`, `piolaPush_continuous`, `norm_piolaPush_le`,
`continuous_piolaPush_movingCurrent`, `movingCurrent_eq_zero`, `piolaPush_movingCurrent_eq_zero`,
`movingSmear_integrable_prod`, and basic facts about `ballCount`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff Interval

namespace ThermalCrystals.Ground

namespace Transport

section MovingSmear

variable {n : ℕ}

/-! ## Definitions -/

/-- Piola push of a vector field by the time-`τ` map of a volume-preserving flow:
`(Dφ_τ F) ∘ φ_τ⁻¹`. -/
def piolaPush (φ : ℝ → Phys → Phys) (τ : ℝ) (F : Phys → Phys) (y : Phys) : Phys :=
  fderiv ℝ (φ τ) (φ (-τ) y) (F (φ (-τ) y))

/-- The moving-smear current of bumps centred at `z i`:
`j(x) = ∑ η(x - z_i) (v(z_i) - v(x))`. -/
def movingCurrent (η : Phys → ℝ) (v : Phys → Phys) (z : Fin n → Phys) (x : Phys) : Phys :=
  ∑ i, η (x - z i) • (v (z i) - v x)

/-- The correction field `p = ∫₀ᵗ Piola_{φ_{t-s}} j_s ds` for initial centres `z`. -/
def smearCorrection (η : Phys → ℝ) (v : Phys → Phys) (φ : ℝ → Phys → Phys) (t : ℝ)
    (z : Fin n → Phys) (y : Phys) : Phys :=
  ∫ s in (0 : ℝ)..t, piolaPush φ (t - s) (movingCurrent η v fun i => φ s (z i)) y

/-- Number of the points `z i` in the closed Euclidean ball of radius `r` about `x`. -/
def ballCount (z : Fin n → Phys) (x : Phys) (r : ℝ) : ℝ :=
  ∑ i, (closedBall x r).indicator (fun _ => (1 : ℝ)) (z i)

/-! ## Counting points in balls -/

/-- The count of the points in the ball about `x` is the number of balls about the points that
contain `x`. -/
theorem ballCount_eq_sum_indicator (z : Fin n → Phys) (x : Phys) (r : ℝ) :
    ballCount z x r = ∑ i, (closedBall (z i) r).indicator (fun _ => (1 : ℝ)) x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : z i ∈ closedBall x r
  · rw [indicator_of_mem hi, indicator_of_mem (mem_closedBall_comm.mp hi)]
  · rw [indicator_of_notMem hi, indicator_of_notMem fun h' => hi (mem_closedBall_comm.mp h')]

/-- The count is nonnegative. -/
theorem ballCount_nonneg (z : Fin n → Phys) (x : Phys) (r : ℝ) : 0 ≤ ballCount z x r :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

/-- A ball contains at most all `n` points. -/
theorem ballCount_le_card (z : Fin n → Phys) (x : Phys) (r : ℝ) : ballCount z x r ≤ n := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (closedBall x r).indicator (fun _ => (1 : ℝ)) (z i) ≤ 1 := fun i _ =>
    indicator_le_self' (fun _ _ => zero_le_one) _
  simpa [ballCount] using Finset.sum_le_sum h

/-- The count is a measurable function of the centre of the ball. -/
theorem measurable_ballCount (z : Fin n → Phys) (r : ℝ) :
    Measurable fun x => ballCount z x r := by
  simp only [ballCount_eq_sum_indicator]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_closedBall

/-! ## Continuity and support of the Piola push and of the current -/

variable {v : Phys → Phys} {φ : ℝ → Phys → Phys} {K K₂ : ℝ}

/-- Chain rule for a differentiable function composed with a flow map. -/
theorem movingSmear_fderiv_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hv : FlowField v K K₂) (hφ : IsFlowOf v φ) {Ψ : Phys → G} (hΨ : Differentiable ℝ Ψ)
    (τ : ℝ) (x w : Phys) :
    fderiv ℝ (fun x => Ψ (φ τ x)) x w = fderiv ℝ Ψ (φ τ x) (fderiv ℝ (φ τ) x w) := by
  have h : fderiv ℝ (fun x => Ψ (φ τ x)) x = (fderiv ℝ Ψ (φ τ x)).comp (fderiv ℝ (φ τ) x) :=
    ((hΨ (φ τ x)).hasFDerivAt.comp x (hφ.hasFDerivAt hv τ x)).fderiv
  rw [h]
  rfl

/-- The moving-smear current is continuous in the centres and the point together. -/
theorem continuous_movingCurrent {X : Type*} [TopologicalSpace X] {η : Phys → ℝ}
    (hη : Continuous η) (hv : Continuous v) {ζ : X → Fin n → Phys}
    (hζ : ∀ i, Continuous fun p => ζ p i) {g : X → Phys} (hg : Continuous g) :
    Continuous fun p => movingCurrent η v (ζ p) (g p) :=
  continuous_finsetSum _ fun i _ =>
    (hη.comp (hg.sub (hζ i))).smul ((hv.comp (hζ i)).sub (hv.comp hg))

/-- The Piola push is continuous in the time, the field and the point together. -/
theorem continuous_piolaPush {X : Type*} [TopologicalSpace X] (hv : FlowField v K K₂)
    (hφ : IsFlowOf v φ) {τ : X → ℝ} (hτ : Continuous τ) {F : X → Phys → Phys}
    (hF : Continuous (Function.uncurry F)) {g : X → Phys} (hg : Continuous g) :
    Continuous fun p => piolaPush φ (τ p) (F p) (g p) := by
  have hw : Continuous fun p => φ (-τ p) (g p) :=
    (hφ.continuous_uncurry hv).comp (hτ.neg.prodMk hg)
  have hA : Continuous fun p => fderiv ℝ (φ (τ p)) (φ (-τ p) (g p)) :=
    (hφ.continuous_fderiv_uncurry hv).comp (hτ.prodMk hw)
  have hB : Continuous fun p => F p (φ (-τ p) (g p)) := hF.comp (continuous_id.prodMk hw)
  exact hA.clm_apply hB

/-- The Piola push of a continuous field by a flow map is continuous. -/
theorem piolaPush_continuous (hv : FlowField v K K₂) (hφ : IsFlowOf v φ) (τ : ℝ)
    {F : Phys → Phys} (hF : Continuous F) : Continuous (piolaPush φ τ F) :=
  continuous_piolaPush (X := Phys) hv hφ (τ := fun _ => τ) (F := fun _ => F) continuous_const
    (hF.comp continuous_snd) continuous_id

/-- Pointwise bound of the Piola push by the field at the preimage point. -/
theorem norm_piolaPush_le (hv : FlowField v K K₂) (hφ : IsFlowOf v φ) (τ : ℝ) (F : Phys → Phys)
    (y : Phys) : ‖piolaPush φ τ F y‖ ≤ Real.exp (K * |τ|) * ‖F (φ (-τ) y)‖ :=
  ((fderiv ℝ (φ τ) (φ (-τ) y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hφ.norm_fderiv_le hv τ _) (norm_nonneg _))

/-- The Piola push of the moving-smear current of the transported centres is jointly continuous
in the time `s` and the point. This is the integrand of `smearCorrection`. -/
theorem continuous_piolaPush_movingCurrent {η : Phys → ℝ} (hη : Continuous η)
    (hv : FlowField v K K₂) (hφ : IsFlowOf v φ) (t : ℝ) (z : Fin n → Phys) :
    Continuous fun p : ℝ × Phys =>
      piolaPush φ (t - p.1) (movingCurrent η v fun i => φ p.1 (z i)) p.2 := by
  refine continuous_piolaPush hv hφ (τ := fun p : ℝ × Phys => t - p.1)
    (F := fun p : ℝ × Phys => movingCurrent η v fun i => φ p.1 (z i))
    (continuous_const.sub continuous_fst) ?_ continuous_snd
  exact continuous_movingCurrent (X := (ℝ × Phys) × Phys) hη hv.contDiff.continuous
    (ζ := fun q i => φ q.1.1 (z i))
    (fun i => (hφ.continuous_curve (z i)).comp (continuous_fst.comp continuous_fst))
    continuous_snd

/-- A jointly continuous function of time and space that vanishes outside a fixed closed ball in
the space variable is integrable on every bounded time interval times all of space. -/
theorem movingSmear_integrable_prod {G : Type*} [NormedAddCommGroup G]
    {f : ℝ → Phys → G} (hf : Continuous (Function.uncurry f)) {c : Phys} {ρ : ℝ}
    (hsupp : ∀ s y, y ∉ closedBall c ρ → f s y = 0) (a b : ℝ) :
    Integrable (Function.uncurry f) ((volume.restrict (Ι a b)).prod volume) := by
  have h1 : IntegrableOn (Function.uncurry f) (uIcc a b ×ˢ closedBall c ρ)
      ((volume : Measure ℝ).prod (volume : Measure Phys)) :=
    hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod (isCompact_closedBall c ρ))
  have h2 : IntegrableOn (Function.uncurry f) (Ι a b ×ˢ closedBall c ρ)
      ((volume : Measure ℝ).prod (volume : Measure Phys)) :=
    h1.mono_set (prod_mono uIoc_subset_uIcc subset_rfl)
  have h3 : ((volume : Measure ℝ).prod (volume : Measure Phys)).restrict
        (Ι a b ×ˢ closedBall c ρ) =
      (((volume : Measure ℝ).restrict (Ι a b)).prod (volume : Measure Phys)).restrict
        (univ ×ˢ closedBall c ρ) := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, h3] at h2
  refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).mp h2
  refine ⟨mem_univ _, ?_⟩
  by_contra hp2
  exact hp (hsupp p.1 p.2 hp2)

/-! ## D1 and D2: the flow transports its field; the transport derivative -/

/-- The displacement `x ↦ φ τ x - x` of a flow map is Lipschitz with constant
`exp (K |τ|) - 1`. -/
private lemma norm_flow_sub_sub_le (hv : FlowField v K K₂) (hφ : IsFlowOf v φ) (τ : ℝ)
    (x y : Phys) :
    ‖(φ τ x - x) - (φ τ y - y)‖ ≤ (Real.exp (K * |τ|) - 1) * ‖x - y‖ := by
  have hd : ∀ w : Phys, HasFDerivAt (fun w => φ τ w - w)
      (fderiv ℝ (φ τ) w - ContinuousLinearMap.id ℝ Phys) w := fun w =>
    (hφ.hasFDerivAt hv τ w).sub (hasFDerivAt_id w)
  exact (convex_univ : Convex ℝ (univ : Set Phys)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ => (hd w).hasFDerivWithinAt) (fun w _ => hφ.norm_fderiv_sub_id_le hv τ w)
    (mem_univ y) (mem_univ x)

/-- **(D2) The transport derivative behind the continuity equation.** For a bump point
`φ_s y + u` carried rigidly with its centre, the path `σ ↦ φ_{t-σ}(φ_σ y + u)` has velocity
`Dφ_{t-s} (v(φ_s y) - v(φ_s y + u))` at `σ = s`. The proof writes the path as `φ_{t-s}` applied
to `σ ↦ φ_{s-σ}(φ_σ y + u)` and differentiates the inner path at `σ = s`: the space step is
controlled by the Lipschitz constant `exp (K |s - σ|) - 1` of the displacement of `φ_{s-σ}`, the
time step is the flow equation. No joint differentiability is used. -/
theorem isFlowOf_transport_hasDerivAt (hv : FlowField v K K₂) (hφ : IsFlowOf v φ) (t s : ℝ)
    (y u : Phys) :
    HasDerivAt (fun σ => φ (t - σ) (φ σ y + u))
      (fderiv ℝ (φ (t - s)) (φ s y + u) (v (φ s y) - v (φ s y + u))) s := by
  obtain ⟨z, hz⟩ : ∃ z : Phys, z = φ s y + u := ⟨_, rfl⟩
  rw [← hz]
  have hγ : HasDerivAt (fun σ => φ σ y + u) (v (φ s y)) s := (hφ.hasDerivAt s y).add_const u
  have hβ : HasDerivAt (fun σ => φ (s - σ) z - z) (-v z) s := by
    have h := (hφ.hasDerivAt (s - s) z).comp_const_sub s s
    rw [sub_self, hφ.zero] at h
    exact h.sub_const z
  have hα : HasDerivAt
      (fun σ => (φ (s - σ) (φ σ y + u) - (φ σ y + u)) - (φ (s - σ) z - z)) 0 s := by
    rw [hasDerivAt_iff_isLittleO]
    have h1 : (fun σ : ℝ => Real.exp (K * |s - σ|) - 1) =o[𝓝 s] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      have hc : Continuous fun σ : ℝ => Real.exp (K * |s - σ|) - 1 := by fun_prop
      have h := hc.tendsto s
      simpa using h
    have h2 : (fun σ => ‖(φ σ y + u) - z‖) =O[𝓝 s] fun σ => σ - s := by
      have h := hγ.isBigO_sub
      rw [← hz] at h
      exact h.norm_left
    have h3 := h1.mul_isBigO h2
    refine (Asymptotics.IsBigO.of_norm_le fun σ => ?_).trans_isLittleO (by simpa using h3)
    have h0 : (φ (s - s) (φ s y + u) - (φ s y + u)) - (φ (s - s) z - z) = 0 := by
      rw [sub_self, hφ.zero, hφ.zero, sub_self, sub_self, sub_zero]
    rw [h0, smul_zero, sub_zero, sub_zero]
    exact norm_flow_sub_sub_le hv hφ (s - σ) (φ σ y + u) z
  have hG : HasDerivAt (fun σ => φ (s - σ) (φ σ y + u)) (v (φ s y) - v z) s := by
    have h := (hα.add hβ).add hγ
    have e : (fun σ => φ (s - σ) (φ σ y + u)) = fun σ =>
        ((φ (s - σ) (φ σ y + u) - (φ σ y + u)) - (φ (s - σ) z - z)) + (φ (s - σ) z - z) +
          (φ σ y + u) := by
      funext σ
      abel
    rw [e]
    convert h using 1
    abel
  have hcomp : (fun σ => φ (t - σ) (φ σ y + u)) =
      φ (t - s) ∘ fun σ => φ (s - σ) (φ σ y + u) := by
    funext σ
    have e : t - σ = (t - s) + (s - σ) := by ring
    rw [Function.comp_apply, e, hφ.add_apply hv]
  rw [hcomp]
  exact (hφ.hasFDerivAt hv (t - s) z).comp_hasDerivAt_of_eq s hG (by simp [hφ.zero, hz])

/-! ## D3: the Piola test identity -/

variable {c : Phys} {R V : ℝ}

/-- **(D3) Piola test identity.** Change of variables and the chain rule; it holds for every
field `F` because the flow map is a volume-preserving homeomorphism. -/
theorem piola_test (h : LocalFlow c R V K K₂ v φ) {Ψ : Phys → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (τ : ℝ)
    (F : Phys → Phys) :
    ∫ x, fderiv ℝ (fun x => Ψ (φ τ x)) x (F x) = ∫ y, fderiv ℝ Ψ y (piolaPush φ τ F y) := by
  have hmp := h.isFlow.measurePreserving h.isField h.traceFree τ
  have hme := h.isFlow.measurableEmbedding h.isField τ
  rw [← hmp.integral_comp hme fun y => fderiv ℝ Ψ y (piolaPush φ τ F y)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [piolaPush, h.isFlow.neg_apply h.isField]
  exact movingSmear_fderiv_comp h.isField h.isFlow hΨ.differentiable_one τ x (F x)

/-! ## D6: pointwise bound and support of the current -/

variable {a : ℝ} {η : Phys → ℝ}

/-- A smear profile vanishes at distance at least `a` from the origin. -/
theorem smearProfile_eq_zero_of_le (hη : GreenSmear a η) {x : Phys} (hx : a ≤ ‖x‖) : η x = 0 := by
  by_contra hne
  have h := hη.support_ball (Function.mem_support.mpr hne)
  rw [mem_ball_zero_iff] at h
  exact absurd hx (not_le.mpr h)

/-- The moving-smear current vanishes at distance at least `R + a` from the centre of the flow
ball: there the field vanishes, and so it does at every centre within `a`. -/
theorem movingCurrent_eq_zero (hη : GreenSmear a η) (h : LocalFlow c R V K K₂ v φ)
    (z : Fin n → Phys) {x : Phys} (hx : R + a ≤ ‖x - c‖) : movingCurrent η v z x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : ‖x - z i‖ < a
  · have hvx : v x = 0 := h.support x (by linarith [hη.radius_pos])
    have hvz : v (z i) = 0 := by
      refine h.support _ ?_
      have h1 : ‖x - c‖ ≤ ‖x - z i‖ + ‖z i - c‖ := norm_sub_le_norm_sub_add_norm_sub x (z i) c
      linarith
    rw [hvx, hvz, sub_zero, smul_zero]
  · rw [smearProfile_eq_zero_of_le hη (not_lt.mp hi), zero_smul]

/-- The Piola push of the moving-smear current vanishes at distance at least `R + a` from the
centre of the flow ball. -/
theorem piolaPush_movingCurrent_eq_zero (hη : GreenSmear a η) (h : LocalFlow c R V K K₂ v φ)
    (τ : ℝ) (z : Fin n → Phys) {y : Phys} (hy : R + a ≤ ‖y - c‖) :
    piolaPush φ τ (movingCurrent η v z) y = 0 := by
  have hvy : v y = 0 := h.support y (by linarith [hη.radius_pos])
  rw [piolaPush, h.isFlow.apply_of_eq_zero h.isField hvy, movingCurrent_eq_zero hη h z hy,
    map_zero]

/-- **(D6) Pointwise current bound and support.** Each bump contributes at most
`sup η · ‖Dv‖ · a`, and only bumps within `a` of `x` contribute. The current vanishes at
distance `R + a` from the centre of the flow ball. -/
theorem movingCurrent_bound {B : ℝ} (hη : GreenSmear a η) (hB : ∀ x, η x ≤ B)
    (h : LocalFlow c R V K K₂ v φ) (z : Fin n → Phys) (x : Phys) :
    ‖movingCurrent η v z x‖ ≤ K * a * B * ballCount z x a ∧
      (R + a ≤ ‖x - c‖ → movingCurrent η v z x = 0) := by
  refine ⟨?_, fun hx => movingCurrent_eq_zero hη h z hx⟩
  have hB0 : 0 ≤ B := (hη.nonneg 0).trans (hB 0)
  have hK : 0 ≤ K := h.isField.nonneg
  have ha : 0 ≤ a := hη.radius_pos.le
  have hterm : ∀ i, ‖η (x - z i) • (v (z i) - v x)‖ ≤
      K * a * B * (closedBall x a).indicator (fun _ => (1 : ℝ)) (z i) := by
    intro i
    by_cases hi : ‖x - z i‖ < a
    · have hmem : z i ∈ closedBall x a := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hi.le
      have h1 : ‖v (z i) - v x‖ ≤ K * a := by
        refine (h.isField.norm_sub_le (z i) x).trans (mul_le_mul_of_nonneg_left ?_ hK)
        rw [norm_sub_rev]
        exact hi.le
      rw [indicator_of_mem hmem, mul_one, norm_smul, Real.norm_of_nonneg (hη.nonneg _)]
      calc η (x - z i) * ‖v (z i) - v x‖ ≤ B * (K * a) :=
            mul_le_mul (hB _) h1 (norm_nonneg _) hB0
        _ = K * a * B := by ring
    · rw [smearProfile_eq_zero_of_le hη (not_lt.mp hi), zero_smul, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hK ha) hB0)
        (indicator_nonneg (fun _ _ => zero_le_one) _)
  calc ‖movingCurrent η v z x‖ ≤ ∑ i, ‖η (x - z i) • (v (z i) - v x)‖ := norm_sum_le _ _
    _ ≤ ∑ i, K * a * B * (closedBall x a).indicator (fun _ => (1 : ℝ)) (z i) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = K * a * B * ballCount z x a := by rw [ballCount, Finset.mul_sum]

end MovingSmear

end Transport

end ThermalCrystals.Ground

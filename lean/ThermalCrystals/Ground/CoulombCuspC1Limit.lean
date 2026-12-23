module

public import ThermalCrystals.Ground.SobolevTraceTaylor

/-!
# Limits of functions that are bounded in `C^{1,1/2}`

A form of the Arzelà–Ascoli theorem on a ball in `ℝ³`, for uniformly bounded, uniformly ½-Hölder
maps into a proper normed space: a diagonal sequence converges on a countable dense subset of the
ball, by equicontinuity on the whole ball, and uniformly because finitely many small balls cover
it. If the maps are the derivatives of functions that converge pointwise, then the limit is
differentiable, and its derivative obeys the same bounds.
-/

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory Topology
open scoped ContDiff Topology

namespace ThermalCrystals.Ground.CuspC1Limit

/-- Uniformly bounded, uniformly ½-Hölder maps on a ball have a uniformly convergent subsequence,
and the limit obeys the same bounds. -/
theorem holder_subseq {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {R M : ℝ}
    (D : ℕ → Phys → E)
    (hb : ∀ n, ∀ x ∈ ball (0 : Phys) R, ‖D n x‖ ≤ M)
    (hh : ∀ n, ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
      ‖D n x - D n y‖ ≤ M * Real.sqrt ‖x - y‖) :
    ∃ (φ : ℕ → ℕ) (Dg : Phys → E), StrictMono φ ∧
      (∀ x ∈ ball (0 : Phys) R, Tendsto (fun k => D (φ k) x) atTop (𝓝 (Dg x))) ∧
      (∀ x ∈ ball (0 : Phys) R, ‖Dg x‖ ≤ M) ∧
      (∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
        ‖Dg x - Dg y‖ ≤ M * Real.sqrt ‖x - y‖) ∧
      TendstoUniformlyOn (fun k => D (φ k)) Dg atTop (ball (0 : Phys) R) := by
  set U := ball (0 : Phys) R with hU
  have hM : 0 ≤ M ∨ U = ∅ := by
    by_cases hne : U.Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact Or.inl ((norm_nonneg _).trans (hb 0 x hx))
    · exact Or.inr (not_nonempty_iff_eq_empty.1 hne)
  rcases hM with hM | hUe
  swap
  · refine ⟨id, fun _ => 0, strictMono_id, ?_, ?_, ?_, ?_⟩ <;> simp [hUe, tendstoUniformlyOn_empty]
  -- a countable dense subset of the ball
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense U
  have : Countable Q := hQc.to_subtype
  -- extraction at the points of `Q`
  let S : Set (Q → E) := Set.pi univ fun _ => closedBall (0 : E) M
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem : ∀ n, (fun q : Q => D n (q : U)) ∈ S := fun n q _ => by
    rw [mem_closedBall_zero_iff]
    exact hb n _ (q : U).2
  obtain ⟨a, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hmem
  have hq : ∀ q : Q, Tendsto (fun k => D (φ k) (q : U)) atTop (𝓝 (a q)) := fun q =>
    tendsto_pi_nhds.1 hlim q
  -- approximation by points of `Q`
  have happrox : ∀ x ∈ U, ∀ ε > (0 : ℝ), ∃ q : Q, ∀ n, ‖D n x - D n (q : U)‖ < ε := by
    intro x hx ε hε
    set δ := (ε / (2 * (M + 1))) ^ 2 with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨q, hqQ, hqd⟩ := hQd.exists_dist_lt ⟨x, hx⟩ hδ0
    refine ⟨⟨q, hqQ⟩, fun n => ?_⟩
    have h1 := hh n x hx (q : U) (q : U).2
    have h2 : ‖x - (q : U)‖ < δ := by
      rw [← dist_eq_norm]
      simpa [Subtype.dist_eq, dist_comm] using hqd
    have h3 : Real.sqrt ‖x - (q : U)‖ ≤ ε / (2 * (M + 1)) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact h2.le
    calc ‖D n x - D n (q : U)‖ ≤ M * Real.sqrt ‖x - (q : U)‖ := h1
      _ ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left h3 hM
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  -- Cauchy at every point of the ball
  have hcauchy : ∀ x ∈ U, CauchySeq (fun k => D (φ k) x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨q, hqx⟩ := happrox x hx (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hq q).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have h1 := hqx (φ k)
    have h2 := hqx (φ l)
    have h3 := hN k hk l hl
    rw [dist_eq_norm] at h3 ⊢
    calc ‖D (φ k) x - D (φ l) x‖ ≤ ‖D (φ k) x - D (φ k) (q : U)‖ +
          ‖D (φ k) (q : U) - D (φ l) (q : U)‖ + ‖D (φ l) (q : U) - D (φ l) x‖ := by
          have := norm_add₃_le (a := D (φ k) x - D (φ k) (q : U))
            (b := D (φ k) (q : U) - D (φ l) (q : U)) (c := D (φ l) (q : U) - D (φ l) x)
          convert this using 2
          abel
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [norm_sub_rev (D (φ l) _) (D (φ l) x)]
          linarith
      _ = ε := by ring
  let Dg : Phys → E := fun x => limUnder atTop (fun k => D (φ k) x)
  have hDg : ∀ x ∈ U, Tendsto (fun k => D (φ k) x) atTop (𝓝 (Dg x)) := fun x hx =>
    (hcauchy x hx).tendsto_limUnder
  have hDgb : ∀ x ∈ U, ‖Dg x‖ ≤ M := fun x hx =>
    le_of_tendsto ((hDg x hx).norm) (Eventually.of_forall fun k => hb (φ k) x hx)
  have hDgh : ∀ x ∈ U, ∀ y ∈ U, ‖Dg x - Dg y‖ ≤ M * Real.sqrt ‖x - y‖ := fun x hx y hy =>
    le_of_tendsto (((hDg x hx).sub (hDg y hy)).norm)
      (Eventually.of_forall fun k => hh (φ k) x hx y hy)
  refine ⟨φ, Dg, hφ, hDg, hDgb, hDgh, ?_⟩
  -- uniform convergence from a finite net
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ := (ε / (4 * (M + 1))) ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have htb : TotallyBounded U :=
    (isCompact_closedBall (0 : Phys) R).totallyBounded.subset ball_subset_closedBall
  obtain ⟨t, htU, htf, htc⟩ := Metric.finite_approx_of_totallyBounded htb δ hδ0
  have hev : ∀ᶠ k in atTop, ∀ y ∈ t, ‖D (φ k) y - Dg y‖ < ε / 4 := by
    rw [eventually_all_finite htf]
    intro y hy
    have := Metric.tendsto_atTop.1 ((hDg y (htU hy))) (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := this
    filter_upwards [eventually_ge_atTop N] with k hk
    have := hN k hk
    rwa [dist_eq_norm] at this
  filter_upwards [hev] with k hk x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htc hx)
  have hxy' : ‖x - y‖ < δ := by
    rw [← dist_eq_norm]
    exact mem_ball.1 hxy
  have h3 : Real.sqrt ‖x - y‖ ≤ ε / (4 * (M + 1)) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hxy'.le
  have hMs : M * Real.sqrt ‖x - y‖ ≤ ε / 4 := by
    calc M * Real.sqrt ‖x - y‖ ≤ M * (ε / (4 * (M + 1))) := mul_le_mul_of_nonneg_left h3 hM
      _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have e1 := hh (φ k) x hx y (htU hy)
  have e2 := hDgh x hx y (htU hy)
  have e3 := hk y hy
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖D (φ k) x - Dg x‖ ≤ ‖D (φ k) x - D (φ k) y‖ + ‖D (φ k) y - Dg y‖ + ‖Dg y - Dg x‖ := by
        have := norm_add₃_le (a := D (φ k) x - D (φ k) y) (b := D (φ k) y - Dg y)
          (c := Dg y - Dg x)
        convert this using 2
        abel
    _ < ε := by
        rw [norm_sub_rev (Dg y) (Dg x)]
        linarith

end ThermalCrystals.Ground.CuspC1Limit

namespace ThermalCrystals.Ground

open ThermalCrystals.Ground.CuspC1Limit in
/-- If functions with derivatives that are bounded by `M` and ½-Hölder with constant `M` converge
pointwise on a ball, then the limit is differentiable there and its derivative has the same
bounds. -/
theorem hasFDerivAt_limit_of_holder :
  ∀ {R M : ℝ} (f : ℕ → Phys → ℂ) (D : ℕ → Phys → Phys →L[ℝ] ℂ) (g : Phys → ℂ),
      (∀ n, ∀ x ∈ ball (0 : Phys) R, HasFDerivAt (f n) (D n x) x) →
      (∀ n, ∀ x ∈ ball (0 : Phys) R, ‖D n x‖ ≤ M) →
      (∀ n, ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
        ‖D n x - D n y‖ ≤ M * Real.sqrt ‖x - y‖) →
      (∀ x ∈ ball (0 : Phys) R, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      ∃ Dg : Phys → Phys →L[ℝ] ℂ,
        (∀ x ∈ ball (0 : Phys) R, HasFDerivAt g (Dg x) x) ∧
        (∀ x ∈ ball (0 : Phys) R, ‖Dg x‖ ≤ M) ∧
        (∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
          ‖Dg x - Dg y‖ ≤ M * Real.sqrt ‖x - y‖) := by
  intro R M f D g hf hb hh hfg
  obtain ⟨φ, Dg, hφ, -, hDgb, hDgh, hunif⟩ := holder_subseq D hb hh
  refine ⟨Dg, fun x hx => ?_, hDgb, hDgh⟩
  exact hasFDerivAt_of_tendstoUniformlyOn (f := fun k => f (φ k)) (f' := fun k => D (φ k))
    isOpen_ball hunif (fun n y hy => hf (φ n) y hy)
    (fun y hy => (hfg y hy).comp hφ.tendsto_atTop) hx

end ThermalCrystals.Ground

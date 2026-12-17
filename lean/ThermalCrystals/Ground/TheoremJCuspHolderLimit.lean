import ThermalCrystals.Ground.TheoremJCuspSourceLeafStatements

/-! # Proof of the generic Hölder limit leaf

Arzelà–Ascoli for uniformly bounded, uniformly ½-Hölder sequences on a ball in `ℝ³`. A diagonal
extraction over a countable dense subset of the ball (by compactness of a product of closed discs)
is extended to the whole ball by equicontinuity, and the bound and the Hölder modulus pass to the
pointwise limit. This is the scalar version of `CuspC1Limit.holder_subseq`.
-/

noncomputable section
open Set Metric Filter MeasureTheory Topology
open scoped ContDiff Topology

namespace ThermalCrystals.Ground.CuspHolderLimit

theorem holder_subseq_complex {R M : ℝ} (D : ℕ → Phys → ℂ)
    (hb : ∀ n, ∀ x ∈ ball (0 : Phys) R, ‖D n x‖ ≤ M)
    (hh : ∀ n, ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
      ‖D n x - D n y‖ ≤ M * Real.sqrt ‖x - y‖) :
    ∃ (φ : ℕ → ℕ) (Dg : Phys → ℂ), StrictMono φ ∧
      (∀ x ∈ ball (0 : Phys) R, Tendsto (fun k => D (φ k) x) atTop (𝓝 (Dg x))) ∧
      (∀ x ∈ ball (0 : Phys) R, ‖Dg x‖ ≤ M) ∧
      (∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
        ‖Dg x - Dg y‖ ≤ M * Real.sqrt ‖x - y‖) := by
  set U := ball (0 : Phys) R with hU
  have hM : 0 ≤ M ∨ U = ∅ := by
    by_cases hne : U.Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact Or.inl ((norm_nonneg _).trans (hb 0 x hx))
    · exact Or.inr (not_nonempty_iff_eq_empty.1 hne)
  rcases hM with hM | hUe
  swap
  · refine ⟨id, fun _ => 0, strictMono_id, ?_, ?_, ?_⟩ <;> simp [hUe]
  -- a countable dense subset of the ball
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense U
  have : Countable Q := hQc.to_subtype
  -- extraction at the points of `Q`
  let S : Set (Q → ℂ) := Set.pi univ fun _ => closedBall (0 : ℂ) M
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
  let Dg : Phys → ℂ := fun x => limUnder atTop (fun k => D (φ k) x)
  have hDg : ∀ x ∈ U, Tendsto (fun k => D (φ k) x) atTop (𝓝 (Dg x)) := fun x hx =>
    (hcauchy x hx).tendsto_limUnder
  have hDgb : ∀ x ∈ U, ‖Dg x‖ ≤ M := fun x hx =>
    le_of_tendsto ((hDg x hx).norm) (Eventually.of_forall fun k => hb (φ k) x hx)
  have hDgh : ∀ x ∈ U, ∀ y ∈ U, ‖Dg x - Dg y‖ ≤ M * Real.sqrt ‖x - y‖ := fun x hx y hy =>
    le_of_tendsto (((hDg x hx).sub (hDg y hy)).norm)
      (Eventually.of_forall fun k => hh (φ k) x hx y hy)
  exact ⟨φ, Dg, hφ, hDg, hDgb, hDgh⟩

end ThermalCrystals.Ground.CuspHolderLimit

namespace ThermalCrystals.Ground

/-- Arzelà–Ascoli for uniformly bounded, uniformly ½-Hölder sequences on a ball. -/
theorem theoremJ_cusp_holderLimit_holds : theoremJ_cusp_holderLimit_statement := by
  intro R M f hb hh
  obtain ⟨φ, g, hφ, hg, hgb, hgh⟩ := CuspHolderLimit.holder_subseq_complex f hb hh
  exact ⟨φ, hφ, g, hg, hgb, hgh⟩

end ThermalCrystals.Ground

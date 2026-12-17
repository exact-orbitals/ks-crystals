import ThermalCrystals.Ground.TwoHoleLiftBase

/-!
# The cell-level 2B claim and its reduction to small `ε`

`twoHole_conormal_tail_2B_statement` allows `0 < ε < 1/2`. The generic angular energy
estimate (`angular_energy_of_masked_equation`) needs `ε < 1/4`. This file splits the
statement into a quantifier prefix (`TwoHoleTailBody`) and the per-cell claim
(`TwoHoleTailCell`), both definitionally equal to the corresponding parts of the
statement, and proves that the body at a smaller `ε'` on charts of radius at most one
gives the body at `ε`. Hence it suffices to prove 2B for `ε < 1/4` with `r_chart ≤ 1`
(`twoHole_conormal_tail_2B_of_small`).
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal ComplexConjugate InnerProductSpace Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-- Per-cell claim of 2B for fixed chart data. -/
def TwoHoleTailCell {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) (Z ζ : ℝ) (m₀ j₀ : ℕ)
    (q_max ε δ r_chart s_chart r_obs : ℝ) (η : NeutralSmear) (ρ C_shift C : ℝ)
    (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3) : Prop :=
  let S := Λ.supercell l hl
  let K := ColumnSpace' S (M.q * l ^ 3 - 2)
  have hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
  ∃ (g : GreenLocalRepresentative S E.cell.green)
    (Q : E.NormingExteriorForm hN' g (cellPoint S c) (cellPoint S R)
      ((δ / 2) / (l : ℝ)) C_shift),
    -- (T1) and (T2): weighted y-jets of conormal words on the angular tail E_k h
    (∀ (k : ℕ), k ≤ m₀ + 1 →
      ∀ (i : ℕ), i ≤ 4 →
      ∀ (p_exp q_exp : ℝ), 0 ≤ p_exp → p_exp ≤ 2 → 0 ≤ q_exp → q_exp ≤ q_max →
        let a_k := ColumnEngine.angularExponent k ε
        let J_i := E.twoHoleDepthSmoothMask c R δ i
        let W := E.twoHoleWeightMul η c R Z ζ (r_obs + ρ) p_exp q_exp
        ∃ (u_K : List ColumnEngine.ConormalGenerator → List (Fin 3) → Phys × Phys → K)
          (u_Q : List ColumnEngine.ConormalGenerator → List (Fin 3) →
            Phys × Phys → Q.Carrier),
          (∀ᵐ z ∂(volume : Measure (Phys × Phys)),
            z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
              u_K [] [] z = J_i (W (E.twoHoleGaugedAngularTail hN c R ζ k z))) ∧
          (∀ σ wy, σ.length ≤ j₀ → wy.length ≤ 2 →
            (∀ᵐ z ∂(volume : Measure (Phys × Phys)),
              z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                Q.evaluation (u_Q σ wy z) = u_K σ wy z)) ∧
          (∀ wy, wy.length ≤ 2 →
            HasConormalWordChain r_chart s_chart (fun σ => u_K σ wy) j₀) ∧
          (∀ σ, σ.length ≤ j₀ →
            ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r_chart),
              IsHilbertSobolevJetOn (ball (0 : Phys) s_chart) 2 (fun wy y => u_K σ wy (x, y))) ∧
          -- (T1) = (13_beta) weighted integral bound
          (∀ wy, wy.length ≤ 2 →
            let U_chart : Set (Phys × Phys) := ball 0 r_chart ×ˢ ball 0 s_chart
            IntegrableOn
              (fun z : Phys × Phys =>
                ‖z.1‖ ^ (-2 * a_k - 2) * ‖u_K [] wy z‖ ^ 2 +
                  ‖z.1‖ ^ (-2 * a_k) * ‖u_Q [] wy z‖ ^ 2)
              U_chart volume ∧
            (∫ z in U_chart,
              (‖z.1‖ ^ (-2 * a_k - 2) * ‖u_K [] wy z‖ ^ 2 +
                ‖z.1‖ ^ (-2 * a_k) * ‖u_Q [] wy z‖ ^ 2)) ≤ C ^ 2) ∧
          -- (T2) = (29) normalized shell conormal bounds
          (∀ σ wy, σ.length ≤ j₀ → wy.length ≤ 2 →
            ∀ t : ℝ, 0 < t → t ≤ r_chart / 2 →
              let A_t : Set (Phys × Phys) :=
                {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t} ×ˢ ball 0 s_chart
              MemLp (u_K σ wy) 2 (volume.restrict A_t) ∧
              MemLp (u_Q σ wy) 2 (volume.restrict A_t) ∧
              t ^ (-(3 : ℝ)) *
                  (∫ z in A_t, (‖u_K σ wy z‖ ^ 2 + t ^ 2 * ‖u_Q σ wy z‖ ^ 2)) ≤
                (C * t ^ ((k : ℝ) - ε)) ^ 2)) ∧
    -- (T3) = (C3) high-degree sphere norm in L^2(S^2; H_y^2(K))
    (let J₀ := E.twoHoleDepthSmoothMask c R δ 0
     ∃ J_tail : Phys → List (Fin 3) → Phys → K,
       (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r_chart),
         (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s_chart),
           J_tail x [] y = J₀ (E.twoHoleAngularTail hN c R (m₀ + 1) (x, y))) ∧
         IsHilbertSobolevJetOn (ball (0 : Phys) s_chart) 2 (J_tail x)) ∧
       (∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 (r_chart / 2)),
         Integrable
           (fun s_dir : sphere (0 : Phys) 1 =>
             localJetNormSq (ball (0 : Phys) s_chart)
               (J_tail (r • (s_dir : Phys))) 2)
           sphMeasure ∧
         ∫ s_dir,
             localJetNormSq (ball (0 : Phys) s_chart)
               (J_tail (r • (s_dir : Phys))) 2
             ∂sphMeasure ≤
           (C * r ^ ((m₀ : ℝ) + 1 - ε)) ^ 2))

/-- Quantifier prefix of 2B at fixed motif, centres, radii and exponents. -/
def TwoHoleTailBody {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (p_R : (_ : M.Site) × (Fin 3 → ℤ)) (r₀ s₀ : ℝ) (m₀ j₀ : ℕ) (q_max ε : ℝ) : Prop :=
  let R := crystalNucleus M p_R
  let Z := centreCharge M c
  let ζ : ℝ := M.charge p_R.1
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ r_chart : ℝ, 0 < r_chart ∧ r_chart ≤ r₀ ∧
    ∃ s_chart : ℝ, 0 < s_chart ∧ s_chart ≤ s₀ ∧
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r_obs : ℝ, 0 < r_obs ∧
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
      ∃ C_shift : ℝ, 0 ≤ C_shift ∧
      ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
          (hN : 2 ≤ M.q * l ^ 3),
          TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ r_chart s_chart r_obs η ρ C_shift C l hl E hN

/-- The 2B statement is the prefix `TwoHoleTailBody` under the chart hypotheses. -/
theorem twoHole_conormal_tail_2B_statement_iff :
    twoHole_conormal_tail_2B_statement ↔
      ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
        (r₀ s₀ : ℝ), TwoHoleCentreData M c p_R r₀ s₀ →
        ∀ (m₀ j₀ : ℕ) (q_max ε : ℝ), 0 ≤ q_max → 0 < ε → ε < 1 / 2 →
          TwoHoleTailBody M c p_R r₀ s₀ m₀ j₀ q_max ε :=
  Iff.rfl

/-- `t ^ (k - ε') ≤ t ^ (k - ε)` squared, for `0 < t ≤ 1` and `ε' ≤ ε`. -/
private theorem sq_rate_mono {C t x ε ε' : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t ≤ 1)
    (hε : ε' ≤ ε) : (C * t ^ (x - ε')) ^ 2 ≤ (C * t ^ (x - ε)) ^ 2 := by
  have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 (show x - ε ≤ x - ε' by linarith)
  exact pow_le_pow_left₀ (mul_nonneg hC (Real.rpow_nonneg ht.le _))
    (mul_le_mul_of_nonneg_left h hC) 2

/-- The T1 weight at `ε` is the weight at `ε'` times `‖x‖ ^ (2 (ε - ε'))`, also at `x = 0`. -/
private theorem t1_weight_split {k : ℕ} {ε ε' A B r : ℝ} (hr : 0 ≤ r) (hε' : ε' < 1 / 2)
    (hε2 : ε < 1 / 2) :
    r ^ (-2 * ColumnEngine.angularExponent k ε - 2) * A +
        r ^ (-2 * ColumnEngine.angularExponent k ε) * B =
      r ^ (2 * (ε - ε')) *
        (r ^ (-2 * ColumnEngine.angularExponent k ε' - 2) * A +
          r ^ (-2 * ColumnEngine.angularExponent k ε') * B) := by
  unfold ColumnEngine.angularExponent
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    have e1 : (0 : ℝ) ^ (-2 * ((k : ℝ) + 1 / 2 - ε) - 2) = 0 := Real.zero_rpow (by linarith)
    have e2 : (0 : ℝ) ^ (-2 * ((k : ℝ) + 1 / 2 - ε)) = 0 := Real.zero_rpow (by linarith)
    have e3 : (0 : ℝ) ^ (-2 * ((k : ℝ) + 1 / 2 - ε') - 2) = 0 := Real.zero_rpow (by linarith)
    have e4 : (0 : ℝ) ^ (-2 * ((k : ℝ) + 1 / 2 - ε')) = 0 := Real.zero_rpow (by linarith)
    rw [e1, e2, e3, e4]
    simp
  · rw [mul_add, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 3 <;> ring

/-- The per-cell claim at `ε'` on a chart of radius at most one gives the claim at `ε ≥ ε'`. -/
theorem TwoHoleTailCell.mono_eps {Λ : Lattice} {M : NeutralMotif Λ} {c R : Phys} {Z ζ : ℝ}
    {m₀ j₀ : ℕ} {q_max ε ε' δ r_chart s_chart r_obs : ℝ} {η : NeutralSmear} {ρ C_shift C : ℝ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {hN : 2 ≤ M.q * l ^ 3}
    (h : TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε' δ r_chart s_chart r_obs η ρ C_shift C l hl E hN)
    (hr1 : r_chart ≤ 1) (hε : ε' ≤ ε) (hε' : ε' < 1 / 2) (hε2 : ε < 1 / 2) (hC : 0 ≤ C) :
    TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ r_chart s_chart r_obs η ρ C_shift C l hl E hN := by
  obtain ⟨g, Q, T12, T3⟩ := h
  refine ⟨g, Q, ?_, ?_⟩
  · intro k hk i hi p hp0 hp2 q hq0 hq
    obtain ⟨uK, uQ, h1, h2, h3, h4, h5, h6⟩ := T12 k hk i hi p hp0 hp2 q hq0 hq
    refine ⟨uK, uQ, h1, h2, h3, h4, ?_, ?_⟩
    · intro wy hwy
      obtain ⟨hint, hle⟩ := h5 wy hwy
      set U_chart : Set (Phys × Phys) := ball 0 r_chart ×ˢ ball 0 s_chart
      let φ : Phys × Phys → ℝ := fun z => ‖z.1‖ ^ (2 * (ε - ε'))
      have hφm : Measurable φ :=
        (measurable_norm.comp measurable_fst).pow_const _
      have hφ1 : ∀ z ∈ U_chart, φ z ≤ 1 := fun z hz =>
        Real.rpow_le_one (norm_nonneg _)
          ((mem_ball_zero_iff.mp hz.1).le.trans hr1) (by linarith)
      have hφ0 : ∀ z, 0 ≤ φ z := fun z => Real.rpow_nonneg (norm_nonneg _) _
      have split : ∀ z : Phys × Phys,
          ‖z.1‖ ^ (-2 * ColumnEngine.angularExponent k ε - 2) * ‖uK [] wy z‖ ^ 2 +
              ‖z.1‖ ^ (-2 * ColumnEngine.angularExponent k ε) * ‖uQ [] wy z‖ ^ 2 =
            φ z * (‖z.1‖ ^ (-2 * ColumnEngine.angularExponent k ε' - 2) * ‖uK [] wy z‖ ^ 2 +
              ‖z.1‖ ^ (-2 * ColumnEngine.angularExponent k ε') * ‖uQ [] wy z‖ ^ 2) :=
        fun z => t1_weight_split (norm_nonneg _) hε' hε2
      have hbound : ∀ᵐ z ∂(volume.restrict U_chart), ‖φ z‖ ≤ 1 := by
        filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with z hz
        rw [Real.norm_of_nonneg (hφ0 z)]
        exact hφ1 z hz
      have hint' := hint.bdd_mul hφm.aestronglyMeasurable hbound
      refine ⟨?_, ?_⟩
      · simp only [split]
        exact hint'
      · simp only [split]
        refine le_trans (setIntegral_mono_on hint' hint
          (measurableSet_ball.prod measurableSet_ball) fun z hz => ?_) hle
        have hnn : 0 ≤ ‖z.1‖ ^ (-2 * ColumnEngine.angularExponent k ε' - 2) *
              ‖uK [] wy z‖ ^ 2 +
            ‖z.1‖ ^ (-2 * ColumnEngine.angularExponent k ε') * ‖uQ [] wy z‖ ^ 2 := by
          positivity
        exact mul_le_of_le_one_left hnn (hφ1 z hz)
    · intro σ wy hσ hwy t ht htr
      obtain ⟨m1, m2, b⟩ := h6 σ wy hσ hwy t ht htr
      exact ⟨m1, m2, b.trans (sq_rate_mono hC ht (by linarith) hε)⟩
  · obtain ⟨Jt, h1, h2⟩ := T3
    refine ⟨Jt, h1, ?_⟩
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioc] with r hr hmem
    exact ⟨hr.1, hr.2.trans (sq_rate_mono hC hmem.1 (by linarith [hmem.2]) hε)⟩

/-- The body at `ε'` on charts of radius at most `min r₀ 1` gives the body at `ε ≥ ε'`. -/
theorem TwoHoleTailBody.mono_eps {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    {p_R : (_ : M.Site) × (Fin 3 → ℤ)} {r₀ s₀ : ℝ} {m₀ j₀ : ℕ} {q_max ε ε' : ℝ}
    (h : TwoHoleTailBody M c p_R (min r₀ 1) s₀ m₀ j₀ q_max ε') (hε : ε' ≤ ε) (hε' : ε' < 1 / 2)
    (hε2 : ε < 1 / 2) :
    TwoHoleTailBody M c p_R r₀ s₀ m₀ j₀ q_max ε := by
  obtain ⟨δ₀, h0, hδ⟩ := h
  refine ⟨δ₀, h0, fun δ h1 h2 => ?_⟩
  obtain ⟨r_chart, hr, hr0, s_chart, hs, hs0, ρ₀, hρ₀, r_obs, hro, rest⟩ := hδ δ h1 h2
  refine ⟨r_chart, hr, hr0.trans (min_le_left _ _), s_chart, hs, hs0, ρ₀, hρ₀, r_obs, hro,
    fun η ρ hη hρ => ?_⟩
  obtain ⟨Cs, hCs, L₀, C, hC, cells⟩ := rest η hη hρ
  exact ⟨Cs, hCs, L₀, C, hC, fun l hL hl E hN =>
    (cells l hL hl E hN).mono_eps (hr0.trans (min_le_right _ _)) hε hε' hε2 hC⟩

/-- It suffices to prove 2B for `ε < 1/4` on charts of radius at most one. -/
theorem twoHole_conormal_tail_2B_of_small
    (h : ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
      (r₀ s₀ : ℝ), TwoHoleCentreData M c p_R r₀ s₀ →
      ∀ (m₀ j₀ : ℕ) (q_max ε : ℝ), 0 ≤ q_max → 0 < ε → ε < 1 / 4 →
        TwoHoleTailBody M c p_R (min r₀ 1) s₀ m₀ j₀ q_max ε) :
    twoHole_conormal_tail_2B_statement := by
  rw [twoHole_conormal_tail_2B_statement_iff]
  intro Λ M c p_R r₀ s₀ hc m₀ j₀ q_max ε hq he he2
  have h8 : min ε (1 / 8) ≤ 1 / 8 := min_le_right _ _
  exact (h M c p_R r₀ s₀ hc m₀ j₀ q_max (min ε (1 / 8)) hq (lt_min he (by norm_num))
    (by linarith)).mono_eps (min_le_left _ _) (by linarith) he2

end ThermalCrystals.Ground

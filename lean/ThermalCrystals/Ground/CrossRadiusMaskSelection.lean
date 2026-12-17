import ThermalCrystals.Ground.CrossRadiusExtraction
import ThermalCrystals.Ground.CrossRadiusAssembly

/-!
# Cross-radius item (d): summed mask selection

Assuming the integrated cross-radius bound (b) (`crossRadiusIntegrated_statement`) and (T-ii),
the summed masked Gram norm at every radius `r ≤ s` is bounded below, for every sufficiently small
mask, using EXTRACTION (9) at the single radius `s` only.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

theorem crossRadiusU_sub_norm {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys) (m : ℕ)
    (η : ℝ → ℝ) (j : ℕ) (a : Fin (2 * m + 1)) (r s : ℝ) :
    ‖G.crossRadiusU c m η j a r - G.crossRadiusU c m η j a s‖ =
      ‖G.crossRadiusMoment c m η j a r - G.crossRadiusMoment c m η j a s‖ := by
  unfold GroundSequence.crossRadiusU
  rw [← lp.single_sub, lp.norm_single (by norm_num)]

theorem crossRadiusH_eq {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys) (m : ℕ)
    (η : ℝ → ℝ) (j : ℕ) (r : ℝ) :
    G.crossRadiusH c m η j r = ∑ a : Fin (2 * m + 1), ‖G.crossRadiusMoment c m η j a r‖ ^ 2 := by
  unfold GroundSequence.crossRadiusH GroundSequence.crossRadiusU
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lp.norm_single (by norm_num)]

theorem oneHoleMask_apply_norm_le (S : Lattice) (n : ℕ) (c : Cell) (δ : ℝ)
    (w : ColumnSpace S n) : ‖oneHoleMask S n c δ w‖ ≤ ‖w‖ :=
  ((oneHoleMask S n c δ).le_opNorm w).trans
    (mul_le_of_le_one_left (norm_nonneg w) (norm_oneHoleMask_le S n c δ))

theorem crossRadiusMaskedH_le {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys) (m : ℕ)
    (η : ℝ → ℝ) (j : ℕ) (δ r : ℝ) :
    G.crossRadiusMaskedH c m η j δ r ≤ G.crossRadiusH c m η j r := by
  rw [crossRadiusH_eq]
  unfold GroundSequence.crossRadiusMaskedH
  refine Finset.sum_le_sum fun a _ => ?_
  gcongr
  exact oneHoleMask_apply_norm_le _ _ _ _ _

/-- The three-term comparison between the masked and unmasked Gram norms. -/
theorem crossRadiusH_le_three {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys) (m : ℕ)
    (η : ℝ → ℝ) (j : ℕ) (δ r s : ℝ) :
    G.crossRadiusH c m η j s ≤ 3 * (G.crossRadiusMaskedH c m η j δ r +
      ∑ a : Fin (2 * m + 1), ‖G.crossRadiusMoment c m η j a r - G.crossRadiusMoment c m η j a s‖ ^ 2 +
      ∑ a : Fin (2 * m + 1), ‖G.crossRadiusMoment c m η j a s -
        oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
          (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
          (G.crossRadiusMoment c m η j a s)‖ ^ 2) := by
  rw [crossRadiusH_eq]
  unfold GroundSequence.crossRadiusMaskedH
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  set b := oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
    (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ)) with hb
  set vr := G.crossRadiusMoment c m η j a r
  set vs := G.crossRadiusMoment c m η j a s
  have hcontr : ∀ w, ‖b w‖ ≤ ‖w‖ := fun w => oneHoleMask_apply_norm_le _ _ _ _ w
  have hid : vs = b vr + b (vs - vr) + (vs - b vs) := by
    rw [map_sub]; abel
  have h1 : ‖vs‖ ≤ ‖b vr‖ + ‖vr - vs‖ + ‖vs - b vs‖ := by
    calc ‖vs‖ = ‖b vr + b (vs - vr) + (vs - b vs)‖ := by rw [← hid]
      _ ≤ ‖b vr + b (vs - vr)‖ + ‖vs - b vs‖ := norm_add_le _ _
      _ ≤ ‖b vr‖ + ‖b (vs - vr)‖ + ‖vs - b vs‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by
        gcongr
        rw [norm_sub_rev]; exact hcontr _
  have hx := norm_nonneg (b vr)
  have hy := norm_nonneg (vr - vs)
  have hz := norm_nonneg (vs - b vs)
  calc ‖vs‖ ^ 2 ≤ (‖b vr‖ + ‖vr - vs‖ + ‖vs - b vs‖) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖b vr‖ - ‖vr - vs‖), sq_nonneg (‖b vr‖ - ‖vs - b vs‖),
        sq_nonneg (‖vr - vs‖ - ‖vs - b vs‖)]

/-- **Cross-radius item (d), summed mask selection, from the integrated bound (b).** The integrated
cross-radius statement (b) is taken as the named hypothesis `hint`; EXTRACTION (9) is proved
in `crossRadiusExtraction9_holds`, and (T-ii) is the `TangentTraceLimit` hypothesis of the statement. -/
theorem crossRadiusMaskSelection_of_integrated {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (hint : crossRadiusIntegrated_statement G n c ρ K m η) :
    crossRadiusMaskSelection_statement G n c ρ K m η := by
  intro hP hTangentTrace
  have hh : 0 < crossRadiusTangentConstant m η := crossRadiusTangentConstant_pos_of_premises hP
  set h := crossRadiusTangentConstant m η with hhdef
  obtain ⟨C₁, hC₁, B, hB, ε, r₀, hr₀, hε, hε0, hAup, henergy, hU, hHc⟩ :=
    hint hP hTangentTrace.frequency_degree
  have hApos : ∀ r, 0 < r → 0 < crossRadiusLimitA Λ n c m r :=
    crossRadiusLimitA_pos hP.countMoment hP.uniformH2 hP.uniformTagKinetic c ρ
      hP.separation_pos hP.separated G hP.anchored hP.density_limit m
  have hN : (0 : ℝ) < 2 * m + 1 := by positivity
  set ε₀ : ℝ := h / (100 * (2 * m + 1) * (B + 1)) with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have e1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ε r < ε₀ := hε.eventually (gt_mem_nhds hε₀pos)
  obtain ⟨r₉, hr₉, h9⟩ := crossRadiusExtraction9_holds G n c ρ K m η hP
  have e2' : ∀ᶠ r in 𝓝[>] (0 : ℝ), 3 / 4 * h <
      liminf (fun j => G.crossRadiusH c m η j r) atTop / crossRadiusLimitA Λ n c m r :=
    hTangentTrace.liminf_ratio.eventually (lt_mem_nhds (by linarith))
  have e3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) (min r₀ r₉) :=
    Ioo_mem_nhdsGT (lt_min hr₀ hr₉)
  obtain ⟨s, hs1, hs2, hs3⟩ := (e1.and (e2'.and e3)).exists
  have hs0 : 0 < s := hs3.1
  have hsr₀ : s ≤ r₀ := (hs3.2.le).trans (min_le_left _ _)
  have hs1' : s ≤ r₉ := (hs3.2.le).trans (min_le_right _ _)
  set A := crossRadiusLimitA Λ n c m s with hAdef
  have hA : 0 < A := hApos s hs0
  set L : ℝ := h * A with hLdef
  have hL : 0 < L := mul_pos hh hA
  have hliminf : 3 / 4 * L < liminf (fun j => G.crossRadiusH c m η j s) atTop := by
    have := (lt_div_iff₀ hA).1 hs2
    linarith
  obtain ⟨C, hC0, hCa⟩ := h9 s hs0 hs1'
  set t : ℝ := L / (100 * (2 * m + 1) * (C + 1)) with ht
  have ht0 : 0 < t := by positivity
  set δ₀ : ℝ := t ^ (2 / 3 : ℝ) with hδ₀
  have hδ₀0 : 0 < δ₀ := Real.rpow_pos_of_pos ht0 _
  refine ⟨s, Real.sqrt (L / 10), hs0, Real.sqrt_pos.2 (by positivity), δ₀, hδ₀0,
    fun δ hδ hδδ₀ => ?_⟩
  have hsq : Real.sqrt (L / 10) ^ 2 = L / 10 := Real.sq_sqrt (by positivity)
  -- the mask-loss bound at the radius `s`
  have hCδ : C * δ ^ (3 / 2 : ℝ) ≤ L / (100 * (2 * m + 1)) := by
    have h1 : δ ^ (3 / 2 : ℝ) ≤ t := by
      calc δ ^ (3 / 2 : ℝ) ≤ δ₀ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hδ.le hδδ₀ (by norm_num)
        _ = t := by rw [hδ₀, ← Real.rpow_mul ht0.le]; norm_num
    calc C * δ ^ (3 / 2 : ℝ) ≤ C * t := by gcongr
      _ ≤ (C + 1) * t := by nlinarith
      _ = _ := by rw [ht]; field_simp
  have hQ : ∀ᶠ j in atTop, ∑ a : Fin (2 * m + 1), ‖G.crossRadiusMoment c m η j a s -
      oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
        (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
        (G.crossRadiusMoment c m η j a s)‖ ^ 2 < L / 50 := by
    have hall : ∀ᶠ j in atTop, ∀ a : Fin (2 * m + 1), ‖G.crossRadiusMoment c m η j a s -
      oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
        (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
        (G.crossRadiusMoment c m η j a s)‖ ^ 2 < L / (50 * (2 * m + 1)) := by
      rw [Filter.eventually_all]
      intro a
      obtain ⟨hb, hl⟩ := hCa a δ hδ
      refine eventually_lt_of_limsup_lt (lt_of_le_of_lt hl ?_) hb
      calc C * δ ^ (3 / 2 : ℝ) ≤ L / (100 * (2 * m + 1)) := hCδ
        _ < L / (50 * (2 * m + 1)) := by
          apply div_lt_div_of_pos_left hL (by positivity); nlinarith
    filter_upwards [hall] with j hj
    calc _ < ∑ _a : Fin (2 * m + 1), L / (50 * (2 * m + 1)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hj a
      _ = L / 50 := by simp; field_simp
  have key : ∀ r : ℝ, 0 < r → r ≤ s → ∀ᶠ j in atTop, L / 10 ≤ G.crossRadiusMaskedH c m η j δ r := by
    intro r hr hrs
    have hD : ∀ᶠ j in atTop, ∑ a : Fin (2 * m + 1), ‖G.crossRadiusMoment c m η j a r -
        G.crossRadiusMoment c m η j a s‖ ^ 2 < L / 50 := by
      rcases hrs.eq_or_lt with rfl | hlt
      · refine Eventually.of_forall fun j => ?_
        simp only [sub_self, norm_zero]
        simpa using by positivity
      · have hall : ∀ᶠ j in atTop, ∀ a : Fin (2 * m + 1), ‖G.crossRadiusMoment c m η j a r -
            G.crossRadiusMoment c m η j a s‖ ^ 2 < L / (50 * (2 * m + 1)) := by
          rw [Filter.eventually_all]
          intro a
          obtain ⟨hb, hl⟩ := hU r s hr hlt hsr₀ a
          simp only [crossRadiusU_sub_norm] at hb hl
          refine eventually_lt_of_limsup_lt (lt_of_le_of_lt hl ?_) hb
          have hBε : B * A * ε s ≤ L / (100 * (2 * m + 1)) := by
            have : B * ε₀ ≤ h / (100 * (2 * m + 1)) := by
              rw [hε₀]
              rw [show B * (h / (100 * (2 * m + 1) * (B + 1))) =
                (B / (B + 1)) * (h / (100 * (2 * m + 1))) by field_simp]
              exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).2 (by linarith))
            calc B * A * ε s ≤ B * A * ε₀ := by gcongr
              _ = A * (B * ε₀) := by ring
              _ ≤ A * (h / (100 * (2 * m + 1))) := by gcongr
              _ = _ := by rw [hLdef]; ring
          calc _ ≤ L / (100 * (2 * m + 1)) := hBε
            _ < L / (50 * (2 * m + 1)) := by
              apply div_lt_div_of_pos_left hL (by positivity); nlinarith
        filter_upwards [hall] with j hj
        calc _ < ∑ _a : Fin (2 * m + 1), L / (50 * (2 * m + 1)) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hj a
          _ = L / 50 := by simp; field_simp
    have hHs : ∀ᶠ j in atTop, 3 / 4 * L < G.crossRadiusH c m η j s :=
      eventually_lt_of_lt_liminf hliminf (hTangentTrace.fixedRadius_bounded s hs0).2
    filter_upwards [hD, hQ, hHs] with j hDj hQj hHj
    have := crossRadiusH_le_three G c m η j δ r s
    linarith
  have hkey : ∀ r : ℝ, 0 < r → r ≤ s →
      Real.sqrt (L / 10) ^ 2 ≤ liminf (fun j => G.crossRadiusMaskedH c m η j δ r) atTop := by
    intro r hr hrs
    rw [hsq]
    refine le_liminf_of_le ?_ (key r hr hrs)
    exact ((hTangentTrace.fixedRadius_bounded r hr).1.mono_le (Eventually.of_forall fun j =>
      crossRadiusMaskedH_le G c m η j δ r)).isCoboundedUnder_ge
  refine ⟨hkey, fun r hr hrs => ?_⟩
  rw [hsq]
  filter_upwards [key r hr hrs] with j hj
  linarith

end ThermalCrystals.Ground

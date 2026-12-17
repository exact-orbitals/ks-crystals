import ThermalCrystals.Ground.CrossRadiusStatements

/-! # Positive mass limit from the relative cross-radius error -/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

/-- If `A` is positive and locally comparable across radii, `H/A → h > 0`,
and the cross-radius error for `H` is bounded by `A(s)ε(s)` with `ε(s) → 0`,
then `H` and `A` have positive limits at zero. -/
theorem crossRadius_positive_limit_of_relative_error
    (A H ε : ℝ → ℝ) (C h : ℝ) (hC : 0 < C) (hh : 0 < h)
    (hA : ∀ r, 0 < r → 0 < A r)
    (hratio : Tendsto (fun r => H r / A r) (𝓝[>] 0) (𝓝 h))
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (habove : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ r s : ℝ,
      0 < r → r < s → s ≤ q → A r ≤ C * A s)
    (hcross : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ r s : ℝ,
      0 < r → r < s → s ≤ q → |H s - H r| ≤ C * A s * ε s) :
    ∃ H₀ > (0 : ℝ), Tendsto H (𝓝[>] 0) (𝓝 H₀) ∧
      Tendsto A (𝓝[>] 0) (𝓝 (H₀ / h)) := by
  obtain ⟨q, hqabove, hqcross, hq⟩ :=
    (habove.and (hcross.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
  have hq0 : 0 < q := hq
  have hD : 0 < C * A q := mul_pos hC (hA q hq0)
  have hCD : 0 < C * (C * A q) := mul_pos hC hD
  have hAbound : ∀ s : ℝ, 0 < s → s < q → A s ≤ C * A q := by
    intro s hs hsq
    exact hqabove s q hs hsq le_rfl
  have hlimH : ∃ H₀ : ℝ, Tendsto H (𝓝[>] 0) (𝓝 H₀) := by
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨inferInstance, ?_⟩
    intro d hd
    let d' := d / (2 * (C * (C * A q) + 1))
    have hd' : 0 < d' := div_pos hd (by positivity)
    have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖ε s‖ < d' := by
      have he : Tendsto (fun s => ‖ε s‖) (𝓝[>] 0) (𝓝 0) := by simpa using hε.norm
      exact he.eventually (gt_mem_nhds hd')
    obtain ⟨b, hb, hbsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
    let t := min q b
    have ht : 0 < t := lt_min hq0 hb
    have htq : t ≤ q := min_le_left _ _
    have htb : t ≤ b := min_le_right _ _
    refine ⟨H '' Ioo (0 : ℝ) t, image_mem_map (Ioo_mem_nhdsGT ht), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hεx : |ε x| < d' := by
      have := hbsub ⟨hx.1, hx.2.trans_le htb⟩
      simpa [Real.norm_eq_abs] using this
    have hεy : |ε y| < d' := by
      have := hbsub ⟨hy.1, hy.2.trans_le htb⟩
      simpa [Real.norm_eq_abs] using this
    have hxy : dist (H x) (H y) ≤ C * (C * A q) * d' := by
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · have hc := hqcross x y hx.1 hxy (hy.2.trans_le htq).le
        have hb := hAbound y hy.1 (hy.2.trans_le htq)
        rw [Real.dist_eq, abs_sub_comm]
        calc |H y - H x| ≤ C * A y * ε y := hc
          _ ≤ C * A y * |ε y| := by
            exact mul_le_mul_of_nonneg_left (le_abs_self _)
              (mul_nonneg hC.le (hA y hy.1).le)
          _ ≤ C * (C * A q) * |ε y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le) (abs_nonneg _)
          _ ≤ C * (C * A q) * d' :=
            mul_le_mul_of_nonneg_left hεy.le hCD.le
      · subst y
        simpa using mul_nonneg hCD.le hd'.le
      · have hc := hqcross y x hy.1 hxy (hx.2.trans_le htq).le
        have hb := hAbound x hx.1 (hx.2.trans_le htq)
        rw [Real.dist_eq]
        calc |H x - H y| ≤ C * A x * ε x := hc
          _ ≤ C * A x * |ε x| := by
            exact mul_le_mul_of_nonneg_left (le_abs_self _)
              (mul_nonneg hC.le (hA x hx.1).le)
          _ ≤ C * (C * A q) * |ε x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le) (abs_nonneg _)
          _ ≤ C * (C * A q) * d' :=
            mul_le_mul_of_nonneg_left hεx.le hCD.le
    have hfinal : C * (C * A q) * d' < d := by
      calc C * (C * A q) * d' =
          (C * (C * A q) * d) / (2 * (C * (C * A q) + 1)) := by
            dsimp [d']
            ring
        _ < d := by
          apply (div_lt_iff₀ (by positivity : 0 < 2 * (C * (C * A q) + 1))).2
          nlinarith [mul_pos hd (show 0 < C * (C * A q) + 2 by positivity)]
    exact hxy.trans_lt hfinal
  obtain ⟨H₀, hH₀⟩ := hlimH
  have hratioLower : ∀ᶠ s in 𝓝[>] (0 : ℝ), h / 2 < H s / A s :=
    hratio.eventually (eventually_gt_nhds (half_lt_self hh))
  have hεpos : 0 < h / (4 * C) := div_pos hh (by positivity)
  have hεsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖ε s‖ < h / (4 * C) := by
    have he : Tendsto (fun s => ‖ε s‖) (𝓝[>] 0) (𝓝 0) := by simpa using hε.norm
    exact he.eventually (gt_mem_nhds hεpos)
  have hposmem : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨s, hs, hslower, hsε, hscross⟩ :=
    (hposmem.and (hratioLower.and (hεsmall.and hcross))).exists
  have hs0 : 0 < s := hs
  have hHs : 0 < H s := by
    exact (div_pos_iff_of_pos_right (hA s hs0)).mp (lt_trans (half_pos hh) hslower)
  have hlower : ∀ᶠ r in 𝓝[>] (0 : ℝ), H s / 2 ≤ H r := by
    filter_upwards [Ioo_mem_nhdsGT hs0] with r hr
    have hc := hscross r s hr.1 hr.2 le_rfl
    have hεs : |ε s| < h / (4 * C) := by simpa [Real.norm_eq_abs] using hsε
    have herr : C * A s * ε s < H s / 2 := by
      have h1 : C * ε s < h / 4 := by
        calc C * ε s ≤ C * |ε s| := mul_le_mul_of_nonneg_left (le_abs_self _) hC.le
          _ < C * (h / (4 * C)) := mul_lt_mul_of_pos_left hεs hC
          _ = h / 4 := by field_simp
      have h2 : C * A s * ε s < (h / 4) * A s := by
        nlinarith [mul_lt_mul_of_pos_right h1 (hA s hs0)]
      have h3 : (h / 4) * A s < H s / 2 := by
        have hs' := (lt_div_iff₀ (hA s hs0)).mp hslower
        nlinarith
      exact h2.trans h3
    have habs : H s - H r ≤ |H s - H r| := le_abs_self _
    linarith
  have hH₀pos : 0 < H₀ :=
    (half_pos hHs).trans_le (ge_of_tendsto hH₀ hlower)
  refine ⟨H₀, hH₀pos, hH₀, ?_⟩
  have hHne : ∀ᶠ r in 𝓝[>] (0 : ℝ), H r ≠ 0 := by
    filter_upwards [hH₀.eventually (eventually_gt_nhds (half_lt_self hH₀pos))] with r hr
    exact ne_of_gt (lt_trans (half_pos hH₀pos) hr)
  have hquot : Tendsto (fun r => H r / (H r / A r)) (𝓝[>] 0) (𝓝 (H₀ / h)) :=
    hH₀.div hratio hh.ne'
  refine hquot.congr' ?_
  filter_upwards [hHne, self_mem_nhdsWithin] with r hr hrpos
  field_simp [hr, (hA r hrpos).ne']

end ThermalCrystals.Ground

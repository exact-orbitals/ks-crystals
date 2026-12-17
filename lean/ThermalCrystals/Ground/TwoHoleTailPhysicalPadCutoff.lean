import ThermalCrystals.Ground.TwoHoleTailPhysicalMargin

/-! Smooth translated and radial pad cutoffs, independent of graph-norm payment. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

/-- A uniform bound for finitely many nonnegative pad constants. -/
theorem exists_uniform_pad_bound (Bd : ℕ → ℝ) (hBd : ∀ j, 0 ≤ Bd j) (top : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ j ≤ top, Bd j ≤ B :=
  ⟨∑ j ∈ Finset.range (top + 1), Bd j, Finset.sum_nonneg fun j _ => hBd j, fun j hj =>
    Finset.single_le_sum (f := Bd) (fun i _ => hBd i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

/-- A shifted compactly supported cutoff has compact support. -/
theorem hasCompactSupport_shift {η : Phys → ℝ} (cη : HasCompactSupport η) (s : Phys) :
    HasCompactSupport (fun y => η (y - s)) := by
  refine HasCompactSupport.intro (K := (fun y => y + s) '' tsupport η)
    (cη.isCompact.image (continuous_id.add continuous_const)) ?_
  intro x hx
  by_contra h
  exact hx ⟨x - s, subset_tsupport η (show x - s ∈ Function.support η from h), sub_add_cancel x s⟩

/-- A shifted smooth cutoff is smooth. -/
theorem contDiff_shift {η : Phys → ℝ} (sη : ContDiff ℝ ∞ η) (s : Phys) :
    ContDiff ℝ ∞ (fun y => η (y - s)) := by
  have t : ContDiff ℝ ∞ (fun y : Phys => y - s) := contDiff_id.sub contDiff_const
  exact sη.comp t

/-- The Cartesian derivatives of a shifted cutoff are the shifted derivatives. -/
theorem cutoffPartial_shift (η : Phys → ℝ) (s : Phys) (i : Fin 3) (y : Phys)
    (hd : DifferentiableAt ℝ η (y - s)) :
    cutoffPartial (fun z => η (z - s)) i y = cutoffPartial η i (y - s) := by
  have hf : HasFDerivAt (fun z => η (z - s))
      ((fderiv ℝ η (y - s)).comp (ContinuousLinearMap.id ℝ Phys)) y :=
    hd.hasFDerivAt.comp y (hasFDerivAt_sub_const (𝕜 := ℝ) s)
  unfold cutoffPartial
  simp only [hf.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

/-- **Sup bounds of shifted cutoffs, uniform in the shift.** A smooth compactly supported cutoff
`η` has bounds `A`, `A'` with `|η(y - s)| ≤ A` and `|∂_i η(· - s)| ≤ A'` for every shift `s`. -/
theorem shift_sup_bounds {η : Phys → ℝ} (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) :
    ∃ A ≥ (0:ℝ), ∃ A' ≥ (0:ℝ), ∀ s : Phys, (∀ y, |η (y - s)| ≤ A) ∧
      ∀ y i, |cutoffPartial (fun z => η (z - s)) i y| ≤ A' := by
  obtain ⟨A, hA⟩ := cη.exists_bound_of_continuous sη.continuous
  have cfd : Continuous (fderiv ℝ η) := sη.continuous_fderiv (by simp)
  obtain ⟨A', hA'⟩ := (cη.fderiv (𝕜 := ℝ)).exists_bound_of_continuous cfd
  refine ⟨max A 0, le_max_right _ _, max A' 0, le_max_right _ _, fun s => ⟨fun y => ?_, fun y i => ?_⟩⟩
  · have h := hA (y - s)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · rw [cutoffPartial_shift η s i y ((sη.differentiable (by simp)) (y - s))]
    have le := (fderiv ℝ η (y - s)).le_opNorm (EuclideanSpace.single i 1)
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at le
    exact (Real.norm_eq_abs _ ▸ le).trans ((hA' (y - s)).trans (le_max_left _ _))

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

/-- The radial y-pads `variableRadialCut ((2j+1)h₀) ((2j+2)h₀) ‖y‖` of `radial_pad_shift_margin`
are smooth with compact support. -/
theorem radial_pad_smooth {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) :
    ContDiff ℝ ∞ (fun y : Phys => variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y‖) ∧
    HasCompactSupport (fun y : Phys => variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y‖) := by
  have j0 : (0:ℝ) ≤ j := j.cast_nonneg
  have hA : 0 < (2*(j:ℝ)+1)*h₀ := mul_pos (by positivity) hh₀
  have hAB : (2*(j:ℝ)+1)*h₀ < (2*(j:ℝ)+2)*h₀ := by nlinarith
  have eqn : (fun y : Phys => variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y‖) =
      Interior.radialCutoff 0 ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) := by
    funext y
    simp only [variableRadialCut, Interior.radialCutoff, dist_zero_right]
    rw [add_comm ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀)]
  have spec := Interior.radialCutoff_spec (0:Phys) hA hAB
  rw [eqn]
  exact ⟨spec.1.1, spec.1.2.1⟩

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

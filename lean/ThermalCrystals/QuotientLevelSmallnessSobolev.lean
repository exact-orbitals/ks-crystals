import ThermalCrystals.InteriorLocalEnergy
import Common.Analysis.SobolevFormBound

/-! Critical Euclidean Sobolev inequality for actual compactly supported weak gradients. -/
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal Convolution
noncomputable section
namespace ThermalCrystals.Interior
open RealAnalysis.C2WeakGradient RealAnalysis.H1 CoulombSystems

theorem compact_h1_sobolev :
    ∃ S : ℝ, 0 < S ∧ ∀ {u : Phys → ℝ} {G : Phys → Phys}, IsH1Gradient u G →
      HasCompactSupport u → MemLp u 6 volume ∧
        (eLpNorm u 6 volume).toReal^2 ≤ S * ∫ x, ‖G x‖^2 := by
  obtain ⟨S,hS,hSob⟩ := SobolevFormBound.sobolev_sq
  refine ⟨S+1,by linarith,?_⟩
  intro u G hu hc
  obtain ⟨δ,hδ,hδU⟩ := BoundedCompact.convolution_mem_testFns
    (hu.1.locallyIntegrable (by norm_num)) hc isOpen_univ (subset_univ _)
  let b : ℕ → ContDiffBump (0 : Phys) := fun n =>
    ⟨δ/((n:ℝ)+1)/2,δ/((n:ℝ)+1),by positivity,by
      have : 0 < δ/((n:ℝ)+1) := by positivity
      linarith⟩
  have hb (n : ℕ) : (b n).rOut ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul δ using 1 <;> simp [b,div_eq_mul_inv]
  have hi : ∀ᶠ n in atTop, (b n).rOut ≤ 2*(b n).rIn := .of_forall fun n => by dsimp [b]; linarith
  let η (n : ℕ) := u ⋆[lsmul ℝ ℝ,vol3] (b n).normed vol3
  have ht (n : ℕ) : η n ∈ testFns univ := hδU _ (hb n)
  have hf (n : ℕ) : η n = (b n).normed vol3 ⋆[lsmul ℝ ℝ,vol3] u := by
    apply convolution_symm; ext; simp
  have hg (n : ℕ) : gradient (η n) = (b n).normed vol3 ⋆[lsmul ℝ ℝ,vol3] G :=
    BoundedCompact.gradient_convolution (hu.1.locallyIntegrable (by norm_num)) (hu.2.1.locallyIntegrable
      (by norm_num)) hu.2.2 (b n).contDiff_normed (b n).hasCompactSupport_normed
  let E := ∫ x, ‖G x‖^2
  have he : 0 ≤ E := integral_nonneg fun x => sq_nonneg _
  have hse : 0 ≤ S*E := mul_nonneg hS he
  have h6 : eLpNorm u 6 volume ≤ ENNReal.ofReal (Real.sqrt (S*E)) := by
    apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := η) _ (fun n => (ht n).1.continuous.aestronglyMeasurable) hu.1.aestronglyMeasurable
    · have hh := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hi
        (hu.1.locallyIntegrable (by norm_num))
      simpa only [hf] using hh
    · apply Eventually.of_forall
      intro n
      have hm : MemLp (η n) 6 volume := (ht n).1.continuous.memLp_of_hasCompactSupport (ht n).2.1
      have h := hSob _ (ht n)
      rw [hg n] at h
      have he' := (BoundedCompact.integral_norm_convolution_sq_le hu.2.1 (b n)).2
      apply (ENNReal.toReal_le_toReal hm.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      exact (Real.le_sqrt (by positivity) hse).mpr (h.trans (mul_le_mul_of_nonneg_left he' hS))
  have hm : MemLp u 6 volume := h6.trans_lt ENNReal.ofReal_lt_top
  have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top h6
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hv
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hv 2
  rw [Real.sq_sqrt hse] at hsq
  exact ⟨hm,hsq.trans (mul_le_mul_of_nonneg_right (by linarith) he)⟩

end ThermalCrystals.Interior

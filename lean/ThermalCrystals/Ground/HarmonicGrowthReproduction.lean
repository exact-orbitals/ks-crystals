import ThermalCrystals.Ground.HarmonicGrowthFlux

/-! # Entire harmonic functions are reproduced by a fixed compact kernel at every scale -/

noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace
open scoped ContDiff Topology Laplacian
namespace ThermalCrystals.Ground.HarmonicGrowth

theorem harmonic_reproduction {n : ℕ} {u : Space n → ℝ} (hu : ContDiff ℝ 2 u)
    (hl : ∀ x, (Δ u) x = 0) (c : Space n) (r : ℝ) :
    (∫ x, weight x * u (c + r • x)) = (∫ x : Space n, weight x) * u c := by
  let F (t : ℝ) (x : Space n) := weight x * u (c+t • x)
  let D (t : ℝ) (x : Space n) := weight x * fderiv ℝ u (c+t • x) x
  have uc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by decide)
  have df : Continuous (Function.uncurry D) := by
    exact (smooth_weight.continuous.comp continuous_snd).mul
      ((uc.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply continuous_snd)
  have fc (s : ℝ) : Continuous (F s) :=
    smooth_weight.continuous.mul (hu.continuous.comp (continuous_const.add (continuous_const_smul s)))
  have ht (t : ℝ) : HasDerivAt (fun s => ∫ x, F s x) 0 t := by
    let I := Icc (t-1) (t+1)
    let S := tsupport (@weight n)
    have sc : IsCompact S := compact_weight
    have hcap := (isCompact_Icc (α := ℝ) (a := t-1) (b := t+1)).prod sc
    obtain ⟨M,hM⟩ := hcap.exists_bound_of_continuousOn df.continuousOn
    have bound : Integrable (S.indicator (fun _ => M)) :=
      (integrableOn_const sc.measure_lt_top.ne).integrable_indicator sc.measurableSet
    have der (s : ℝ) (x : Space n) : HasDerivAt (fun b => F b x) (D s x) s := by
      have lin : HasDerivAt (fun b : ℝ => c+b • x) x s := by
        simpa only [id_eq,one_smul] using (((hasDerivAt_id s).smul_const x).const_add c)
      exact (((hu.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s lin).const_mul (weight x))
    have hi : Integrable (F t) := (fc t).integrable_of_hasCompactSupport compact_weight.mul_right
    have hb (x : Space n) (s : ℝ) (hs : s ∈ I) : ‖D s x‖ ≤ S.indicator (fun _ => M) x := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]; exact hM (s,x) ⟨hs,hx⟩
      · have hz : weight x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [D,hz,indicator_of_notMem hx]
    have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
      (.of_forall (fun s => (fc s).aestronglyMeasurable)) hi
      ((df.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (μ := volume))
      (ae_of_all _ hb) bound (ae_of_all _ (fun x s _ => der s x))
    exact H.2.congr_deriv (harmonic_weighted_flux hu hl c t)
  have h := is_const_of_deriv_eq_zero (fun t => (ht t).differentiableAt) (fun t => (ht t).deriv) r 0
  simpa only [F,zero_smul,add_zero,integral_mul_const] using h

end ThermalCrystals.Ground.HarmonicGrowth

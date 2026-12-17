import ThermalCrystals.Ground.DyadicAssembly
import ThermalCrystals.Ground.DyadicAssemblyLogNorm
import ThermalCrystals.Ground.LogShellRadialNorm

/-! # Shell rates: physical shells and logarithmic windows

The change of variables `s = log ‖x‖` in dimension `n`. `shell_to_log` bounds the log window by
the physical shell `t/2 ≤ ‖x‖ ≤ 2t`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates

private theorem shell_qmp (d : ℕ) (a b : ℝ) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin (d+1)) => Real.log ‖x‖)
      (volume.restrict ((fun x => ‖x‖) ⁻¹' Icc (Real.exp a) (Real.exp b)))
      (volume.restrict (Icc a b)) := by
  have meas : Measurable (fun x : EuclideanSpace ℝ (Fin (d+1)) => Real.log ‖x‖) :=
    Real.measurable_log.comp continuous_norm.measurable
  refine ⟨meas.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hnull
  have le := (log_radial_shell_bounds d a b (s.indicator (fun _ => (1:ℝ≥0∞)))
    (measurable_const.indicator hs)).2
  rw [lintegral_indicator_const hs, hnull, mul_zero, mul_zero, mul_zero,
    lintegral_indicator_const_comp meas hs, one_mul] at le
  rw [Measure.map_apply meas hs]
  exact le_antisymm le zero_le

private theorem ae_bounds (d : ℕ) (c w : ℝ) {H : Type*} [NormedAddCommGroup H] (U : ℝ → H)
    (hU : AEStronglyMeasurable U (volume.restrict (Icc (c-w) (c+w)))) :
    let n : ℝ := d + 1
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere univ
    let m := ∫⁻ s in Icc (c-w) (c+w), ENNReal.ofReal (‖U s‖ ^ 2)
    let P := ENNReal.ofReal (Real.exp (-(n*c))) *
      ∫⁻ x : EuclideanSpace ℝ (Fin (d+1)) in
        (fun x => ‖x‖) ⁻¹' Icc (Real.exp (c-w)) (Real.exp (c+w)),
          ENNReal.ofReal (‖U (Real.log ‖x‖)‖ ^ 2)
    σ * (ENNReal.ofReal (Real.exp (-(n*w))) * m) ≤ P ∧
      P ≤ σ * (ENNReal.ofReal (Real.exp (n*w)) * m) := by
  let V := hU.mk U
  have hF : Measurable (fun s => ENNReal.ofReal (‖V s‖ ^ 2)) :=
    (hU.stronglyMeasurable_mk.norm.measurable.pow_const 2).ennreal_ofReal
  have ev : U =ᵐ[volume.restrict (Icc (c-w) (c+w))] V := hU.ae_eq_mk
  have em : (∫⁻ s in Icc (c-w) (c+w), ENNReal.ofReal (‖U s‖ ^ 2)) =
      ∫⁻ s in Icc (c-w) (c+w), ENNReal.ofReal (‖V s‖ ^ 2) :=
    lintegral_congr_ae (ev.mono fun _ e => by simp only [e])
  have eP : (∫⁻ x : EuclideanSpace ℝ (Fin (d+1)) in
        (fun x => ‖x‖) ⁻¹' Icc (Real.exp (c-w)) (Real.exp (c+w)),
          ENNReal.ofReal (‖U (Real.log ‖x‖)‖ ^ 2)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin (d+1)) in
        (fun x => ‖x‖) ⁻¹' Icc (Real.exp (c-w)) (Real.exp (c+w)),
          ENNReal.ofReal (‖V (Real.log ‖x‖)‖ ^ 2) :=
    lintegral_congr_ae (((shell_qmp d (c-w) (c+w)).ae_eq_comp ev).mono fun _ e => by
      simp only [Function.comp_apply] at e; simp only [e])
  dsimp only
  rw [em, eP]
  exact normalized_log_radial_shell_bounds d c w _ hF

private theorem aesm_of_shell (d : ℕ) (a b : ℝ) {H : Type*} [NormedAddCommGroup H] (U : ℝ → H)
    (h : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (d+1)) => U (Real.log ‖x‖))
      (volume.restrict ((fun x => ‖x‖) ⁻¹' Icc (Real.exp a) (Real.exp b)))) :
    AEStronglyMeasurable U (volume.restrict (Icc a b)) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let A : Set E := (fun x => ‖x‖) ⁻¹' Icc (Real.exp a) (Real.exp b)
  have hA : MeasurableSet A := measurableSet_Icc.preimage continuous_norm.measurable
  let g := h.mk _
  have hg : StronglyMeasurable g := h.stronglyMeasurable_mk
  have h1 : ∀ᵐ x ∂(volume : Measure E), x ∈ A → U (Real.log ‖x‖) = g x :=
    (ae_restrict_iff' hA).1 h.ae_eq_mk
  have hZ : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton _).compl
  have h2 : ∀ᵐ (z : ({0}ᶜ : Set E)) ∂(Measure.comap ((↑) : ({0}ᶜ : Set E) → E) volume),
      (z : E) ∈ A → U (Real.log ‖(z : E)‖) = g z := by
    have : ∀ᵐ x ∂(Measure.map ((↑) : ({0}ᶜ : Set E) → E)
        (Measure.comap ((↑) : ({0}ᶜ : Set E) → E) volume)),
        x ∈ A → U (Real.log ‖x‖) = g x := by
      rw [map_comap_subtype_coe hZ]
      exact ae_restrict_of_ae h1
    exact (MeasurableEmbedding.subtype_coe hZ).ae_map_iff.1 this
  let e := homeomorphUnitSphereProd E
  let σ := (volume : Measure E).toSphere
  have mp : MeasurePreserving e (Measure.comap ((↑) : ({0}ᶜ : Set E) → E) volume) (σ.prod (Measure.volumeIoiPow d)) := by
    simpa [finrank_euclideanSpace, E, e, σ] using
      (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have h3 : ∀ᵐ (p : sphere (0:E) 1 × Ioi (0:ℝ)) ∂(σ.prod (Measure.volumeIoiPow d)),
      (p.2 : ℝ) ∈ Icc (Real.exp a) (Real.exp b) →
        U (Real.log p.2) = g ((p.2 : ℝ) • (p.1 : E)) := by
    rw [← mp.map_eq, e.measurableEmbedding.ae_map_iff]
    filter_upwards [h2] with z hz
    have hz0 : (z : E) ≠ 0 := z.2
    have key : (‖(z : E)‖) • (‖(z : E)‖⁻¹ • (z : E)) = z :=
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0) _
    simp only [e, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
      key]
    exact hz
  have h4 := Measure.ae_ae_of_ae_prod h3
  have hσ : σ ≠ 0 := Measure.toSphere_ne_zero _
  have : (ae σ).NeBot := ae_neBot.2 hσ
  obtain ⟨v, hv⟩ := h4.exists
  have h5 : ∀ᵐ (r : Ioi (0:ℝ)) ∂(Measure.comap ((↑) : Ioi (0:ℝ) → ℝ) volume),
      (r : ℝ) ∈ Icc (Real.exp a) (Real.exp b) → U (Real.log r) = g ((r : ℝ) • (v : E)) := by
    have hm : Measurable (fun r : Ioi (0:ℝ) => ENNReal.ofReal ((r : ℝ) ^ d)) := by fun_prop
    rw [Measure.volumeIoiPow, ae_withDensity_iff hm] at hv
    filter_upwards [hv] with r hr
    exact hr (by simpa using pow_pos r.2 d)
  have h6 : ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))),
      r ∈ Icc (Real.exp a) (Real.exp b) → U (Real.log r) = g (r • (v : E)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioi]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff.2 h5
  have h7 : ∀ᵐ r ∂(volume : Measure ℝ),
      r ∈ Icc (Real.exp a) (Real.exp b) → U (Real.log r) = g (r • (v : E)) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 h6] with r hr hI
    exact hr ((Real.exp_pos a).trans_le hI.1) hI
  let T := {r : ℝ | ¬ (r ∈ Icc (Real.exp a) (Real.exp b) → U (Real.log r) = g (r • (v : E)))}
  have hT : volume T = 0 := ae_iff.1 h7
  have hT0 : T ⊆ {0}ᶜ := fun r hr => by
    simp only [T, Classical.not_imp] at hr
    exact ((Real.exp_pos a).trans_le hr.1.1).ne'
  have hlogT : volume (Real.log '' T) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (Real.differentiableOn_log.mono hT0) hT
  have h8 : ∀ᵐ s ∂(volume : Measure ℝ),
      s ∈ Icc a b → U s = g (Real.exp s • (v : E)) := by
    refine ae_iff.2 (measure_mono_null ?_ hlogT)
    intro s hs
    simp only [mem_ofPred_eq, Classical.not_imp] at hs
    refine ⟨Real.exp s, ?_, Real.log_exp s⟩
    simp only [T, mem_ofPred_eq, Classical.not_imp, Real.log_exp]
    exact ⟨⟨Real.exp_le_exp.2 hs.1.1, Real.exp_le_exp.2 hs.1.2⟩, hs.2⟩
  have hV : StronglyMeasurable (fun s : ℝ => g (Real.exp s • (v : E))) :=
    hg.comp_measurable (by fun_prop)
  exact hV.aestronglyMeasurable.congr (EventuallyEq.symm ((ae_restrict_iff' measurableSet_Icc).2 h8))

private theorem sq_norm_facts {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {μ : Measure α} {f : α → H} (hf : AEStronglyMeasurable f μ) :
    (MemLp f 2 μ ↔ (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) < (⊤ : ℝ≥0∞)) ∧
      ∫ x, ‖f x‖ ^ 2 ∂μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ).toReal := by
  have h0 : 0 ≤ᵐ[μ] fun x => ‖f x‖ ^ 2 := ae_of_all _ fun _ => by positivity
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) μ := hf.norm.pow 2
  refine ⟨?_, integral_eq_lintegral_of_nonneg_ae h0 hm⟩
  rw [memLp_two_iff_integrable_sq_norm hf, ← hasFiniteIntegral_iff_ofReal h0]
  exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩


/-- Shell to log interval: the physical shell `t/2 ≤ ‖x‖ ≤ 2t` controls the log window. -/
theorem shell_to_log (n : ℕ) (hn : 0 < n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H] (U : ℝ → H) (t : ℝ), 0 < t →
      MemLp (fun x : EuclideanSpace ℝ (Fin n) => U (Real.log ‖x‖)) 2
        (volume.restrict {x | t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t}) →
      MemLp U 2 (volume.restrict (Icc (Real.log t - Real.log 2) (Real.log t + Real.log 2))) ∧
      ∫ s in Icc (Real.log t - Real.log 2) (Real.log t + Real.log 2), ‖U s‖ ^ 2 ≤
        C * (t ^ (-(n : ℝ)) *
          ∫ x in {x : EuclideanSpace ℝ (Fin n) | t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t},
            ‖U (Real.log ‖x‖)‖ ^ 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere univ
  have hσ0 : σ ≠ 0 := Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hσtop : σ ≠ (⊤ : ℝ≥0∞) := measure_ne_top _ _
  have hσr : 0 < σ.toReal := ENNReal.toReal_pos hσ0 hσtop
  refine ⟨Real.exp (((d:ℝ)+1) * Real.log 2) / σ.toReal, by positivity, ?_⟩
  intro H _ _ U t ht hmem
  have hlo : Real.exp (Real.log t - Real.log 2) = t / 2 := by
    rw [Real.exp_sub, Real.exp_log ht, Real.exp_log two_pos]
  have hhi : Real.exp (Real.log t + Real.log 2) = 2 * t := by
    rw [Real.exp_add, Real.exp_log ht, Real.exp_log two_pos, mul_comm]
  have hset : {x : EuclideanSpace ℝ (Fin (d+1)) | t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t} =
      (fun x => ‖x‖) ⁻¹' Icc (Real.exp (Real.log t - Real.log 2))
        (Real.exp (Real.log t + Real.log 2)) := by
    rw [hlo, hhi]; rfl
  rw [hset] at hmem ⊢
  have hU := aesm_of_shell d _ _ U hmem.aestronglyMeasurable
  obtain ⟨lo, -⟩ := ae_bounds d (Real.log t) (Real.log 2) U hU
  obtain ⟨hPiff, hPeq⟩ := sq_norm_facts hmem.aestronglyMeasurable
  obtain ⟨hmiff, hmeq⟩ := sq_norm_facts hU
  set m := ∫⁻ s in Icc (Real.log t - Real.log 2) (Real.log t + Real.log 2),
    ENNReal.ofReal (‖U s‖ ^ 2)
  set P := ∫⁻ x : EuclideanSpace ℝ (Fin (d+1)) in (fun x => ‖x‖) ⁻¹'
    Icc (Real.exp (Real.log t - Real.log 2)) (Real.exp (Real.log t + Real.log 2)),
      ENNReal.ofReal (‖U (Real.log ‖x‖)‖ ^ 2)
  have hP : P < (⊤ : ℝ≥0∞) := hPiff.1 hmem
  have hRtop : ENNReal.ofReal (Real.exp (-(((d:ℝ)+1) * Real.log t))) * P ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP.ne
  have hm : m < (⊤ : ℝ≥0∞) := by
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.mul_top (by simp [Real.exp_pos]), ENNReal.mul_top hσ0, top_le_iff] at lo
    exact hRtop lo
  refine ⟨hmiff.2 hm, ?_⟩
  rw [hmeq, hPeq]
  have lr := ENNReal.toReal_mono hRtop lo
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at lr
  have ht' : t ^ (-((d + 1 : ℕ) : ℝ)) = Real.exp (-(((d:ℝ)+1) * Real.log t)) := by
    rw [Real.rpow_def_of_pos ht]; push_cast; ring_nf
  rw [ht']
  have e1 : Real.exp (((d:ℝ)+1) * Real.log 2) * Real.exp (-(((d:ℝ)+1) * Real.log 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc m.toReal = Real.exp (((d:ℝ)+1) * Real.log 2) / σ.toReal *
        (σ.toReal * (Real.exp (-(((d:ℝ)+1) * Real.log 2)) * m.toReal)) := by
          field_simp
          linear_combination (-(m.toReal)) * e1
    _ ≤ _ := by gcongr

end ThermalCrystals.Ground.ShellRates

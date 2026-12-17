import ThermalCrystals.CutoffEstimates
import ThermalCrystals.CoulombLocalEquation
import ThermalCrystals.CutoffGeometry
import ThermalCrystals.LocalSobolevOperations

/-! # Interior regularity for the scalar Coulomb adjoint -/
open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian
noncomputable section
namespace ThermalCrystals.AdjointCoulomb
open RealAnalysis.C2WeakGradient

/-- Second cutoff gain after Hardy has made the Coulomb term square integrable.
Compact support belongs to the auxiliary cutoff, never to the original readout. -/
theorem coulomb_cutoff_h2 {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    {U : Set Phys} {u G ψ : Phys → ℝ} {g : Phys → Phys}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient u g)
    (hG : MemLp G 2 volume) (heq : HasHamiltonianOn (finiteCoulomb a R) u G U)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U)
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x, |ψ x| ≤ D ∧ ‖gradient ψ x‖ ≤ D ∧ |Δ ψ x| ≤ D) :
    ∃ d : H2Data (ψ * u) Set.univ,
      d.norm ≤ 22 * D * ‖hu.toLp u‖ +
        (36 * (∑ j, |a j|) * D + 30 * D) * ‖hg.toLp g‖ + 18 * D * ‖hG.toLp G‖ := by
  have hH1 : RealAnalysis.H1.IsH1Gradient u g := ⟨hu, hg, hw⟩
  obtain ⟨hv, hvb⟩ := finiteCoulomb_h1_multiplier a R hH1
  obtain ⟨hu2, hu2b⟩ := l2_cutoff hu hψ.continuous hD (fun x => (hb x).1)
  obtain ⟨hA, hAb⟩ := l2_cutoff hv hψ.continuous hD (fun x => (hb x).1)
  obtain ⟨hB, hBb⟩ := l2_cutoff hG hψ.continuous hD (fun x => (hb x).1)
  obtain ⟨hI, hIb⟩ := l2_inner_bound hg
    (CoulombSystems.LocalH1.continuous_gradient hψ).aestronglyMeasurable hD (fun x => (hb x).2.1)
  obtain ⟨hE, hEb⟩ := l2_cutoff hu (laplacian_test hψ hc).1.continuous hD (fun x => (hb x).2.2)
  let A := ψ * (fun x => finiteCoulomb a R x * u x)
  let B := ψ * G
  let I := fun x => ⟪gradient ψ x, g x⟫_ℝ
  let E := Δ ψ * u
  let q := (2 : ℝ) • A + (-2 : ℝ) • B + (2 : ℝ) • I + E
  have hq : MemLp q 2 volume := ((hA.const_smul (2 : ℝ)).add (hB.const_smul (-2 : ℝ))).add
    (hI.const_smul (2 : ℝ)) |>.add hE
  have hqn : ‖hq.toLp q‖ ≤ 2 * D * (2 * (∑ j, |a j|) * ‖hg.toLp g‖) +
      2 * D * ‖hG.toLp G‖ + 2 * D * ‖hg.toLp g‖ + D * ‖hu.toLp u‖ := by
    have h0 := l2Norm_add_le (((hA.const_smul (2 : ℝ)).add (hB.const_smul (-2 : ℝ))).add (hI.const_smul (2 : ℝ))) hE
    have h1 := l2Norm_add_le ((hA.const_smul (2 : ℝ)).add (hB.const_smul (-2 : ℝ))) (hI.const_smul (2 : ℝ))
    have h2 := l2Norm_add_le (hA.const_smul (2 : ℝ)) (hB.const_smul (-2 : ℝ))
    have eA : ‖(hA.const_smul (2 : ℝ)).toLp ((2 : ℝ) • A)‖ = 2 * ‖hA.toLp A‖ := by
      rw [MemLp.toLp_const_smul (2 : ℝ) hA, norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    have eB : ‖(hB.const_smul (-2 : ℝ)).toLp ((-2 : ℝ) • B)‖ = 2 * ‖hB.toLp B‖ := by
      rw [MemLp.toLp_const_smul (-2 : ℝ) hB, norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num]
    have eI : ‖(hI.const_smul (2 : ℝ)).toLp ((2 : ℝ) • I)‖ = 2 * ‖hI.toLp I‖ := by
      rw [MemLp.toLp_const_smul (2 : ℝ) hI, norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    have hAv : ‖hA.toLp A‖ ≤ D * (2 * (∑ j, |a j|) * ‖hg.toLp g‖) :=
      hAb.trans (mul_le_mul_of_nonneg_left hvb hD)
    change ‖hq.toLp q‖ ≤ _
    change ‖hq.toLp q‖ ≤ _ at h0
    rw [eA, eB] at h2
    rw [eI] at h1
    linarith only [h0, h1, h2, hAv, hBb, hIb, hEb]
  let k := fun x => ψ x • g x + u x • gradient ψ x
  have hprod := CoulombSystems.isH1Gradient_mul_smooth hH1 hψ
    (fun x => (hb x).1) (fun x => (hb x).2.1)
  have hk : MemLp k 2 volume := hprod.2.1
  have hkw : HasWeakGradient (ψ * u) k := hprod.2.2
  have hkc : HasCompactSupport k := by
    have h1 : HasCompactSupport (fun x => ψ x • g x) := hc.smul_right
    have h2 : HasCompactSupport (fun x => u x • gradient ψ x) :=
      HasCompactSupport.smul_left (f := u) (CoulombSystems.LocalH1.hasCompactSupport_gradient hc)
    exact h1.add h2
  obtain ⟨hkg, hkgb⟩ := l2_norm_bound hg
    (hψ.continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable) hD
    (fun x => by change ‖ψ x • g x‖ ≤ _; rw [norm_smul, Real.norm_eq_abs]; exact
      mul_le_mul_of_nonneg_right (hb x).1 (norm_nonneg _))
  obtain ⟨hku, hkub⟩ := l2_norm_bound hu
    (hu.aestronglyMeasurable.smul (CoulombSystems.LocalH1.continuous_gradient hψ).aestronglyMeasurable) hD
    (fun x => by change ‖u x • gradient ψ x‖ ≤ _; rw [norm_smul]; exact (mul_le_mul_of_nonneg_left (hb x).2.1 (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hkn : ‖hk.toLp k‖ ≤ D * ‖hg.toLp g‖ + D * ‖hu.toLp u‖ :=
    (l2Norm_add_le hkg hku).trans (add_le_add hkgb hkub)
  have hdist : CoulombSystems.IsDistLaplacian (ψ * u) q := by
    refine ⟨hu2.locallyIntegrable (by norm_num), hq.locallyIntegrable (by norm_num), ?_⟩
    intro φ hφ
    have hfL := hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hgL := hg.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hj := cutoff_laplacian_pair hu hψ hc hφ.1 hφ.2.1
    have hx := weak_cross_pair hfL hgL hw hψ hφ.1 hφ.2.1
    have he := (heq (ψ * φ) (hψ.mul hφ.1) hc.mul_right
      (tsupport_mul_subset_left.trans hs)).2.2.2
    have eD : (∫ x, Δ (ψ * φ) x • u x) = (∫ x, u x * Δ (ψ * φ) x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by simp only [smul_eq_mul]; ring)
    have eA : (∫ x, (finiteCoulomb a R x * (ψ * φ) x) • u x) = (∫ x, A x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [A]; ring)
    have eB : (∫ x, (ψ * φ) x • G x) = (∫ x, B x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [B]; ring)
    rw [eD, eA, eB] at he
    simp only [smul_eq_mul] at he
    have eI : (∫ x, ⟪g x, gradient ψ x⟫_ℝ * φ x) = (∫ x, I x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [I]; rw [real_inner_comm])
    have eE : (∫ x, u x * (Δ ψ x * φ x)) = (∫ x, E x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [E]; ring)
    rw [eI, eE] at hx
    rw [eE] at hj
    have hφm := CoulombSystems.ProbeFree.test_memLp hφ
    have iA₀ : Integrable (fun x => A x * φ x) volume := hA.integrable_mul hφm
    have iB₀ : Integrable (fun x => B x * φ x) volume := hB.integrable_mul hφm
    have iI₀ : Integrable (fun x => I x * φ x) volume := hI.integrable_mul hφm
    have iA := iA₀.const_mul (2 : ℝ)
    have iB := iB₀.const_mul (-2 : ℝ)
    have iI := iI₀.const_mul (2 : ℝ)
    have iE : Integrable (fun x => E x * φ x) volume := hE.integrable_mul hφm
    have eqpoint : (fun x => q x * φ x) =
        (fun x => (2 * (A x * φ x) + (-2) * (B x * φ x) + 2 * (I x * φ x)) + E x * φ x) := by
      funext x
      dsimp [q]
      ring
    have hs0 := integral_add ((iA.add iB).add iI) iE
    have hs1 := integral_add (iA.add iB) iI
    have hs2 := integral_add iA iB
    simp only [Pi.add_apply] at hs0 hs1 hs2
    rw [eqpoint, hs0, hs1, hs2, integral_const_mul, integral_const_mul, integral_const_mul]
    linarith only [he, hj, hx]
  obtain ⟨d, hd⟩ := compact_h2_of_laplacian hu2 hk hkw hkc hq hdist
  refine ⟨d, hd.trans ?_⟩
  calc
    _ ≤ D * ‖hu.toLp u‖ + 12 * (D * ‖hg.toLp g‖ + D * ‖hu.toLp u‖) +
        9 * (2 * D * (2 * (∑ j, |a j|) * ‖hg.toLp g‖) + 2 * D * ‖hG.toLp G‖ +
          2 * D * ‖hg.toLp g‖ + D * ‖hu.toLp u‖) := by
      exact add_le_add (add_le_add hu2b (mul_le_mul_of_nonneg_left hkn (by norm_num)))
        (mul_le_mul_of_nonneg_left hqn (by norm_num))
    _ = _ := by ring

/-- Fixed geometry gives a constant before the whole-space representatives are
chosen. These representatives will be zero extensions of the local data. -/
theorem adjoint_interior_h2_global_real {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    (c₁ c₂ c : Phys) (r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁₂ : Metric.closedBall c₁ r₁ ⊆ Metric.ball c₂ r₂)
    (h₂ : Metric.closedBall c₂ r₂ ⊆ Metric.ball c r) :
    ∃ T : ℝ, 0 < T ∧ ∀ (f G : Phys → ℝ) (hf : MemLp f 2 volume)
      (hG : MemLp G 2 volume), HasHamiltonianOn (finiteCoulomb a R) f G (Metric.ball c r) →
      ∃ d : H2Data f (Metric.ball c₁ r₁), d.norm ≤ T * (‖hf.toLp f‖ + ‖hG.toLp G‖) := by
  obtain ⟨χ, hχ, hcχ, hsχ, hoχ, C, hC, hbχ⟩ := ball_cutoff hr₂ Metric.isOpen_ball h₂
  obtain ⟨ψ, hψ, hcψ, hsψ, hoψ, D, hD, hbψ⟩ := ball_cutoff hr₁ Metric.isOpen_ball h₁₂
  let S : ℝ := ∑ j, |a j|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  let α := 22 * D * C + (36 * S * D + 30 * D) * (4 * S * C + 4 * C)
  let β := (36 * S * D + 30 * D) * (2 * C) + 18 * D
  let T := α + β + 1
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  refine ⟨T, by dsimp [T]; positivity, ?_⟩
  intro f G hf hG heq
  obtain ⟨hu, hub⟩ := l2_cutoff hf hχ.continuous hC.le (fun x => (hbχ x).1)
  obtain ⟨g, hg, hw, hgb⟩ := coulomb_cutoff_h1 a R hf hG heq hχ hcχ hsχ hC.le hbχ
  have heq₂ : HasHamiltonianOn (finiteCoulomb a R) (χ * f) G (Metric.ball c₂ r₂) := by
    apply (heq.restrict (Metric.ball_subset_closedBall.trans h₂)).congr
    · intro x hx
      simp only [Pi.mul_apply, hoχ x (Metric.ball_subset_closedBall hx), one_mul]
    · intro _ _
      rfl
  obtain ⟨d₂, hd₂⟩ := coulomb_cutoff_h2 a R hu hg hw hG heq₂ hψ hcψ hsψ hD.le hbψ
  let ds := d₂.restrict Metric.isOpen_ball (Set.subset_univ (Metric.ball c₁ r₁))
  have ha : (ψ * (χ * f)) =ᵐ[volume.restrict (Metric.ball c₁ r₁)] f := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hx₂ := h₁₂ (Metric.ball_subset_closedBall hx)
    simp only [Pi.mul_apply, hoψ x (Metric.ball_subset_closedBall hx),
      hoχ x (Metric.ball_subset_closedBall hx₂), one_mul]
  let d := ds.congr_ae ha
  refine ⟨d, ?_⟩
  have hdn : d.norm ≤ d₂.norm := (ds.congr_ae_norm ha).le.trans (d₂.restrict_norm_le _ _)
  have hcoef : 0 ≤ 36 * S * D + 30 * D := by positivity
  have hbound : d₂.norm ≤ α * ‖hf.toLp f‖ + β * ‖hG.toLp G‖ := by
    calc
      _ ≤ 22 * D * (C * ‖hf.toLp f‖) + (36 * S * D + 30 * D) *
          (2 * C * ‖hG.toLp G‖ + (4 * S * C + 4 * C) * ‖hf.toLp f‖) +
          18 * D * ‖hG.toLp G‖ := by
        exact hd₂.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hub (by positivity))
          (mul_le_mul_of_nonneg_left hgb hcoef)) le_rfl)
      _ = _ := by dsimp [α, β]; ring
  refine hdn.trans (hbound.trans ?_)
  dsimp [T]
  nlinarith [mul_nonneg hα (norm_nonneg (hG.toLp G)),
    mul_nonneg hβ (norm_nonneg (hf.toLp f)), norm_nonneg (hf.toLp f), norm_nonneg (hG.toLp G)]

/-- Zero extension changes neither the local L² norm nor the equation inside
the ball; hence the real interior estimate imposes no global assumption. -/
theorem adjoint_interior_h2_real {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    (c₁ c₂ c : Phys) (r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁₂ : Metric.closedBall c₁ r₁ ⊆ Metric.ball c₂ r₂)
    (h₂ : Metric.closedBall c₂ r₂ ⊆ Metric.ball c r) :
    ∃ T : ℝ, 0 < T ∧ ∀ (f G : Phys → ℝ)
      (hf : MemLp f 2 (volume.restrict (Metric.ball c r)))
      (hG : MemLp G 2 (volume.restrict (Metric.ball c r))),
      HasHamiltonianOn (finiteCoulomb a R) f G (Metric.ball c r) →
      ∃ d : H2Data f (Metric.ball c₁ r₁), d.norm ≤ T * (‖hf.toLp f‖ + ‖hG.toLp G‖) := by
  obtain ⟨T, hT, hbound⟩ := adjoint_interior_h2_global_real a R c₁ c₂ c r₁ r₂ r hr₁ hr₂ h₁₂ h₂
  refine ⟨T, hT, ?_⟩
  intro f G hf hG heq
  let K := Metric.ball c r
  let f₀ := K.indicator f
  let G₀ := K.indicator G
  have hK : MeasurableSet K := Metric.isOpen_ball.measurableSet
  have hf₀ : MemLp f₀ 2 volume := (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hf
  have hG₀ : MemLp G₀ 2 volume := (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hG
  have heq₀ : HasHamiltonianOn (finiteCoulomb a R) f₀ G₀ K := heq.congr
    (fun x hx => (Set.indicator_of_mem hx f).symm) (fun x hx => (Set.indicator_of_mem hx G).symm)
  obtain ⟨d₀, hd₀⟩ := hbound f₀ G₀ hf₀ hG₀ heq₀
  have ha : f₀ =ᵐ[volume.restrict (Metric.ball c₁ r₁)] f := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact Set.indicator_of_mem (h₂ (Metric.ball_subset_closedBall (h₁₂ (Metric.ball_subset_closedBall hx)))) f
  refine ⟨d₀.congr_ae ha, ?_⟩
  rw [H2Data.congr_ae_norm]
  have ef : ‖hf₀.toLp f₀‖ = ‖hf.toLp f‖ := by
    simp only [Lp.norm_toLp]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  have eG : ‖hG₀.toLp G₀‖ = ‖hG.toLp G‖ := by
    simp only [Lp.norm_toLp]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  rwa [ef, eG] at hd₀

/-- Interior H² for complex scalar readouts of the bare finite Coulomb
Hamiltonian h=−Δ/2+v. The positive constant depends only on the fixed geometry,
charges and centres and is quantified before F and hF. No boundary data occur. -/
theorem adjoint_interior_h2 {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    (c₁ c₂ c : Phys) (r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁₂ : Metric.closedBall c₁ r₁ ⊆ Metric.ball c₂ r₂)
    (h₂ : Metric.closedBall c₂ r₂ ⊆ Metric.ball c r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F hF : Phys → ℂ)
      (hF₂ : MemLp F 2 (volume.restrict (Metric.ball c r)))
      (hhF₂ : MemLp hF 2 (volume.restrict (Metric.ball c r))),
      HasHamiltonianOn (finiteCoulomb a R) F hF (Metric.ball c r) →
      MemH2On F (Metric.ball c₁ r₁) ∧
        h2NormOn F (Metric.ball c₁ r₁) ≤ C * (‖hF₂.toLp F‖ + ‖hhF₂.toLp hF‖) := by
  obtain ⟨T, hT, hreal⟩ := adjoint_interior_h2_real a R c₁ c₂ c r₁ r₂ r hr₁ hr₂ h₁₂ h₂
  refine ⟨2 * T, by positivity, ?_⟩
  intro F hF hF₂ hhF₂ heq
  have hFr := hF₂.continuousLinearMap_comp Complex.reCLM
  have hFi := hF₂.continuousLinearMap_comp Complex.imCLM
  have hGr := hhF₂.continuousLinearMap_comp Complex.reCLM
  have hGi := hhF₂.continuousLinearMap_comp Complex.imCLM
  obtain ⟨dr, hdr⟩ := hreal _ _ hFr hGr (heq.map Complex.reCLM)
  obtain ⟨di, hdi⟩ := hreal _ _ hFi hGi (heq.map Complex.imCLM)
  have hFrn : ‖hFr.toLp _‖ ≤ ‖hF₂.toLp F‖ := by
    simpa only [Complex.reCLM_norm, one_mul] using norm_toLp_map_le hF₂ Complex.reCLM
  have hFin : ‖hFi.toLp _‖ ≤ ‖hF₂.toLp F‖ := by
    simpa only [Complex.imCLM_norm, one_mul] using norm_toLp_map_le hF₂ Complex.imCLM
  have hGrn : ‖hGr.toLp _‖ ≤ ‖hhF₂.toLp hF‖ := by
    simpa only [Complex.reCLM_norm, one_mul] using norm_toLp_map_le hhF₂ Complex.reCLM
  have hGin : ‖hGi.toLp _‖ ≤ ‖hhF₂.toLp hF‖ := by
    simpa only [Complex.imCLM_norm, one_mul] using norm_toLp_map_le hhF₂ Complex.imCLM
  let Lr := Complex.ofRealCLM
  let Li := ContinuousLinearMap.toSpanSingleton ℝ Complex.I
  let d₀ := (dr.map Lr).add (di.map Li)
  have her : ‖Lr‖ = 1 := Complex.ofRealCLM_norm
  have hei : ‖Li‖ = 1 := by simp [Li]
  have hfun : ((fun x => Lr (Complex.reCLM (F x))) +
      (fun x => Li (Complex.imCLM (F x)))) = F := by
    funext x
    simpa [Lr, Li] using Complex.re_add_im (F x)
  have ha : ((fun x => Lr (Complex.reCLM (F x))) +
      (fun x => Li (Complex.imCLM (F x)))) =ᵐ[volume.restrict (Metric.ball c₁ r₁)] F :=
    ae_of_all _ (fun x => congrFun hfun x)
  let d := d₀.congr_ae ha
  refine ⟨⟨d⟩, (h2NormOn_le d).trans ?_⟩
  have hmapr : (dr.map Lr).norm ≤ dr.norm := by
    simpa only [her, one_mul] using dr.map_norm_le Lr
  have hmapi : (di.map Li).norm ≤ di.norm := by
    simpa only [hei, one_mul] using di.map_norm_le Li
  have hd : d.norm ≤ dr.norm + di.norm := by
    rw [H2Data.congr_ae_norm]
    exact (H2Data.add_norm_le _ _).trans (add_le_add hmapr hmapi)
  have hrb := hdr.trans (mul_le_mul_of_nonneg_left (add_le_add hFrn hGrn) hT.le)
  have hib := hdi.trans (mul_le_mul_of_nonneg_left (add_le_add hFin hGin) hT.le)
  linarith only [hd, hrb, hib]

end ThermalCrystals.AdjointCoulomb

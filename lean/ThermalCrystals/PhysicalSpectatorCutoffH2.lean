import ThermalCrystals.AdjointCoulombRegularity

/-! # Whole-space H² of a cut-off Coulomb adjoint readout

`adjoint_interior_h2` gives interior H² data on a ball. The Gagliardo–Nirenberg
input `SpectatorInterpolation` needs H² data on the whole space. This file
returns the whole-space data of `ψ F` for one fixed smooth cutoff `ψ`, equal to
one on the inner closed ball, with a constant fixed before `F`. The proof is
the same two-cutoff argument as `adjoint_interior_h2_global_real`, kept at the
whole-space level instead of restricting at the end. No boundary values of `F`
enter.
-/

open MeasureTheory Filter Topology Set InnerProductSpace Metric
open scoped ContDiff ENNReal InnerProductSpace Laplacian
noncomputable section
namespace ThermalCrystals.AdjointCoulomb
open RealAnalysis.C2WeakGradient

/-- Real whole-space cutoff estimate with zero extension built in. -/
theorem adjoint_cutoff_h2_real {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    (c : Phys) (r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁₂ : closedBall c r₁ ⊆ ball c r₂) (h₂ : closedBall c r₂ ⊆ ball c r) :
    ∃ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball c r₂ ∧
      (∀ x ∈ closedBall c r₁, ψ x = 1) ∧ ∃ D : ℝ, 0 < D ∧ (∀ x, |ψ x| ≤ D) ∧
      ∃ T : ℝ, 0 < T ∧ ∀ (f G : Phys → ℝ) (hf : MemLp f 2 (volume.restrict (ball c r)))
        (hG : MemLp G 2 (volume.restrict (ball c r))),
        HasHamiltonianOn (finiteCoulomb a R) f G (ball c r) →
        ∃ d : H2Data (ψ * f) univ, d.norm ≤ T * (‖hf.toLp f‖ + ‖hG.toLp G‖) := by
  obtain ⟨χ, hχ, hcχ, hsχ, hoχ, C, hC, hbχ⟩ := ball_cutoff hr₂ isOpen_ball h₂
  obtain ⟨ψ, hψ, hcψ, hsψ, hoψ, D, hD, hbψ⟩ := ball_cutoff hr₁ isOpen_ball h₁₂
  refine ⟨ψ, hψ, hcψ, hsψ, hoψ, D, hD, fun x => (hbψ x).1, ?_⟩
  let S : ℝ := ∑ j, |a j|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  let α := 22 * D * C + (36 * S * D + 30 * D) * (4 * S * C + 4 * C)
  let β := (36 * S * D + 30 * D) * (2 * C) + 18 * D
  let T := α + β + 1
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  refine ⟨T, by dsimp [T]; positivity, ?_⟩
  intro f G hfr hGr heqr
  let K := ball c r
  have hK : MeasurableSet K := isOpen_ball.measurableSet
  let f₀ := K.indicator f
  let G₀ := K.indicator G
  have hf : MemLp f₀ 2 volume := (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hfr
  have hG : MemLp G₀ 2 volume := (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hGr
  have heq : HasHamiltonianOn (finiteCoulomb a R) f₀ G₀ K := heqr.congr
    (fun x hx => (Set.indicator_of_mem hx f).symm) (fun x hx => (Set.indicator_of_mem hx G).symm)
  have ef : ‖hf.toLp f₀‖ = ‖hfr.toLp f‖ := by
    simp only [Lp.norm_toLp]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  have eG : ‖hG.toLp G₀‖ = ‖hGr.toLp G‖ := by
    simp only [Lp.norm_toLp]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  obtain ⟨hu, hub⟩ := l2_cutoff hf hχ.continuous hC.le (fun x => (hbχ x).1)
  obtain ⟨g, hg, hw, hgb⟩ := coulomb_cutoff_h1 a R hf hG heq hχ hcχ hsχ hC.le hbχ
  have heq₂ : HasHamiltonianOn (finiteCoulomb a R) (χ * f₀) G₀ (ball c r₂) := by
    apply (heq.restrict (ball_subset_closedBall.trans h₂)).congr
    · intro x hx
      simp only [Pi.mul_apply, hoχ x (ball_subset_closedBall hx), one_mul]
    · intro _ _
      rfl
  obtain ⟨d₂, hd₂⟩ := coulomb_cutoff_h2 a R hu hg hw hG heq₂ hψ hcψ hsψ hD.le hbψ
  have hpt : (ψ * (χ * f₀)) = ψ * f := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · have hx₂ := hsψ hx
      have hxK : x ∈ K := h₂ (ball_subset_closedBall hx₂)
      simp only [Pi.mul_apply, hoχ x (ball_subset_closedBall hx₂), one_mul, f₀,
        Set.indicator_of_mem hxK]
    · simp only [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  let d := d₂.congr_ae (ae_of_all _ (congrFun hpt))
  refine ⟨d, ?_⟩
  rw [show d.norm = d₂.norm from H2Data.congr_ae_norm _ _]
  have hcoef : 0 ≤ 36 * S * D + 30 * D := by positivity
  have hbound : d₂.norm ≤ α * ‖hf.toLp f₀‖ + β * ‖hG.toLp G₀‖ := by
    calc
      _ ≤ 22 * D * (C * ‖hf.toLp f₀‖) + (36 * S * D + 30 * D) *
          (2 * C * ‖hG.toLp G₀‖ + (4 * S * C + 4 * C) * ‖hf.toLp f₀‖) +
          18 * D * ‖hG.toLp G₀‖ := by
        exact hd₂.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hub (by positivity))
          (mul_le_mul_of_nonneg_left hgb hcoef)) le_rfl)
      _ = _ := by dsimp [α, β]; ring
  rw [ef, eG] at hbound
  refine hbound.trans ?_
  dsimp [T]
  nlinarith [mul_nonneg hα (norm_nonneg (hGr.toLp G)),
    mul_nonneg hβ (norm_nonneg (hfr.toLp f)), norm_nonneg (hfr.toLp f), norm_nonneg (hGr.toLp G)]

/-- **Whole-space H² of the cut-off complex readout.** One smooth cutoff `ψ`,
equal to one on `closedBall c r₁` and supported in `ball c r`, and one constant
serve every local L² solution of `(−Δ/2 + v) F = G` on `ball c r`, where `v` is
a finite sum of bare Coulomb poles. -/
theorem adjoint_cutoff_h2 {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    (c : Phys) (r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁₂ : closedBall c r₁ ⊆ ball c r₂) (h₂ : closedBall c r₂ ⊆ ball c r) :
    ∃ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball c r ∧
      (∀ x ∈ closedBall c r₁, ψ x = 1) ∧ ∃ D : ℝ, 0 < D ∧ (∀ x, |ψ x| ≤ D) ∧
      ∃ T : ℝ, 0 < T ∧ ∀ (F G : Phys → ℂ) (hF : MemLp F 2 (volume.restrict (ball c r)))
        (hG : MemLp G 2 (volume.restrict (ball c r))),
        HasHamiltonianOn (finiteCoulomb a R) F G (ball c r) →
        ∃ d : H2Data (fun x => (ψ x : ℂ) * F x) univ,
          d.norm ≤ T * (‖hF.toLp F‖ + ‖hG.toLp G‖) := by
  obtain ⟨ψ, hψ, hcψ, hsψ, hoψ, D, hD, hbψ, T, hT, hreal⟩ :=
    adjoint_cutoff_h2_real a R c r₁ r₂ r hr₁ hr₂ h₁₂ h₂
  refine ⟨ψ, hψ, hcψ, hsψ.trans (ball_subset_closedBall.trans h₂), hoψ, D, hD, hbψ,
    2 * T, by positivity, ?_⟩
  intro F G hF hG heq
  have hFr := hF.continuousLinearMap_comp Complex.reCLM
  have hFi := hF.continuousLinearMap_comp Complex.imCLM
  have hGr := hG.continuousLinearMap_comp Complex.reCLM
  have hGi := hG.continuousLinearMap_comp Complex.imCLM
  obtain ⟨dr, hdr⟩ := hreal _ _ hFr hGr (heq.map Complex.reCLM)
  obtain ⟨di, hdi⟩ := hreal _ _ hFi hGi (heq.map Complex.imCLM)
  have hFrn : ‖hFr.toLp _‖ ≤ ‖hF.toLp F‖ := by
    simpa only [Complex.reCLM_norm, one_mul] using norm_toLp_map_le hF Complex.reCLM
  have hFin : ‖hFi.toLp _‖ ≤ ‖hF.toLp F‖ := by
    simpa only [Complex.imCLM_norm, one_mul] using norm_toLp_map_le hF Complex.imCLM
  have hGrn : ‖hGr.toLp _‖ ≤ ‖hG.toLp G‖ := by
    simpa only [Complex.reCLM_norm, one_mul] using norm_toLp_map_le hG Complex.reCLM
  have hGin : ‖hGi.toLp _‖ ≤ ‖hG.toLp G‖ := by
    simpa only [Complex.imCLM_norm, one_mul] using norm_toLp_map_le hG Complex.imCLM
  let Lr := Complex.ofRealCLM
  let Li := ContinuousLinearMap.toSpanSingleton ℝ Complex.I
  let d₀ := (dr.map Lr).add (di.map Li)
  have her : ‖Lr‖ = 1 := Complex.ofRealCLM_norm
  have hei : ‖Li‖ = 1 := by simp [Li]
  have hfun : ((fun x => Lr ((ψ * fun y => Complex.reCLM (F y)) x)) +
      (fun x => Li ((ψ * fun y => Complex.imCLM (F y)) x))) = fun x => (ψ x : ℂ) * F x := by
    funext x
    have hx := Complex.re_add_im (F x)
    simp only [Pi.add_apply, Pi.mul_apply, Lr, Li, Complex.ofRealCLM_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.real_smul]
    push_cast
    conv_rhs => rw [← hx]
    ring
  let d := d₀.congr_ae (ae_of_all _ (congrFun hfun))
  refine ⟨d, ?_⟩
  have hmapr : (dr.map Lr).norm ≤ dr.norm := by
    simpa only [her, one_mul] using dr.map_norm_le Lr
  have hmapi : (di.map Li).norm ≤ di.norm := by
    simpa only [hei, one_mul] using di.map_norm_le Li
  have hd : d.norm ≤ dr.norm + di.norm := by
    rw [show d.norm = d₀.norm from H2Data.congr_ae_norm _ _]
    exact (H2Data.add_norm_le _ _).trans (add_le_add hmapr hmapi)
  have hrb := hdr.trans (mul_le_mul_of_nonneg_left (add_le_add hFrn hGrn) hT.le)
  have hib := hdi.trans (mul_le_mul_of_nonneg_left (add_le_add hFin hGin) hT.le)
  linarith only [hd, hrb, hib]

end ThermalCrystals.AdjointCoulomb

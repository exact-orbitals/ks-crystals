import ThermalCrystals.Ground.TheoremJTestedEqLiftPolar
import ThermalCrystals.Ground.AxisBootstrapRescale
import ThermalCrystals.Ground.AxisBootstrapHarmonic

/-! # The degree lift of a weak Poisson equation

A weak equation `-ΔU/2 = G` on the physical chart ball `B_ρ ⊂ ℝ³ × ℝ³` lifts, degree by degree,
to the joint chart ball `B_ρ ⊂ ℝ^{2d+3} × ℝ³`: the lifts
`‖X‖^{-d} [U(·, y)]_{d,a}(‖X‖)` and `‖X‖^{-d} [G(·, y)]_{d,a}(‖X‖)` satisfy the same weak
equation. A chart test is first averaged over the rotations of `X`; the averaged test is
transferred to the physical test `χ(ι x, y) Y_{d,a}(x)`, whose chart Laplacian is the
transferred chart Laplacian; polar coordinates in both charts identify the two pairings up to
the same constant.
-/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ContDiff

namespace ThermalCrystals.Ground.AxisBootstrap

/-- A weak Poisson equation sees only the classes of its data on the domain. -/
theorem WeakPoissonOn.congr_ae {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (Chart d)} {u u' f f' : Chart d → E} (hu : u =ᵐ[volume.restrict Ω] u')
    (hf : f =ᵐ[volume.restrict Ω] f') : WeakPoissonOn Ω u f ↔ WeakPoissonOn Ω u' f' := by
  have hl (φ : Chart d → ℝ) : (∫ z in Ω, laplacian φ z • u z) = ∫ z in Ω, laplacian φ z • u' z :=
    integral_congr_ae (hu.mono fun z h => by dsimp only; rw [h])
  have hr (φ : Chart d → ℝ) : (∫ z in Ω, φ z • f z) = ∫ z in Ω, φ z • f' z :=
    integral_congr_ae (hf.mono fun z h => by dsimp only; rw [h])
  constructor
  · intro h φ h1 h2 h3
    rw [← hl, ← hr]
    exact h φ h1 h2 h3
  · intro h φ h1 h2 h3
    rw [hl, hr]
    exact h φ h1 h2 h3

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The polar constant `(2d+3) |B^{2d+3}|` of the first factor of the joint chart. -/
def liftConst (d : ℕ) : ℝ :=
  (Module.finrank ℝ (Dim (2*d+1)) : ℝ) * volume.real (ball (0 : Dim (2*d+1)) 1)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Polar coordinates in `ℝ^{2d+3}` for a radial Bochner integrand. -/
theorem integral_fun_norm_lift [NormedSpace ℝ H] (f : ℝ → H) :
    ∫ X : Dim (2*d+1), f ‖X‖ = liftConst d • ∫ r in Ioi (0 : ℝ), r ^ (2*d+2) • f r := by
  have hdim : Module.finrank ℝ (Dim (2*d+1)) - 1 = 2*d+2 := by simp
  rw [integral_fun_norm_addHaar volume f, liftConst, hdim, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- **Polar identity.** For a compactly supported continuous test `K` on the joint ball that is
radial in its first factor, pairing with the lift is the physical pairing with the transferred
test, up to `liftConst d`. -/
theorem setIntegral_smul_degreeLift {ρ : ℝ} {K : Chart d → ℝ} (hK : Continuous K)
    (hKc : HasCompactSupport K) (hKs : ∀ z, z ∉ ball (0 : Chart d) ρ → K z = 0)
    (rad : ∀ (X X' : Dim (2*d+1)) (y : Dim 1), ‖X‖ = ‖X'‖ → K (X, y) = K (X', y))
    (a : Fin (2*d+1)) {V : Phys × Phys → H} (hV : IntegrableOn V (ball (0 : Chart 0) ρ)) :
    ∫ z in ball (0 : Chart d) ρ, K z • degreeLift d a V z =
      liftConst d • ∫ p in ball (0 : Chart 0) ρ, liftTest d a K p • V p := by
  set Ωd := ball (0 : Chart d) ρ
  set Ω0 := ball (0 : Chart 0) ρ
  set W := Ω0.indicator V with hWdef
  have hW : Integrable W := hV.integrable_indicator measurableSet_ball
  have hLW : IntegrableOn (degreeLift d a W) Ωd := integrableOn_degreeLift hW.integrableOn a
  obtain ⟨MK, hMK⟩ := hKc.exists_bound_of_continuous hK
  obtain ⟨MY, hMY⟩ := (isCompact_closedBall (0 : Phys) ρ).exists_bound_of_continuousOn
    (continuous_sphHarm d a).continuousOn
  have eL : ∫ z in Ωd, K z • degreeLift d a V z = ∫ z, K z • degreeLift d a W z := by
    refine (setIntegral_congr_fun measurableSet_ball fun z hz => ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_)
    · rw [degreeLift_indicator a hz]
    · rw [hKs z hz, zero_smul]
  have eR : ∫ p in Ω0, liftTest d a K p • V p = ∫ p, liftTest d a K p • W p := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_congr_ae (ae_of_all _ fun p => indicator_smul_apply Ω0 _ V p)
  have hIL : Integrable (fun z => K z • degreeLift d a W z) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_
      fun z hz => by rw [hKs z hz, zero_smul]
    exact hLW.bdd_smul (𝕜 := ℝ) (φ := K) MK hK.aestronglyMeasurable (ae_of_all _ hMK)
  have hcont : Continuous (liftTest d a K) :=
    (hK.comp (tagJoin d).continuous).mul ((continuous_sphHarm d a).comp continuous_fst)
  have hIR : Integrable (fun p => liftTest d a K p • W p) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ω0) ?_ fun p hp => by
      simp only [W, indicator_of_notMem hp, smul_zero]
    refine hW.integrableOn.bdd_smul (𝕜 := ℝ) (φ := liftTest d a K) (MK * MY)
      hcont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun p hp => ?_))
    have h1 : p.1 ∈ closedBall (0 : Phys) ρ := by
      rw [mem_closedBall_zero_iff]
      exact (norm_fst_le p).trans (mem_ball_zero_iff.1 hp).le
    rw [liftTest, norm_mul]
    exact mul_le_mul (hMK _) (hMY _ h1) (norm_nonneg _) ((norm_nonneg _).trans (hMK (tagJoin d p)))
  let e0 : Dim (2*d+1) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let f : Phys → ℝ → H := fun y r =>
    K (r • e0, y) • ((r⁻¹ ^ d) • angCoeff ⟨d, a⟩ (fun x => W (x, y)) r)
  have hLy (y : Dim 1) : ∫ X : Dim (2*d+1), K (X, y) • degreeLift d a W (X, y) =
      liftConst d • ∫ r in Ioi (0 : ℝ), r ^ (2*d+2) • f y r := by
    rw [← integral_fun_norm_lift]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    show K (X, y) • degreeLift d a W (X, y) = f y ‖X‖
    rw [rad X (‖X‖ • e0) y (by rw [norm_smul, norm_norm, he0, mul_one])]
    rfl
  have hRy : ∀ᵐ y ∂(volume : Measure Phys), ∫ x : Phys, liftTest d a K (x, y) • W (x, y) =
      ∫ r in Ioi (0 : ℝ), r ^ (2*d+2) • f y r := by
    filter_upwards [hIR.prod_left_ae] with y hy
    rw [integral_polar hy]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    have hslice (θ : sphere (0 : Phys) 1) :
        liftTest d a K (r • (θ : Phys), y) • W (r • (θ : Phys), y) =
          (K (r • e0, y) * r ^ d) • (Yk ⟨d, a⟩ θ • W (r • (θ : Phys), y)) := by
      have hn : ‖tagEmbed d (r • (θ : Phys))‖ = ‖r • e0‖ := by
        rw [norm_tagEmbed, norm_smul, norm_smul, norm_eq_of_mem_sphere θ, he0]
      simp only [liftTest, tagJoin_apply]
      rw [rad _ _ y hn, sphHarm_smul, smul_smul]
      congr 1
      ring
    calc r ^ 2 • ∫ θ, liftTest d a K (r • (θ : Phys), y) • W (r • (θ : Phys), y) ∂sphMeasure
        = r ^ 2 • ((K (r • e0, y) * r ^ d) • angCoeff ⟨d, a⟩ (fun x => W (x, y)) r) := by
          simp only [hslice]
          rw [integral_smul]
          rfl
      _ = r ^ (2*d+2) • f y r := by
          simp only [f, smul_smul]
          congr 1
          rw [show r ^ (2*d+2) * (K (r • e0, y) * r⁻¹ ^ d) =
            (r * r⁻¹) ^ d * (r ^ 2 * (K (r • e0, y) * r ^ d)) by ring,
            mul_inv_cancel₀ hr0.ne', one_pow, one_mul]
  have hR : (∫ p : Chart 0, liftTest d a K p • W p) =
      ∫ y : Dim 1, ∫ x : Dim (2*0+1), liftTest d a K (x, y) • W (x, y) :=
    integral_prod_symm (μ := volume) (ν := volume) _ hIR
  rw [eL, eR, Measure.volume_eq_prod, integral_prod_symm _ hIL, hR, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hRy] with y hy
  rw [hLy y, hy]

/-- The lift of data integrable on the physical ball is integrable on the joint ball. -/
theorem integrableOn_degreeLift' {ρ : ℝ} {U : Phys × Phys → ℂ}
    (hU : IntegrableOn U (ball (0 : Chart 0) ρ)) (a : Fin (2 * d + 1)) :
    IntegrableOn (degreeLift d a U) (ball (0 : Chart d) ρ) :=
  integrableOn_degreeLift hU a

/-- **Degree lift of a weak Poisson equation.** If `-ΔU/2 = G` weakly on the physical chart
ball, then the degree-`(d,a)` lifts satisfy the same weak equation on the joint chart ball. -/
theorem weakPoissonOn_degreeLift {ρ : ℝ} {U G : Phys × Phys → H}
    (hU : IntegrableOn U (ball (0 : Chart 0) ρ)) (hG : IntegrableOn G (ball (0 : Chart 0) ρ))
    (h : WeakPoissonOn (ball (0 : Chart 0) ρ) U G) (d : ℕ) (a : Fin (2 * d + 1)) :
    WeakPoissonOn (ball (0 : Chart d) ρ) (degreeLift d a U) (degreeLift d a G) := by
  intro φ hφ hc hsub
  set χ := xAverage φ with hχdef
  have hχ : ContDiff ℝ ∞ χ := xAverage_contDiff hφ
  obtain ⟨hχc, hχs⟩ := xAverage_tsupport hc hsub
  have hχr : ∀ (X X' : Dim (2*d+1)) (y : Dim 1), ‖X‖ = ‖X'‖ → χ (X, y) = χ (X', y) :=
    fun X X' y hX => xAverage_radial φ hX y
  have hΔφ : ContDiff ℝ ∞ (laplacian φ) := cartesianLaplacian_smooth hφ
  have hΔφc : HasCompactSupport (laplacian φ) :=
    hc.mono' ((subset_tsupport _).trans (laplacian_tsupport φ))
  have hΔχ : ContDiff ℝ ∞ (laplacian χ) := cartesianLaplacian_smooth hχ
  have hΔχc : HasCompactSupport (laplacian χ) :=
    hχc.mono' ((subset_tsupport _).trans (laplacian_tsupport χ))
  have hΔχs (z : Chart d) (hz : z ∉ ball (0 : Chart d) ρ) : laplacian χ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (hχs (laplacian_tsupport χ h))
  have hχs' (z : Chart d) (hz : z ∉ ball (0 : Chart d) ρ) : χ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (hχs h)
  have hΔχr : ∀ (X X' : Dim (2*d+1)) (y : Dim 1), ‖X‖ = ‖X'‖ →
      laplacian χ (X, y) = laplacian χ (X', y) := fun X X' y hX => by
    rw [hχdef, laplacian_xAverage hφ, laplacian_xAverage hφ]
    exact xAverage_radial _ hX y
  have hLU := integrableOn_degreeLift hU a
  have hLG := integrableOn_degreeLift hG a
  obtain ⟨hψc, hψs⟩ := liftTest_tsupport a hχc hχs
  have hψ := h (liftTest d a χ) (liftTest_contDiff a hχ) hψc hψs
  have hnull : ∀ᵐ p ∂(volume.restrict (ball (0 : Chart 0) ρ)), p.1 ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have h0 : (volume : Measure (Chart 0)) ({0} ×ˢ univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
    exact fun h1 => hp ⟨h1, mem_univ _⟩
  have eΔ : ∫ p in ball (0 : Chart 0) ρ, liftTest d a (laplacian χ) p • U p =
      ∫ p in ball (0 : Chart 0) ρ, laplacian (liftTest d a χ) p • U p := by
    refine integral_congr_ae ?_
    filter_upwards [hnull] with p hp
    rw [laplacian_liftTest a hχ hχr hp]
    rfl
  calc ∫ z in ball (0 : Chart d) ρ, laplacian φ z • degreeLift d a U z
      = ∫ z in ball (0 : Chart d) ρ, laplacian χ z • degreeLift d a U z := by
        rw [← setIntegral_xAverage_smul hΔφ.continuous hΔφc hLU
          (fun X X' y hX => degreeLift_radial a U hX y)]
        exact integral_congr_ae (ae_of_all _ fun z => by
          dsimp only; rw [hχdef, laplacian_xAverage hφ])
    _ = liftConst d • ∫ p in ball (0 : Chart 0) ρ, laplacian (liftTest d a χ) p • U p := by
        rw [setIntegral_smul_degreeLift hΔχ.continuous hΔχc hΔχs hΔχr a hU, eΔ]
    _ = (-2 : ℝ) • (liftConst d • ∫ p in ball (0 : Chart 0) ρ, liftTest d a χ p • G p) := by
        rw [hψ, smul_comm]
    _ = (-2 : ℝ) • ∫ z in ball (0 : Chart d) ρ, χ z • degreeLift d a G z := by
        rw [setIntegral_smul_degreeLift hχ.continuous hχc hχs' hχr a hG]
    _ = (-2 : ℝ) • ∫ z in ball (0 : Chart d) ρ, φ z • degreeLift d a G z := by
        rw [setIntegral_xAverage_smul hφ.continuous hc hLG
          (fun X X' y hX => degreeLift_radial a G hX y)]

end ThermalCrystals.Ground.AxisBootstrap

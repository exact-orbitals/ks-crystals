import ThermalCrystals.Ground.CornerParentAxis
import ThermalCrystals.Ground.CornerParentBounds

/-!
# The corner parent: assembly from Theorem J and the equation of `F·D_v + S`

Given Theorem J (`cornerParent_theoremJ`) and the distributional equation of `F·D_v + S` on the
chart ball (node S2d.1, the hypothesis `hΦ` below), this file proves:

* `cornerParent_remainder_weakPoisson_of_subtraction` (S2d.2): the equation of
  `W = a − F·D_v − S`;
* `cornerParent_remainder_axis` (S2d.5): `W(0, y) = ζ (u·y) s⁵/360`;
* `cornerParent_remainder_littleO_of_subtraction` (S2d.6): `W = o(T⁶)`;
* `cornerParent_dipole_eq_zero_of_subtraction`: `u = 0` and `δ₀ = 0`;
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

variable {k : ℕ}

private theorem pole_fst_measurable :
    Measurable (fun z : Chart k => pole (2*k+1) z.1) := by
  unfold pole; fun_prop

private theorem pole_snd_measurable :
    Measurable (fun z : Chart k => pole 1 z.2) := by
  unfold pole; fun_prop

/-- A continuous function times the two Coulomb poles is locally integrable on an open set. -/
theorem cornerParent_poleSmul_locallyIntegrableOn {Ω : Set (Chart k)} (hΩ : IsOpen Ω)
    (Z ζ : ℝ) {g : Chart k → ℂ} (hg : ContinuousOn g Ω) :
    LocallyIntegrableOn (fun z => (Z * pole (2*k+1) z.1 + ζ * pole 1 z.2) • g z) Ω := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hsub : closedBall x (ε/2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (ε/2)).exists_bound_of_continuousOn (hg.mono hsub)
  refine ⟨ball x (ε/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hε)), ?_⟩
  have hpoles := (poles_integrableOn x (ε/2)).const_mul ((|Z|+|ζ|) * M)
  refine hpoles.mono' ?_ ?_
  · refine (((pole_fst_measurable.const_mul Z).add
      (pole_snd_measurable.const_mul ζ)).aestronglyMeasurable).smul ?_
    exact (hg.mono (ball_subset_closedBall.trans hsub)).aestronglyMeasurable measurableSet_ball
  · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
    have hX := pole_nonneg (2*k+1) z.1
    have hY := pole_nonneg 1 z.2
    have hv : |Z * pole (2*k+1) z.1 + ζ * pole 1 z.2| ≤ (|Z|+|ζ|) * poles z := by
      refine (abs_add_le ..).trans ?_
      simp only [abs_mul, abs_of_nonneg hX, abs_of_nonneg hY, poles]
      nlinarith [mul_nonneg (abs_nonneg Z) hY, mul_nonneg (abs_nonneg ζ) hX]
    have hgz := hM z (ball_subset_closedBall hz)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hgz
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ ((|Z|+|ζ|) * poles z) * M := mul_le_mul hv hgz (norm_nonneg _) (mul_nonneg (by positivity) (poles_nonneg z))
      _ = _ := by ring

/-- The weak Poisson equation is linear on an open set, for locally integrable data. -/
theorem cornerParent_weakPoisson_sub {Ω : Set (Chart k)} (hΩ : IsOpen Ω)
    {u₁ u₂ f₁ f₂ : Chart k → ℂ} (h₁ : WeakPoissonOn Ω u₁ f₁) (h₂ : WeakPoissonOn Ω u₂ f₂)
    (iu₁ : LocallyIntegrableOn u₁ Ω) (iu₂ : LocallyIntegrableOn u₂ Ω)
    (if₁ : LocallyIntegrableOn f₁ Ω) (if₂ : LocallyIntegrableOn f₂ Ω) :
    WeakPoissonOn Ω (fun z => u₁ z - u₂ z) (fun z => f₁ z - f₂ z) := by
  intro φ hφ hc hs
  have hint {F : Chart k → ℂ} (hF : LocallyIntegrableOn F Ω) {ψ : Chart k → ℝ}
      (hψ : Continuous ψ) (hψs : tsupport ψ ⊆ tsupport φ) :
      IntegrableOn (fun z => ψ z • F z) Ω := by
    have hK : IntegrableOn (fun z => ψ z • F z) (tsupport φ) :=
      (hF.integrableOn_compact_subset hs hc).continuousOn_smul hψ.continuousOn hc
    refine hK.of_forall_sdiff_eq_zero hΩ.measurableSet fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz.2 (hψs h)), zero_smul]
  have hΔ := (laplacian_smooth hφ).continuous
  have hφc := hφ.continuous
  have e₁ := h₁ φ hφ hc hs
  have e₂ := h₂ φ hφ hc hs
  simp only [smul_sub]
  rw [integral_sub (hint iu₁ hΔ (laplacian_tsupport φ)) (hint iu₂ hΔ (laplacian_tsupport φ)),
    integral_sub (hint if₁ hφc subset_rfl) (hint if₂ hφc subset_rfl), e₁, e₂, smul_sub]

/-- The source of `W` beyond `ρ` is locally integrable on any open set. -/
theorem cornerParent_source_locallyIntegrableOn (Z ζ : ℝ) (α u : Fin 3 → ℂ)
    {Ω : Set (Chart k)} (hΩ : IsOpen Ω) :
    LocallyIntegrableOn (cornerParent_source k Z ζ α u) Ω := by
  set n := 2*k+1+2
  set κ : ℝ := Z/((k:ℝ)+2)
  have split : cornerParent_source k Z ζ α u = fun z =>
      (leading n*‖z.1‖^2*(dipoleFactor ζ ‖z.2‖-1+ζ*‖z.2‖/2) -
        leading n*κ*‖z.1‖^3*(dipoleFactor ζ ‖z.2‖-1) +
        (Z*quintic n Z κ*‖z.1‖^4+ζ^2/8*radialFactor n Z κ ‖z.1‖)*dipoleFactor ζ ‖z.2‖) •
          cornerParent_dipole (α-u) z.2 +
      (Z * pole (2*k+1) z.1 + ζ * pole 1 z.2) •
        (correction n ζ ‖z.1‖ ‖z.2‖ • cornerParent_dipole u z.2) := by
    funext z
    simp only [cornerParent_source, pole, smul_smul]
    module
  rw [split]
  refine LocallyIntegrableOn.add ?_ (cornerParent_poleSmul_locallyIntegrableOn hΩ Z ζ ?_)
  · refine ContinuousOn.locallyIntegrableOn (Continuous.continuousOn ?_) hΩ.measurableSet
    unfold dipoleFactor radialFactor
    fun_prop
  · refine Continuous.continuousOn ?_
    unfold correction
    fun_prop

/-- **Node S2d.2.** Under Theorem J, and given the equation of `F·D_v + S` on the chart ball
(node S2d.1), `W = a − F·D_v − S` solves `−ΔW/2 = (Z/r + ζ/s) W + ρ + source` there. -/
theorem cornerParent_remainder_weakPoisson_of_subtraction {Z ζ L : ℝ} {a ρ : Chart k → ℂ}
    {α u : Fin 3 → ℂ} {i : Fin 3} {δ₀ : ℝ}
    (hΦ : WeakPoissonOn (ball (0 : Chart k) L) (cornerParent_subtraction k Z ζ α u)
      (physicalSource Z ζ (cornerParent_subtraction k Z ζ α u)
        (fun z => cornerParent_forcing k Z ζ α u z - cornerParent_source k Z ζ α u z) 0))
    (hJ : cornerParent_theoremJ k Z ζ L a ρ α u i δ₀) :
    WeakPoissonOn (ball 0 L) (fun z => a z - cornerParent_subtraction k Z ζ α u z)
      (physicalSource Z ζ (fun z => a z - cornerParent_subtraction k Z ζ α u z) ρ
        (cornerParent_source k Z ζ α u)) := by
  obtain ⟨-, -, -, hac, -, -, -, -, hρ, -, heq, -⟩ := hJ
  set Φ := cornerParent_subtraction k Z ζ α u
  have hΦc : Continuous Φ := cornerParent_subtraction_continuous k Z ζ α u
  have hsrc := cornerParent_source_locallyIntegrableOn (k := k) Z ζ α u
    (isOpen_ball (x := (0 : Chart k)) (ε := L))
  have ia : LocallyIntegrableOn a (ball (0 : Chart k) L) :=
    hac.locallyIntegrableOn measurableSet_ball
  have iΦ : LocallyIntegrableOn Φ (ball (0 : Chart k) L) :=
    hΦc.continuousOn.locallyIntegrableOn measurableSet_ball
  have if₁ : LocallyIntegrableOn
      (physicalSource Z ζ a (fun z => cornerParent_forcing k Z ζ α u z + ρ z) 0)
      (ball (0 : Chart k) L) := by
    have hf : Continuous (cornerParent_forcing k Z ζ α u) := by
      unfold cornerParent_forcing; fun_prop
    have h1 := cornerParent_poleSmul_locallyIntegrableOn isOpen_ball Z ζ hac
    have h2 := (hf.continuousOn.locallyIntegrableOn measurableSet_ball).add hρ
    have h3 : LocallyIntegrableOn (fun _ : Chart k => (0:ℂ)) (ball 0 L) :=
      (locallyIntegrable_const (0:ℂ)).locallyIntegrableOn _
    exact (h1.add h2).add h3
  have if₂ : LocallyIntegrableOn
      (physicalSource Z ζ Φ
        (fun z => cornerParent_forcing k Z ζ α u z - cornerParent_source k Z ζ α u z) 0)
      (ball (0 : Chart k) L) := by
    have hf : Continuous (cornerParent_forcing k Z ζ α u) := by
      unfold cornerParent_forcing; fun_prop
    have h1 := cornerParent_poleSmul_locallyIntegrableOn (Ω := ball (0 : Chart k) L) isOpen_ball
      Z ζ hΦc.continuousOn
    have h2 := (hf.continuousOn.locallyIntegrableOn
      (measurableSet_ball (x := (0 : Chart k)) (ε := L))).sub hsrc
    have h3 : LocallyIntegrableOn (fun _ : Chart k => (0:ℂ)) (ball 0 L) :=
      (locallyIntegrable_const (0:ℂ)).locallyIntegrableOn _
    exact (h1.add h2).add h3
  have H := cornerParent_weakPoisson_sub isOpen_ball heq hΦ ia iΦ if₁ if₂
  have hfun : (fun z => physicalSource Z ζ a
        (fun z => cornerParent_forcing k Z ζ α u z + ρ z) 0 z -
      physicalSource Z ζ Φ
        (fun z => cornerParent_forcing k Z ζ α u z - cornerParent_source k Z ζ α u z) 0 z) =
      physicalSource Z ζ (fun z => a z - Φ z) ρ (cornerParent_source k Z ζ α u) := by
    funext z
    simp only [physicalSource, smul_sub, Pi.zero_apply]
    abel
  rw [hfun] at H
  exact H

/-- **Node S2d.5.** Under Theorem J, `W(0, y) = ζ (u·y) s⁵/360` on the chart. -/
theorem cornerParent_remainder_axis {Z ζ L : ℝ} {a ρ : Chart k → ℂ} {α u : Fin 3 → ℂ}
    {i : Fin 3} {δ₀ : ℝ} (hJ : cornerParent_theoremJ k Z ζ L a ρ α u i δ₀)
    (y : Dim 1) (hy : ‖y‖ < L) :
    a (0, y) - cornerParent_subtraction k Z ζ α u (0, y) =
      (ζ*‖y‖^5/360) • cornerParent_dipole u y := by
  rw [hJ.2.2.2.2.2.2.1 y hy, cornerParent_subtraction_axis, zero_sub, neg_neg]

/-- **Node S2d.6.** Under Theorem J, and given the equation of `F·D_v + S` on the chart ball
(node S2d.1), `W = a − F·D_v − S = o(T⁶)`. -/
theorem cornerParent_remainder_littleO_of_subtraction {Z ζ L : ℝ} {a ρ : Chart k → ℂ}
    {α u : Fin 3 → ℂ} {i : Fin 3} {δ₀ : ℝ}
    (hΦ : WeakPoissonOn (ball (0 : Chart k) L) (cornerParent_subtraction k Z ζ α u)
      (physicalSource Z ζ (cornerParent_subtraction k Z ζ α u)
        (fun z => cornerParent_forcing k Z ζ α u z - cornerParent_source k Z ζ α u z) 0))
    (hJ : cornerParent_theoremJ k Z ζ L a ρ α u i δ₀) :
    (fun z => a z - cornerParent_subtraction k Z ζ α u z) =o[𝓝 0]
      fun z => radius z ^ (6:ℝ) := by
  have eqn := cornerParent_remainder_weakPoisson_of_subtraction hΦ hJ
  have hax := cornerParent_remainder_axis hJ
  obtain ⟨-, -, hL, hac, hrad, hodd, -, ho, hρ, hρo, -, -⟩ := hJ
  set Φ := cornerParent_subtraction k Z ζ α u
  have hΦc : Continuous Φ := cornerParent_subtraction_continuous k Z ζ α u
  have cont : ContinuousOn (fun z => a z - Φ z) (ball 0 L) := hac.sub hΦc.continuousOn
  have radial : TagRadialOn (fun z => a z - Φ z) (ball 0 L) := by
    intro x x' y hz h
    change a (x, y) - Φ (x, y) = a (x', y) - Φ (x', y)
    rw [hrad x x' y hz h]
    congr 1
    exact cornerParent_subtraction_tagRadial k Z ζ α u univ x x' y (mem_univ _) h
  have odd : ∀ z ∈ ball (0 : Chart k) L, (fun z => a z - Φ z) (-z) = -(fun z => a z - Φ z) z := by
    intro z hz
    simp only [hodd z hz, Φ, cornerParent_subtraction_neg]
    abel
  have meas : AEStronglyMeasurable
      (physicalSource Z ζ (fun z => a z - Φ z) ρ (cornerParent_source k Z ζ α u))
      (volume.restrict (ball 0 L)) := by
    unfold physicalSource
    refine ((((pole_fst_measurable.const_mul Z).add
      (pole_snd_measurable.const_mul ζ)).aestronglyMeasurable.smul
      (cont.aestronglyMeasurable measurableSet_ball)).add hρ.aestronglyMeasurable).add ?_
    exact (cornerParent_source_measurable k Z ζ α u).aestronglyMeasurable
  have hw : (fun z => a z - Φ z) =O[𝓝 0] fun z => radius z ^ (4:ℝ) :=
    ho.isBigO.sub (cornerParent_subtraction_isBigO k Z ζ α u)
  have trace : (fun y : Dim 1 => a (0, y) - Φ (0, y)) =O[𝓝 0] fun y => ‖y‖ ^ (6:ℝ) := by
    refine Asymptotics.IsBigO.of_bound (|ζ/360| * ‖cornerParent_dipole u‖) ?_
    filter_upwards [ball_mem_nhds (0 : Dim 1) hL] with y hy
    have hy' : ‖y‖ < L := by simpa using hy
    rw [hax y hy', norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    have h6 : ‖y‖^(6:ℝ) = ‖y‖^6 := by exact_mod_cast Real.rpow_natCast ‖y‖ 6
    rw [h6]
    calc |ζ*‖y‖^5/360| * ‖cornerParent_dipole u y‖ ≤
          |ζ*‖y‖^5/360| * (‖cornerParent_dipole u‖ * ‖y‖) := by
          gcongr; exact (cornerParent_dipole u).le_opNorm y
      _ = |ζ/360| * ‖cornerParent_dipole u‖ * ‖y‖^6 := by
          rw [show ζ*‖y‖^5/360 = ζ/360 * ‖y‖^5 by ring, abs_mul,
            abs_of_nonneg (pow_nonneg (norm_nonneg y) 5)]
          ring
  exact cornerParent_sixth_order hL eqn cont radial odd meas hw hρo
    (cornerParent_source_isBigO k Z ζ α u) trace


/-- **The parent, given node S2d.1.** Under Theorem J, and given the distributional
equation of `F·D_v + S` on the chart ball, `u = 0` (`W = o(T⁶)`, so `u = 0`); with J's
norming `Re u_i ≥ δ₀²/8` this forces `δ₀ = 0`, so the contradiction hypothesis (I-test) with
`δ₀ > 0` cannot hold. -/
theorem cornerParent_dipole_eq_zero_of_subtraction {Z ζ L : ℝ} {a ρ : Chart k → ℂ}
    {α u : Fin 3 → ℂ} {i : Fin 3} {δ₀ : ℝ}
    (hΦ : WeakPoissonOn (ball (0 : Chart k) L) (cornerParent_subtraction k Z ζ α u)
      (physicalSource Z ζ (cornerParent_subtraction k Z ζ α u)
        (fun z => cornerParent_forcing k Z ζ α u z - cornerParent_source k Z ζ α u z) 0))
    (hJ : cornerParent_theoremJ k Z ζ L a ρ α u i δ₀) :
    u = 0 ∧ δ₀ = 0 := by
  have small := cornerParent_remainder_littleO_of_subtraction hΦ hJ
  have hax := cornerParent_remainder_axis hJ
  obtain ⟨-, hζ, hL, -, -, -, -, -, -, -, -, hnorm⟩ := hJ
  have hu : u = 0 := by
    refine cornerParent_dipole_eq_zero_of_trace hζ ?_ small
    filter_upwards [ball_mem_nhds (0 : Dim 1) hL] with y hy
    exact hax y (by simpa using hy)
  refine ⟨hu, ?_⟩
  rw [hu] at hnorm
  simp only [Pi.zero_apply, Complex.zero_re] at hnorm
  nlinarith [sq_nonneg δ₀]

end ThermalCrystals.Ground

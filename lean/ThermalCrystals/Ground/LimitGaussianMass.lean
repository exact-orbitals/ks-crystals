module

public import ThermalCrystals.Ground.AnnularMomentDefs
public import ThermalCrystals.Ground.FrequencyBounds
public import ThermalCrystals.Ground.PositiveMassBall

/-!
# The Gaussian mass of the limit density

Let `M(r)` be the mass of the limit density about `c` with a Gaussian weight of width `r`. Then
`M(r) / r^(3 + 2m)` is positive for every `r`, and the same quotients for the densities along the
sequence converge to it uniformly on compact intervals of `r`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

variable {Λ : Lattice}

/-- The quotient for the limit density is positive for every `r`. For small `r` this is the lower
bound from the frequency, and the mass increases with `r`. -/
theorem limitMassQuotient_pos {M : NeutralMotif Λ}
    (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96))
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (m : ℕ) (r : ℝ) (hr : 0 < r) :
    0 < limitMassQuotient Λ n c m r := by
  obtain ⟨Nstar, hNstar, r₀, hr₀, μ, hμ, hev⟩ :=
    frequency_bounded M c a ha hsep G hanc
  have hcont : Continuous n := limit_density_continuous hn
  have hn0 : ∀ x, 0 ≤ n x := limit_density_nonneg hn
  have hmass (t : ℝ) (ht : 0 < t) : Tendsto (fun j => G.mass c j t) atTop
      (𝓝 (densityGaussMass Λ n c t)) := by
    refine (tendsto_densityGaussMass hn c ht).congr' ?_
    exact Eventually.of_forall fun j => (G.mass_eq_density c j ht).symm
  have hsmall (t : ℝ) (ht : 0 < t) (htr : t ≤ r₀) :
      0 < densityGaussMass Λ n c t := by
    have hlow : ∀ᶠ j in atTop, μ * t ^ (3 + 2 * Nstar) ≤ G.mass c j t := by
      filter_upwards [hev] with j hj
      exact hj.2.2 t ht htr
    have hle : μ * t ^ (3 + 2 * Nstar) ≤ densityGaussMass Λ n c t :=
      ge_of_tendsto (hmass t ht) hlow
    exact (mul_pos hμ (Real.rpow_pos_of_pos ht _)).trans_le hle
  unfold limitMassQuotient
  apply div_pos _ (pow_pos hr _)
  by_cases hrr : r ≤ r₀
  · exact hsmall r hr hrr
  · have hr₀r : r₀ ≤ r := (lt_of_not_ge hrr).le
    exact (hsmall r₀ hr₀ le_rfl).trans_le
      (densityGaussMass_mono_radius hcont hn0 c hr₀ hr₀r)

/-- The quotients for the densities along the sequence converge uniformly on `[r, s]`. -/
theorem massQuotient_uniform {M : NeutralMotif Λ} {G : GroundSequence M} {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) {c : Phys} {m : ℕ} {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc r s,
      |G.massQuotient c m j t - limitMassQuotient Λ n c m t| < δ := by
  have hs : 0 < s := hr.trans_le hrs
  have hcont : Continuous n := limit_density_continuous hn
  set V : ℝ := ∫ x : Phys, gaussKernel s x with hV
  have hV0 : 0 ≤ V := integral_nonneg fun x => (gaussKernel_pos s x).le
  set ε' : ℝ := δ * r ^ (3 + 2 * m) / (V + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 hn ε' hε'0] with j hj t ht
  have ht0 : 0 < t := hr.trans_le ht.1
  have hint : ∀ v : Cell → ℝ, Continuous v →
      Integrable fun x : Phys => gaussKernel t x * v (greenProjection Λ (c + x)) := fun v hv =>
    (integrable_gaussKernel ht0).mul_bdd
      (hv.measurable.comp ((measurable_liftId Λ).comp (measurable_const_add c))).aestronglyMeasurable
      (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm (⟨v, hv⟩ : C(Cell, ℝ)) _)
  have hdens : ∀ x, |G.density j x - n x| < ε' := fun x => by
    have := hj x
    rw [Real.dist_eq] at this
    rw [abs_sub_comm]; exact this
  have hM : |G.mass c j t - densityGaussMass Λ n c t| ≤ ε' * V := by
    rw [G.mass_eq_density c j ht0]
    unfold densityGaussMass
    rw [← integral_sub (hint _ (G.isDensity j).1) (hint _ hcont), ← Real.norm_eq_abs]
    calc ‖∫ x, (gaussKernel t x * G.density j (greenProjection Λ (c + x)) -
          gaussKernel t x * n (greenProjection Λ (c + x)))‖
        ≤ ∫ x, ε' * gaussKernel s x := by
          refine norm_integral_le_of_norm_le ((integrable_gaussKernel hs).const_mul _)
            (ae_of_all _ fun x => ?_)
          rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos (gaussKernel_pos t x), mul_comm]
          exact mul_le_mul (hdens _).le (gaussKernel_mono ht0 ht.2 x) (gaussKernel_pos t x).le
            hε'0.le
      _ = ε' * V := integral_const_mul _ _
  have hpow : 0 < t ^ (3 + 2 * m) := pow_pos ht0 _
  unfold GroundSequence.massQuotient limitMassQuotient
  rw [← sub_div, abs_div, abs_of_pos hpow, div_lt_iff₀ hpow]
  calc |G.mass c j t - densityGaussMass Λ n c t| ≤ ε' * V := hM
    _ < δ * r ^ (3 + 2 * m) := by
      rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have : 0 < δ * r ^ (3 + 2 * m) := by positivity
      nlinarith
    _ ≤ δ * t ^ (3 + 2 * m) := by
      gcongr; exact ht.1

end ThermalCrystals.Ground

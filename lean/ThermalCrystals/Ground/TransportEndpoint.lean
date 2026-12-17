import ThermalCrystals.Ground.TransportRadialLaw
import ThermalCrystals.Ground.TransportNuclearPotential
import ThermalCrystals.Ground.TransportFlow
import ThermalCrystals.KatoLp

/-!
# Endpoint comparison of the nuclear potential (S3b.7b, S3b.7)

* `endpoint_comparison` (S3b.7, (C11)): averaged over a coefficient law `ζ`, the canonical nuclear
  potential at the actual endpoint `φ_{a,t}(x)` and at the reference endpoint `T_{a,t}(x)` differ,
  in `ρ`-mean, by at most `C (tℓ/D + t²/ℓ)(1 + D³)`.

Route of `endpoint_comparison`. Write the supercell potential off the nuclei as the regular part
of the primitive potential plus the cut-off Coulomb sum (`nuclearPotential_eq_regular_add`) for a
fixed cutoff `χ` of radius `r₀/2`. The regular part is Lipschitz with a constant of the motif
(`nuclearPotential_regular_lipschitz_uniform`). For one pole and `|u - v| ≤ r₀/4`,
`|χ(u)/|u| - χ(v)/|v|| ≤ |u - v| (P(u) + P(v))` with the pole weight
`P = 1_{|·| < 3r₀/4} ((1 + K r₀) |·|⁻² + K/r₀)`, `K` the Lipschitz constant of `χ`. With
`X = φ_{a,t}(x)`, `Y = T_{a,t}(x)` and `|X - Y| ≤ δ = C(tℓ/D + t²/ℓ)` (`flow_bounds`) this gives,
pointwise and in `[0, ∞]`, `|V(X) - V(Y)| ≤ δ (L + Σ_R Z_R P(X - R) + Σ_R Z_R P(Y - R))`; at a
nucleus the right side is infinite. Near a nucleus `ρ ≤ C₂`
(`NuclearSup`). The `X` terms are integrated over the cell with the flow, which preserves volume.
The `Y` terms are first averaged over the coefficient: by `lead_law` the lead `Z_a(x)` has the
bounded density `ν = radialLaw ζ` supported in the unit ball, and
`∫_{|z|<1} |y + s z|⁻² dz ≤ 48π |y|⁻²` for every `s ≥ 0` (two cases, `|y| ≥ 2s` and `|y| < 2s`,
the second by scaling). Then both families reduce to `∫_{|u|<r} |u|⁻² du = 4πr` times the number
of nuclei within `2D + r₀` of `c`, which is `O(1 + D³)` by a packing bound. The swap of the
coefficient and cell integrals is Tonelli; it needs joint measurability of the reference term
only, which is explicit in the coefficient. The regular part contributes `δ L` times the mass of
`ρ` on the flow ball.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private finite_short_greenVectors from ThermalCrystals.GreenLocalRepresentative

namespace Transport

variable {Λ : Lattice}

/-! ## 2. Integrals of the inverse square in `ℝ³` -/

/-- Off the origin, `‖u‖ₑ⁻¹ ^ 2` is the real inverse square. At the origin it is `∞`. -/
private theorem endpoint_enorm_inv_sq {u : Phys} (hu : u ≠ 0) :
    ‖u‖ₑ⁻¹ ^ 2 = ENNReal.ofReal (‖u‖⁻¹ ^ 2) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_pow (inv_nonneg.mpr hn.le)]

private theorem endpoint_measurable_inv_sq : Measurable fun u : Phys => ‖u‖ₑ⁻¹ ^ 2 := by
  fun_prop

/-- `∫_{|u| < ρ} |u|⁻² du = 4πρ` in `ℝ³` (`integral_norm_rpow_ball` with exponent `2`). -/
private theorem endpoint_lintegral_inv_sq_ball {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ u in ball (0 : Phys) ρ, ‖u‖ₑ⁻¹ ^ 2 = ENNReal.ofReal (4 * Real.pi * ρ) := by
  have hs : (3 : ℝ) / 2 < 2 := by norm_num
  have hconj : conjExp 2 = 2 := by unfold conjExp; norm_num
  have hint := integrableOn_norm_rpow_ball (s := 2) (r := ρ) hs
  have hval := integral_norm_rpow_ball (s := 2) hs hρ
  rw [hconj] at hint hval
  have hval' : ∫ z in ball (0 : Phys) ρ, ‖z‖ ^ (-(2 : ℝ)) = 4 * Real.pi * ρ := by
    rw [hval]; norm_num
  have hne : ∀ᵐ u ∂(volume : Measure Phys), u ≠ 0 := by
    refine ae_iff.mpr ?_
    simp
  have hae : ∀ᵐ u ∂(volume.restrict (ball (0 : Phys) ρ)),
      ‖u‖ₑ⁻¹ ^ 2 = ENNReal.ofReal (‖u‖ ^ (-(2 : ℝ))) := by
    refine ae_restrict_of_ae (hne.mono fun u hu => ?_)
    rw [endpoint_enorm_inv_sq hu, Real.rpow_neg (norm_nonneg u), Real.rpow_two, inv_pow]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => Real.rpow_nonneg (norm_nonneg u) _), hval']

/-- Translation and dilation of Lebesgue measure: `∫ h(y + s z) dz = s⁻³ ∫ h`. -/
private theorem endpoint_lintegral_add_smul (y : Phys) {s : ℝ} (hs : 0 < s) {h : Phys → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ z, h (y + s • z) = ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ u, h u := by
  have hmap := Measure.map_addHaar_smul (volume : Measure Phys) hs.ne'
  rw [finrank_phys] at hmap
  have h1 : ∫⁻ z, h (y + s • z) = ∫⁻ u, h (y + u) ∂(Measure.map (s • ·) volume) :=
    (lintegral_map (f := fun u => h (y + u)) (hh.comp (measurable_const_add y))
      (measurable_const_smul s)).symm
  rw [h1, hmap, lintegral_smul_measure, lintegral_add_left_eq_self, abs_of_pos (by positivity),
    smul_eq_mul]

/-- **Averaging the inverse square over a ball.** For every `y` and `s ≥ 0`,
`∫_{|z| < 1} |y + s z|⁻² dz ≤ 48π |y|⁻²`. If `|y| ≥ 2s` the integrand is at most `4|y|⁻²`; if
`|y| < 2s` the integral is at most `s⁻³ ∫_{|u| < 3s} |u|⁻² = 12π s⁻² ≤ 48π |y|⁻²`. -/
private theorem endpoint_lintegral_ball_inv_sq_le (y : Phys) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ z in ball (0 : Phys) 1, ‖y + s • z‖ₑ⁻¹ ^ 2 ≤
      ENNReal.ofReal (48 * Real.pi) * ‖y‖ₑ⁻¹ ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [eNorm_zero, ENNReal.inv_zero, ENNReal.top_pow two_ne_zero,
      ENNReal.mul_top (by simpa using Real.pi_pos)]
    exact le_top
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rcases le_or_gt (2 * s) ‖y‖ with hys | hys
  · have hpt : ∀ z ∈ ball (0 : Phys) 1,
        ‖y + s • z‖ₑ⁻¹ ^ 2 ≤ ENNReal.ofReal (4 * ‖y‖⁻¹ ^ 2) := by
      intro z hz
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1 : ‖s • z‖ ≤ s := by
        rw [norm_smul, Real.norm_of_nonneg hs]
        nlinarith [norm_nonneg z]
      have h2 : ‖y‖ ≤ ‖y + s • z‖ + ‖s • z‖ := by
        simpa using norm_sub_le (y + s • z) (s • z)
      have hlow : ‖y‖ / 2 ≤ ‖y + s • z‖ := by linarith
      have hpos : 0 < ‖y + s • z‖ := by linarith
      rw [endpoint_enorm_inv_sq (norm_pos_iff.mp hpos)]
      apply ENNReal.ofReal_le_ofReal
      have h3 : ‖y + s • z‖⁻¹ ≤ 2 * ‖y‖⁻¹ := by
        have h4 := inv_anti₀ (by positivity) hlow
        rwa [inv_div, div_eq_mul_inv] at h4
      calc ‖y + s • z‖⁻¹ ^ 2 ≤ (2 * ‖y‖⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = 4 * ‖y‖⁻¹ ^ 2 := by ring
    calc ∫⁻ z in ball (0 : Phys) 1, ‖y + s • z‖ₑ⁻¹ ^ 2
        ≤ ∫⁻ z in ball (0 : Phys) 1, ENNReal.ofReal (4 * ‖y‖⁻¹ ^ 2) :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal (4 * ‖y‖⁻¹ ^ 2) * volume (ball (0 : Phys) 1) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (48 * Real.pi) * ‖y‖ₑ⁻¹ ^ 2 := by
        rw [EuclideanSpace.volume_ball_fin_three, endpoint_enorm_inv_sq hy, ENNReal.ofReal_one,
          one_pow, one_mul, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hp := Real.pi_pos
        have hq : 0 ≤ ‖y‖⁻¹ ^ 2 := by positivity
        nlinarith [mul_nonneg hp.le hq]
  · have hs0 : 0 < s := by linarith
    have hind : ∀ z, (ball (0 : Phys) 1).indicator (fun z => ‖y + s • z‖ₑ⁻¹ ^ 2) z ≤
        (ball (0 : Phys) (3 * s)).indicator (fun u => ‖u‖ₑ⁻¹ ^ 2) (y + s • z) := by
      intro z
      by_cases hz : z ∈ ball (0 : Phys) 1
      · have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hin : y + s • z ∈ ball (0 : Phys) (3 * s) := by
          rw [mem_ball_zero_iff]
          calc ‖y + s • z‖ ≤ ‖y‖ + ‖s • z‖ := norm_add_le _ _
            _ < 2 * s + s := by
              rw [norm_smul, Real.norm_of_nonneg hs]
              nlinarith [norm_nonneg z]
            _ = 3 * s := by ring
        rw [indicator_of_mem hz, indicator_of_mem hin]
      · rw [indicator_of_notMem hz]
        exact zero_le
    calc ∫⁻ z in ball (0 : Phys) 1, ‖y + s • z‖ₑ⁻¹ ^ 2
        = ∫⁻ z, (ball (0 : Phys) 1).indicator (fun z => ‖y + s • z‖ₑ⁻¹ ^ 2) z :=
          (lintegral_indicator measurableSet_ball _).symm
      _ ≤ ∫⁻ z, (ball (0 : Phys) (3 * s)).indicator (fun u => ‖u‖ₑ⁻¹ ^ 2) (y + s • z) :=
          lintegral_mono hind
      _ = ENNReal.ofReal ((s ^ 3)⁻¹) *
            ∫⁻ u, (ball (0 : Phys) (3 * s)).indicator (fun u => ‖u‖ₑ⁻¹ ^ 2) u :=
          endpoint_lintegral_add_smul y hs0
            (endpoint_measurable_inv_sq.indicator measurableSet_ball)
      _ = ENNReal.ofReal ((s ^ 3)⁻¹) * ENNReal.ofReal (4 * Real.pi * (3 * s)) := by
          rw [lintegral_indicator measurableSet_ball,
            endpoint_lintegral_inv_sq_ball (by positivity)]
      _ ≤ ENNReal.ofReal (48 * Real.pi) * ‖y‖ₑ⁻¹ ^ 2 := by
          rw [endpoint_enorm_inv_sq hy, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have e1 : (s ^ 3)⁻¹ * (4 * Real.pi * (3 * s)) = 12 * Real.pi * (s ^ 2)⁻¹ := by
            field_simp
            ring
          have e2 : (s ^ 2)⁻¹ ≤ 4 * ‖y‖⁻¹ ^ 2 := by
            have h5 : ‖y‖ ^ 2 / 4 ≤ s ^ 2 := by nlinarith
            have h6 := inv_anti₀ (by positivity) h5
            have h7 : (‖y‖ ^ 2 / 4)⁻¹ = 4 * ‖y‖⁻¹ ^ 2 := by
              rw [inv_div, inv_pow, div_eq_mul_inv]
            rwa [h7] at h6
          rw [e1]
          nlinarith [Real.pi_pos]

/-! ## 3. Counting crystal nuclei in a ball -/

private theorem endpoint_crystalNucleus_sub (M : NeutralMotif Λ) (s : M.Site) (n m : Fin 3 → ℤ) :
    crystalNucleus M ⟨s, n⟩ - crystalNucleus M ⟨s, m⟩ = greenLatticeVector Λ (n - m) := by
  have hv : (fun i => (((n - m) i : ℤ) : ℝ)) = (fun i => (n i : ℝ)) - fun i => (m i : ℝ) := by
    funext i
    simp
  have h : greenLatticeVector Λ (n - m) = greenLatticeVector Λ n - greenLatticeVector Λ m := by
    simp only [greenLatticeVector, hv, fromCoord, Matrix.mulVec_sub]
    rfl
  rw [h]
  change M.site s + greenLatticeVector Λ n - (M.site s + greenLatticeVector Λ m) = _
  abel

/-- **Packing bound.** For one motif site, the number of crystal nuclei in the closed ball of
radius `R` about any point is at most `((R + r)/r)³`, with `r` the injectivity radius of the
lattice: the balls of radius `r` about the nuclei are disjoint. -/
private theorem endpoint_site_count_le (M : NeutralMotif Λ) (s : M.Site) (c : Phys) {R : ℝ}
    (hR : 0 ≤ R) :
    ∑' n : Fin 3 → ℤ, (closedBall c R).indicator (1 : Phys → ℝ≥0∞) (crystalNucleus M ⟨s, n⟩) ≤
      ENNReal.ofReal (((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
  classical
  have hri : 0 < greenInjectivityRadius Λ := (greenInjectivityRadius_spec Λ).1
  let A : (Fin 3 → ℤ) → Set Phys := fun n =>
    if crystalNucleus M ⟨s, n⟩ ∈ closedBall c R then
      ball (crystalNucleus M ⟨s, n⟩) (greenInjectivityRadius Λ) else ∅
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro n m hnm
    simp only [Function.onFun, A]
    split_ifs with h1 h2
    · refine ball_disjoint_ball ?_
      rw [dist_eq_norm, endpoint_crystalNucleus_sub]
      have := (greenInjectivityRadius_spec Λ).2.2 (n - m) (sub_ne_zero.mpr hnm)
      linarith
    all_goals simp
  have hmeas : ∀ n, MeasurableSet (A n) := fun n => by
    simp only [A]
    split_ifs
    · exact measurableSet_ball
    · exact MeasurableSet.empty
  have hsub : (⋃ n, A n) ⊆ ball c (R + greenInjectivityRadius Λ) := by
    refine iUnion_subset fun n => ?_
    simp only [A]
    split_ifs with h
    · intro x hx
      rw [mem_closedBall] at h
      rw [mem_ball] at hx ⊢
      calc dist x c ≤ dist x (crystalNucleus M ⟨s, n⟩) + dist (crystalNucleus M ⟨s, n⟩) c :=
            dist_triangle _ _ _
        _ < R + greenInjectivityRadius Λ := by linarith
    · exact empty_subset _
  have hvol : ∀ n, volume (A n) = (closedBall c R).indicator (1 : Phys → ℝ≥0∞)
      (crystalNucleus M ⟨s, n⟩) * volume (ball (0 : Phys) (greenInjectivityRadius Λ)) := by
    intro n
    simp only [A]
    split_ifs with h
    · rw [indicator_of_mem h, Pi.one_apply, one_mul, EuclideanSpace.volume_ball_fin_three,
        EuclideanSpace.volume_ball_fin_three]
    · rw [indicator_of_notMem h, zero_mul, measure_empty]
  have key : (∑' n, (closedBall c R).indicator (1 : Phys → ℝ≥0∞) (crystalNucleus M ⟨s, n⟩)) *
      volume (ball (0 : Phys) (greenInjectivityRadius Λ)) ≤
        volume (ball c (R + greenInjectivityRadius Λ)) := by
    rw [← ENNReal.tsum_mul_right, ← tsum_congr hvol, ← measure_iUnion hdisj hmeas]
    exact measure_mono hsub
  have hb0 : volume (ball (0 : Phys) (greenInjectivityRadius Λ)) ≠ 0 :=
    (measure_ball_pos volume 0 hri).ne'
  have hbt : volume (ball (0 : Phys) (greenInjectivityRadius Λ)) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← ENNReal.mul_le_mul_iff_left hb0 hbt]
  refine key.trans (le_of_eq ?_)
  have e : ENNReal.ofReal (((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) *
      ENNReal.ofReal (greenInjectivityRadius Λ) ^ 3 =
        ENNReal.ofReal (R + greenInjectivityRadius Λ) ^ 3 := by
    rw [← ENNReal.ofReal_pow hri.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity), div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hri.ne')]
  rw [EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_three, ← mul_assoc, e]

/-- The charge-weighted number of crystal nuclei in `N`. -/
private def endpointCount (M : NeutralMotif Λ) (N : Set Phys) : ℝ≥0∞ :=
  letI := M.fintypeSite
  ∑ s : M.Site, ENNReal.ofReal (M.charge s) *
    ∑' n : Fin 3 → ℤ, N.indicator (1 : Phys → ℝ≥0∞) (crystalNucleus M ⟨s, n⟩)

/-- The charge-weighted number of crystal nuclei in a closed ball of radius `R`. -/
private theorem endpoint_count_le (M : NeutralMotif Λ) (c : Phys) {R : ℝ} (hR : 0 ≤ R) :
    endpointCount M (closedBall c R) ≤
      ENNReal.ofReal (M.q * ((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
  let _ := M.fintypeSite
  have hri : 0 < greenInjectivityRadius Λ := (greenInjectivityRadius_spec Λ).1
  calc endpointCount M (closedBall c R)
      ≤ ∑ s : M.Site, ENNReal.ofReal (M.charge s) *
          ENNReal.ofReal (((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
        unfold endpointCount
        gcongr with s
        exact endpoint_site_count_le M s c hR
    _ = ENNReal.ofReal (∑ s : M.Site, M.charge s *
          ((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun s _ => by
          have := M.charge_pos s
          positivity]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ENNReal.ofReal_mul (M.charge_pos s).le]
    _ = ENNReal.ofReal (M.q * ((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
        rw [← Finset.sum_mul, ← M.charge_sum]

/-! ## 4. Pole profiles and pole sums -/

/-- The pole profile `1_{|u| < ρ} (A |u|⁻² + B)`. For `A > 0` its value at the origin is `∞`. -/
private def endpointPole (ρ A B : ℝ) (u : Phys) : ℝ≥0∞ :=
  (ball (0 : Phys) ρ).indicator (fun u => ENNReal.ofReal A * ‖u‖ₑ⁻¹ ^ 2 + ENNReal.ofReal B) u

private theorem endpoint_measurable_pole (ρ A B : ℝ) : Measurable (endpointPole ρ A B) :=
  ((measurable_const.mul endpoint_measurable_inv_sq).add measurable_const).indicator
    measurableSet_ball

private theorem endpointPole_eq_zero {ρ A B : ℝ} {u : Phys} (hu : ρ ≤ ‖u‖) :
    endpointPole ρ A B u = 0 :=
  indicator_of_notMem (fun h => absurd (mem_ball_zero_iff.mp h) (not_lt.mpr hu)) _

private theorem endpointPole_of_lt {ρ A B : ℝ} {u : Phys} (hu : ‖u‖ < ρ) :
    endpointPole ρ A B u = ENNReal.ofReal A * ‖u‖ₑ⁻¹ ^ 2 + ENNReal.ofReal B :=
  indicator_of_mem (mem_ball_zero_iff.mpr hu) _

private theorem endpointPole_le (ρ A B : ℝ) (u : Phys) :
    endpointPole ρ A B u ≤ ENNReal.ofReal A * ‖u‖ₑ⁻¹ ^ 2 + ENNReal.ofReal B :=
  indicator_le_self _ _ u

private theorem endpointPole_zero {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 < A) :
    endpointPole ρ A B 0 = ⊤ := by
  rw [endpointPole_of_lt (by rwa [norm_zero]), eNorm_zero, ENNReal.inv_zero,
    ENNReal.top_pow two_ne_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA).ne', top_add]

/-- `∫ 1_{|u| < ρ} (A |u|⁻² + B) du = 4πAρ + (4π/3) B ρ³`. -/
private theorem endpoint_lintegral_pole {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫⁻ u, endpointPole ρ A B u =
      ENNReal.ofReal (A * (4 * Real.pi * ρ) + B * (ρ ^ 3 * (Real.pi * 4 / 3))) := by
  unfold endpointPole
  rw [lintegral_indicator measurableSet_ball,
    lintegral_add_left (endpoint_measurable_inv_sq.const_mul _),
    lintegral_const_mul _ endpoint_measurable_inv_sq, endpoint_lintegral_inv_sq_ball hρ,
    setLIntegral_const, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hA,
    ENNReal.ofReal_mul hB,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ρ ^ 3), ENNReal.ofReal_pow hρ.le]

/-- The charge-weighted sum `Σ_R Z_R h(X - R)` of a pole profile over the crystal nuclei `R`
in `N`. -/
private def endpointPoleSum (M : NeutralMotif Λ) (N : Set Phys) (h : Phys → ℝ≥0∞) (X : Phys) :
    ℝ≥0∞ :=
  letI := M.fintypeSite
  ∑ s : M.Site, ENNReal.ofReal (M.charge s) *
    ∑' n : Fin 3 → ℤ, N.indicator (fun R => h (X - R)) (crystalNucleus M ⟨s, n⟩)

private theorem endpoint_measurable_poleSum_term (N : Set Phys) {h : Phys → ℝ≥0∞}
    (hh : Measurable h) (R : Phys) : Measurable fun X => N.indicator (fun R => h (X - R)) R := by
  by_cases hR : R ∈ N
  · simp only [indicator_of_mem hR]
    exact hh.comp (measurable_id.sub_const _)
  · simp only [indicator_of_notMem hR]
    exact measurable_const

private theorem endpoint_measurable_poleSum (M : NeutralMotif Λ) (N : Set Phys)
    {h : Phys → ℝ≥0∞} (hh : Measurable h) : Measurable (endpointPoleSum M N h) := by
  let _ := M.fintypeSite
  unfold endpointPoleSum
  exact Finset.measurable_sum _ fun s _ =>
    (Measurable.tsum fun n => endpoint_measurable_poleSum_term N hh _).const_mul _

/-- `∫ Σ_{R ∈ N} Z_R h(X - R) dX = (Σ_{R ∈ N} Z_R) ∫ h`. -/
private theorem endpoint_lintegral_poleSum (M : NeutralMotif Λ) (N : Set Phys)
    {h : Phys → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ X, endpointPoleSum M N h X = endpointCount M N * ∫⁻ u, h u := by
  let _ := M.fintypeSite
  unfold endpointPoleSum endpointCount
  rw [lintegral_finsetSum' _ fun s _ =>
      ((Measurable.tsum fun n => endpoint_measurable_poleSum_term N hh _).const_mul _).aemeasurable,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lintegral_const_mul _ (Measurable.tsum fun n => endpoint_measurable_poleSum_term N hh _),
    lintegral_tsum fun n => (endpoint_measurable_poleSum_term N hh _).aemeasurable, mul_assoc,
    ← ENNReal.tsum_mul_right]
  congr 2
  funext n
  by_cases hn : crystalNucleus M ⟨s, n⟩ ∈ N
  · simp only [indicator_of_mem hn, Pi.one_apply, one_mul]
    exact lintegral_sub_right_eq_self (fun u => h u) _
  · simp [indicator_of_notMem hn]

/-- A pole sum is infinite at a nucleus if the profile is infinite at the origin. -/
private theorem endpoint_poleSum_eq_top (M : NeutralMotif Λ) {h : Phys → ℝ≥0∞} (h0 : h 0 = ⊤)
    {p : (_ : M.Site) × (Fin 3 → ℤ)} {X : Phys} (hp : crystalNucleus M p = X) :
    endpointPoleSum M univ h X = ⊤ := by
  let _ := M.fintypeSite
  have h2 : ∑' n : Fin 3 → ℤ, univ.indicator (fun R => h (X - R)) (crystalNucleus M ⟨p.1, n⟩) =
      ⊤ := by
    refine top_le_iff.mp ((le_of_eq ?_).trans
      (le_tsum (fun n : Fin 3 → ℤ => univ.indicator (fun R => h (X - R))
        (crystalNucleus M ⟨p.1, n⟩)) p.2))
    simp only [indicator_univ, Sigma.eta, hp, sub_self, h0]
  have hterm : ENNReal.ofReal (M.charge p.1) * ∑' n : Fin 3 → ℤ,
      univ.indicator (fun R => h (X - R)) (crystalNucleus M ⟨p.1, n⟩) = ⊤ := by
    rw [h2, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (M.charge_pos p.1)).ne']
  unfold endpointPoleSum
  rw [← top_le_iff, ← hterm]
  exact Finset.single_le_sum (f := fun s => ENNReal.ofReal (M.charge s) * ∑' n : Fin 3 → ℤ,
      univ.indicator (fun R => h (X - R)) (crystalNucleus M ⟨s, n⟩))
    (fun _ _ => zero_le) (Finset.mem_univ p.1)

/-! ## 5. The pole of the nuclear potential at two nearby points -/

private theorem endpoint_inv_le (p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    p⁻¹ ≤ r * p⁻¹ ^ 2 + r⁻¹ := by
  have key : r * p⁻¹ ^ 2 + r⁻¹ - p⁻¹ = (r ^ 2 - p * r + p ^ 2) / (p ^ 2 * r) := by
    field_simp
    ring
  have hnum : 0 ≤ r ^ 2 - p * r + p ^ 2 := by nlinarith [sq_nonneg (r - p), mul_pos hp hr]
  have : 0 ≤ (r ^ 2 - p * r + p ^ 2) / (p ^ 2 * r) := by positivity
  linarith

/-- **One pole.** For a cutoff `χ` with values in `[0, 1]`, Lipschitz constant `K` and support in
the ball of radius `r₀/2`, and `|u - v| ≤ r₀/4`,
`|χ(u)/|u| - χ(v)/|v|| ≤ |u - v| (P(u) + P(v))` with
`P = 1_{|·| < 3r₀/4} ((1 + K r₀) |·|⁻² + K/r₀)`. -/
private theorem endpoint_cutoffCoulomb_sub_le {χ : Phys → ℝ} {K : ℝ≥0} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hχK : LipschitzWith K χ) (hχb : ∀ u, r₀ / 2 ≤ ‖u‖ → χ u = 0)
    (hχ01 : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) {u v : Phys} (huv : ‖u - v‖ ≤ r₀ / 4) :
    ‖cutoffCoulomb χ u - cutoffCoulomb χ v‖ₑ ≤
      ‖u - v‖ₑ * (endpointPole (3 * r₀ / 4) (1 + K * r₀) (K / r₀) u +
        endpointPole (3 * r₀ / 4) (1 + K * r₀) (K / r₀) v) := by
  have h1 := norm_sub_norm_le u v
  have h2 := norm_sub_norm_le v u
  rw [norm_sub_rev] at h2
  by_cases hfar : 3 * r₀ / 4 ≤ ‖u‖ ∨ 3 * r₀ / 4 ≤ ‖v‖
  · have hu : r₀ / 2 ≤ ‖u‖ := by rcases hfar with h | h <;> linarith
    have hv : r₀ / 2 ≤ ‖v‖ := by rcases hfar with h | h <;> linarith
    simp only [cutoffCoulomb, hχb u hu, hχb v hv, zero_mul, sub_zero, eNorm_zero]
    exact zero_le
  push Not at hfar
  obtain ⟨hu, hv⟩ := hfar
  rw [endpointPole_of_lt hu, endpointPole_of_lt hv]
  have hA : 0 < ENNReal.ofReal (1 + K * r₀) := ENNReal.ofReal_pos.mpr (by positivity)
  rcases eq_or_ne u 0 with rfl | hu0
  · rcases eq_or_ne v 0 with rfl | hv0
    · rw [sub_self, eNorm_zero]
      exact zero_le
    · rw [eNorm_zero, ENNReal.inv_zero, ENNReal.top_pow two_ne_zero, ENNReal.mul_top hA.ne',
        top_add, top_add,
        ENNReal.mul_top (eNorm_ne_zero.mpr (by simpa using hv0))]
      exact le_top
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [eNorm_zero, ENNReal.inv_zero, ENNReal.top_pow two_ne_zero, ENNReal.mul_top hA.ne',
      top_add, add_top,
      ENNReal.mul_top (eNorm_ne_zero.mpr (by simpa using hu0))]
    exact le_top
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hK : (0 : ℝ) ≤ K := K.2
  have hχu := hχ01 u
  have hLip : |χ u - χ v| ≤ K * ‖u - v‖ := by
    have := hχK.dist_le_mul u v
    rwa [Real.dist_eq, dist_eq_norm] at this
  have hpole := endpoint_abs_inv_norm_sub_le hu0 hv0
  have hinv := endpoint_inv_le ‖v‖ r₀ hvn hr₀
  have hreal : |cutoffCoulomb χ u - cutoffCoulomb χ v| ≤
      ‖u - v‖ * ((1 + K * r₀) * ‖u‖⁻¹ ^ 2 + K / r₀ + ((1 + K * r₀) * ‖v‖⁻¹ ^ 2 + K / r₀)) := by
    have e : cutoffCoulomb χ u - cutoffCoulomb χ v =
        χ u * (‖u‖⁻¹ - ‖v‖⁻¹) + (χ u - χ v) * ‖v‖⁻¹ := by
      unfold cutoffCoulomb
      ring
    have t1 : |χ u * (‖u‖⁻¹ - ‖v‖⁻¹)| ≤ ‖u - v‖ * (‖u‖⁻¹ ^ 2 + ‖v‖⁻¹ ^ 2) / 2 := by
      rw [abs_mul, abs_of_nonneg hχu.1]
      calc χ u * |‖u‖⁻¹ - ‖v‖⁻¹| ≤ 1 * |‖u‖⁻¹ - ‖v‖⁻¹| :=
            mul_le_mul_of_nonneg_right hχu.2 (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hpole
    have t2 : |(χ u - χ v) * ‖v‖⁻¹| ≤ K * ‖u - v‖ * (r₀ * ‖v‖⁻¹ ^ 2 + r₀⁻¹) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hvn.le)]
      exact mul_le_mul hLip hinv (inv_nonneg.mpr hvn.le) (by positivity)
    have t3 : 0 ≤ ‖u - v‖ * ((1 / 2 + K * r₀) * ‖u‖⁻¹ ^ 2 + 1 / 2 * ‖v‖⁻¹ ^ 2 + K / r₀) := by
      positivity
    have e2 : ‖u - v‖ * ((1 + K * r₀) * ‖u‖⁻¹ ^ 2 + K / r₀ + ((1 + K * r₀) * ‖v‖⁻¹ ^ 2 + K / r₀)) -
        (‖u - v‖ * (‖u‖⁻¹ ^ 2 + ‖v‖⁻¹ ^ 2) / 2 + K * ‖u - v‖ * (r₀ * ‖v‖⁻¹ ^ 2 + r₀⁻¹)) =
        ‖u - v‖ * ((1 / 2 + K * r₀) * ‖u‖⁻¹ ^ 2 + 1 / 2 * ‖v‖⁻¹ ^ 2 + K / r₀) := by
      ring
    rw [e]
    have := abs_add_le (χ u * (‖u‖⁻¹ - ‖v‖⁻¹)) ((χ u - χ v) * ‖v‖⁻¹)
    linarith
  have ha : 0 ≤ (1 + K * r₀) * ‖u‖⁻¹ ^ 2 := by positivity
  have hb : 0 ≤ (1 + K * r₀) * ‖v‖⁻¹ ^ 2 := by positivity
  have hc : (0 : ℝ) ≤ K / r₀ := by positivity
  calc ‖cutoffCoulomb χ u - cutoffCoulomb χ v‖ₑ
      = ENNReal.ofReal |cutoffCoulomb χ u - cutoffCoulomb χ v| := Real.eNorm_eq_ofReal_abs _
    _ ≤ ENNReal.ofReal
          (‖u - v‖ * ((1 + K * r₀) * ‖u‖⁻¹ ^ 2 + K / r₀ + ((1 + K * r₀) * ‖v‖⁻¹ ^ 2 + K / r₀))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_add (add_nonneg ha hc)
          (add_nonneg hb hc), ENNReal.ofReal_add ha hc, ENNReal.ofReal_add hb hc,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + K * r₀),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + K * r₀), ofReal_norm,
          endpoint_enorm_inv_sq hu0, endpoint_enorm_inv_sq hv0]

/-- For a cutoff of bounded support, the cut-off Coulomb sum over one site has finitely many
nonzero terms. -/
private theorem endpoint_summable_cutoffCoulomb (M : NeutralMotif Λ) {χ : Phys → ℝ} {b : ℝ}
    (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) (X : Phys) (s : M.Site) :
    Summable fun n : Fin 3 → ℤ => cutoffCoulomb χ (X - crystalNucleus M ⟨s, n⟩) := by
  refine summable_of_ne_finset_zero
    (s := (finite_short_greenVectors Λ (‖X - M.site s‖ + b)).toFinset) fun n hn => ?_
  rw [Set.Finite.mem_toFinset, mem_ofPred_eq, not_le] at hn
  have hR : crystalNucleus M ⟨s, n⟩ = M.site s + greenLatticeVector Λ n := rfl
  have hfar : b ≤ ‖X - crystalNucleus M ⟨s, n⟩‖ := by
    have h1 := norm_sub_norm_le (greenLatticeVector Λ n) (X - M.site s)
    have e : greenLatticeVector Λ n - (X - M.site s) = -(X - crystalNucleus M ⟨s, n⟩) := by
      rw [hR]
      abel
    rw [e, norm_neg] at h1
    linarith
  rw [cutoffCoulomb, hχb _ hfar, zero_mul]

/-- **The cut-off Coulomb sum at two nearby points**, bounded by the pole sums at both points. -/
private theorem endpoint_cutoffSum_sub_le (M : NeutralMotif Λ) {χ : Phys → ℝ} {b d : ℝ}
    (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0) {h : Phys → ℝ≥0∞}
    (hpole : ∀ u v : Phys, ‖u - v‖ ≤ d →
      ‖cutoffCoulomb χ u - cutoffCoulomb χ v‖ₑ ≤ ‖u - v‖ₑ * (h u + h v))
    {X Y : Phys} (hXY : ‖X - Y‖ ≤ d) :
    ‖nuclearCutoffSum M χ X - nuclearCutoffSum M χ Y‖ₑ ≤
      ‖X - Y‖ₑ * (endpointPoleSum M univ h X + endpointPoleSum M univ h Y) := by
  let _ := M.fintypeSite
  unfold nuclearCutoffSum endpointPoleSum
  simp only [indicator_univ]
  rw [← Finset.sum_sub_distrib]
  refine (eNorm_sum_le _ _).trans ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_sub, eNorm_mul, Real.eNorm_of_nonneg (M.charge_pos s).le,
    ← (endpoint_summable_cutoffCoulomb M hχb X s).tsum_sub
      (endpoint_summable_cutoffCoulomb M hχb Y s)]
  calc ENNReal.ofReal (M.charge s) * ‖∑' n : Fin 3 → ℤ,
        (cutoffCoulomb χ (X - crystalNucleus M ⟨s, n⟩) -
          cutoffCoulomb χ (Y - crystalNucleus M ⟨s, n⟩))‖ₑ
      ≤ ENNReal.ofReal (M.charge s) * ∑' n : Fin 3 → ℤ, ‖X - Y‖ₑ *
          (h (X - crystalNucleus M ⟨s, n⟩) + h (Y - crystalNucleus M ⟨s, n⟩)) := by
        gcongr
        refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun n => ?_)
        have e : X - crystalNucleus M ⟨s, n⟩ - (Y - crystalNucleus M ⟨s, n⟩) = X - Y := by abel
        have := hpole (X - crystalNucleus M ⟨s, n⟩) (Y - crystalNucleus M ⟨s, n⟩) (by rwa [e])
        rwa [e] at this
    _ = ‖X - Y‖ₑ * (ENNReal.ofReal (M.charge s) *
          ∑' n : Fin 3 → ℤ, h (X - crystalNucleus M ⟨s, n⟩) +
        ENNReal.ofReal (M.charge s) * ∑' n : Fin 3 → ℤ, h (Y - crystalNucleus M ⟨s, n⟩)) := by
        rw [ENNReal.tsum_mul_left, tsum_add]
        ring

/-- **The nuclear potential at two nearby points.** Off the nuclei it is the Lipschitz regular
part plus the cut-off Coulomb sum; at a nucleus the right side is infinite. -/
private theorem endpoint_potential_sub_le (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G G₁ : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (hG₁ : IsPeriodicGreen Λ G₁)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (Ĝ₁ : GreenLocalRepresentative Λ G₁)
    {χ : Phys → ℝ} {L b d : ℝ} (hL : 0 ≤ L) (hχb : ∀ u, b ≤ ‖u‖ → χ u = 0)
    (hW : ∀ X Y : Phys, (∀ p, crystalNucleus M p ≠ X) → (∀ p, crystalNucleus M p ≠ Y) →
      |nuclearRegular M Ĝ₁.value χ X - nuclearRegular M Ĝ₁.value χ Y| ≤ L * ‖X - Y‖)
    {h : Phys → ℝ≥0∞} (h0 : h 0 = ⊤)
    (hpole : ∀ u v : Phys, ‖u - v‖ ≤ d →
      ‖cutoffCoulomb χ u - cutoffCoulomb χ v‖ₑ ≤ ‖u - v‖ₑ * (h u + h v))
    {X Y : Phys} (hXY : ‖X - Y‖ ≤ d) :
    ‖nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) X) -
        nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl) Y)‖ₑ ≤
      ‖X - Y‖ₑ * (ENNReal.ofReal L + endpointPoleSum M univ h X + endpointPoleSum M univ h Y) := by
  rcases eq_or_ne X Y with rfl | hne
  · rw [sub_self, eNorm_zero]
    exact zero_le
  have hne' : ‖X - Y‖ₑ ≠ 0 := eNorm_ne_zero.mpr (sub_ne_zero.mpr hne)
  by_cases hX : ∀ p, crystalNucleus M p ≠ X
  swap
  · push Not at hX
    obtain ⟨p, hp⟩ := hX
    rw [endpoint_poleSum_eq_top M h0 hp, add_top, top_add, ENNReal.mul_top hne']
    exact le_top
  by_cases hY : ∀ p, crystalNucleus M p ≠ Y
  swap
  · push Not at hY
    obtain ⟨p, hp⟩ := hY
    rw [endpoint_poleSum_eq_top M h0 hp, add_top, ENNReal.mul_top hne']
    exact le_top
  rw [nuclearPotential_eq_regular_add M l hl hG hG₁ Ĝ Ĝ₁ χ hX,
    nuclearPotential_eq_regular_add M l hl hG hG₁ Ĝ Ĝ₁ χ hY]
  have e : nuclearRegular M Ĝ₁.value χ X + nuclearCutoffSum M χ X -
      (nuclearRegular M Ĝ₁.value χ Y + nuclearCutoffSum M χ Y) =
        (nuclearRegular M Ĝ₁.value χ X - nuclearRegular M Ĝ₁.value χ Y) +
          (nuclearCutoffSum M χ X - nuclearCutoffSum M χ Y) := by ring
  have hWe : ‖nuclearRegular M Ĝ₁.value χ X - nuclearRegular M Ĝ₁.value χ Y‖ₑ ≤
      ENNReal.ofReal L * ‖X - Y‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal (hW X Y hX hY)
  rw [e]
  calc _ ≤ ‖nuclearRegular M Ĝ₁.value χ X - nuclearRegular M Ĝ₁.value χ Y‖ₑ +
        ‖nuclearCutoffSum M χ X - nuclearCutoffSum M χ Y‖ₑ := eNorm_add_le _ _
    _ ≤ ENNReal.ofReal L * ‖X - Y‖ₑ +
        ‖X - Y‖ₑ * (endpointPoleSum M univ h X + endpointPoleSum M univ h Y) :=
        add_le_add hWe (endpoint_cutoffSum_sub_le M hχb hpole hXY)
    _ = _ := by ring

/-! ## 6. Localization, chart integrals and the coefficient average -/

/-- **Localization by (C2).** At a chart point `x_θ` within `2D` of `c`, a pole sum evaluated
within `r₀ - ρ` of `x_θ`, for a profile vanishing off the ball of radius `ρ`, only sees nuclei
within `2D + r₀` of `c`; and there `ρ(θ) ≤ C₂`. -/
private theorem endpoint_localize (M : NeutralMotif Λ) (S : Lattice) (c : Phys) {D r₀ C₂ ρh : ℝ}
    {ρ : Cell → ℝ} (hsup : NuclearSup M S c (2 * D + r₀) ρ C₂ r₀) {h : Phys → ℝ≥0∞}
    (hh : ∀ u, ρh ≤ ‖u‖ → h u = 0) (θ : Cell) {Z : Phys}
    (hZ : ‖Z - chartPoint S c θ‖ + ρh ≤ r₀) :
    (chartPoint S c ⁻¹' ball c (2 * D)).indicator (fun θ => ENNReal.ofReal (ρ θ)) θ *
        endpointPoleSum M univ h Z ≤
      ENNReal.ofReal C₂ * endpointPoleSum M (closedBall c (2 * D + r₀)) h Z := by
  let _ := M.fintypeSite
  by_cases hθ : θ ∈ chartPoint S c ⁻¹' ball c (2 * D)
  swap
  · rw [indicator_of_notMem hθ, zero_mul]
    exact zero_le
  rw [indicator_of_mem hθ]
  have hxc : ‖chartPoint S c θ - c‖ < 2 * D := by
    have := mem_preimage.mp hθ
    rwa [mem_ball, dist_eq_norm] at this
  unfold endpointPoleSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [mul_left_comm, mul_left_comm (ENNReal.ofReal C₂)]
  gcongr ENNReal.ofReal (M.charge s) * ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [indicator_univ]
  by_cases hz : h (Z - crystalNucleus M ⟨s, n⟩) = 0
  · simp only [hz, mul_zero]
    exact zero_le
  have hnear : ‖Z - crystalNucleus M ⟨s, n⟩‖ < ρh := by
    by_contra hc
    exact hz (hh _ (not_lt.mp hc))
  have hxR : ‖chartPoint S c θ - crystalNucleus M ⟨s, n⟩‖ ≤ r₀ := by
    have := norm_sub_le_norm_sub_add_norm_sub (chartPoint S c θ) Z (crystalNucleus M ⟨s, n⟩)
    rw [norm_sub_rev (chartPoint S c θ) Z] at this
    linarith
  have hRc : ‖crystalNucleus M ⟨s, n⟩ - c‖ ≤ 2 * D + r₀ := by
    have := norm_sub_le_norm_sub_add_norm_sub (crystalNucleus M ⟨s, n⟩) (chartPoint S c θ) c
    rw [norm_sub_rev (crystalNucleus M ⟨s, n⟩) (chartPoint S c θ)] at this
    linarith
  have hρθ : ρ θ ≤ C₂ := by
    have := hsup ⟨s, n⟩ hRc (chartPoint S c θ - crystalNucleus M ⟨s, n⟩) hxR
    rw [add_sub_cancel, cellPoint_chartPoint] at this
    exact (le_abs_self _).trans this
  rw [indicator_of_mem (mem_closedBall_iff_norm.mpr hRc)]
  gcongr

/-- A chart integral is at most the integral over physical space. -/
private theorem endpoint_lintegral_chart_le (S : Lattice) (c : Phys) {f : Phys → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ θ, f (chartPoint S c θ) ∂cellMeasure S ≤ ∫⁻ x, f x :=
  ((measurePreserving_hardyChartPosition S (centredChart S c)).lintegral_comp hf).trans_le
    (setLIntegral_le_lintegral _ _)

/-- The mass of `ρ` over the chart points within `2D` of `c`. -/
private theorem endpoint_lintegral_mass_le (S : Lattice) (c : Phys) (D : ℝ) (ρ : Cell → ℝ) :
    ∫⁻ θ, (chartPoint S c ⁻¹' ball c (2 * D)).indicator (fun θ => ENNReal.ofReal (ρ θ)) θ
        ∂cellMeasure S ≤
      ∫⁻ θ in radialCoreBall S c (2 * D), ENNReal.ofReal (ρ θ) ∂cellMeasure S := by
  rw [lintegral_indicator (measurable_chartPoint S c measurableSet_ball)]
  exact lintegral_mono_set fun θ hθ =>
    ⟨chartPoint S c θ, ball_subset_closedBall hθ, cellPoint_chartPoint S c θ⟩

private theorem endpoint_continuous_lead (c : Phys) (ℓ : ℝ) :
    Continuous fun p : Coeff × Phys => lead c ℓ p.1 p.2 := by
  unfold lead trig
  fun_prop

/-- **The coefficient average of one pole along the lead.** For `0 ≤ s ≤ ρ/6`,
`E_a P(y + s Z_a(x)) ≤ P'(y)` with `P = 1_{|·| < ρ} (A |·|⁻² + B)` and
`P' = 1_{|·| < 7ρ/6} (48π ν_max A |·|⁻² + (4π/3) ν_max B)`. -/
private theorem endpoint_lintegral_pole_lead_le {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) {Bν : ℝ}
    (hBν : ∀ z, radialLaw ζ z ≤ Bν) (c : Phys) (ℓ : ℝ) (x y : Phys) {ρ A B s : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s) (hsρ : s ≤ ρ / 6) :
    ∫⁻ a, endpointPole ρ A B (y + s • lead c ℓ a x) ∂coeffMeasure ζ ≤
      endpointPole (7 * ρ / 6) (Bν * A * (48 * Real.pi)) (Bν * B * (Real.pi * 4 / 3)) y := by
  have hBν0 : 0 ≤ Bν := (radialLaw_nonneg hζ 0).trans (hBν 0)
  have hm : Measurable fun z : Phys => endpointPole ρ A B (y + s • z) :=
    (endpoint_measurable_pole ρ A B).comp (measurable_const.add (measurable_id.const_smul s))
  rw [lintegral_lead_coeffMeasure ζ hζ c ℓ x hm]
  have hpt : ∀ z : Phys, ENNReal.ofReal (radialLaw ζ z) * endpointPole ρ A B (y + s • z) ≤
      (ball (0 : Phys) 1).indicator
        (fun z => ENNReal.ofReal Bν * endpointPole ρ A B (y + s • z)) z := by
    intro z
    by_cases hz : z ∈ ball (0 : Phys) 1
    · rw [indicator_of_mem hz]
      gcongr
      exact hBν z
    · rw [indicator_of_notMem hz,
        radialLaw_eq_zero hζ (not_lt.mp fun h => hz (mem_ball_zero_iff.mpr h)),
        ENNReal.ofReal_zero, zero_mul]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator measurableSet_ball]
  by_cases hy : ‖y‖ < 7 * ρ / 6
  · rw [endpointPole_of_lt hy]
    calc ∫⁻ z in ball (0 : Phys) 1, ENNReal.ofReal Bν * endpointPole ρ A B (y + s • z)
        ≤ ∫⁻ z in ball (0 : Phys) 1, ENNReal.ofReal Bν *
            (ENNReal.ofReal A * ‖y + s • z‖ₑ⁻¹ ^ 2 + ENNReal.ofReal B) :=
          lintegral_mono fun z => by
            gcongr
            exact endpointPole_le ρ A B _
      _ ≤ ENNReal.ofReal Bν * (ENNReal.ofReal A * (ENNReal.ofReal (48 * Real.pi) * ‖y‖ₑ⁻¹ ^ 2) +
              ENNReal.ofReal B * (ENNReal.ofReal 1 ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3))) := by
          have hmz : Measurable fun z : Phys => ‖y + s • z‖ₑ⁻¹ ^ 2 :=
            endpoint_measurable_inv_sq.comp (measurable_const.add (measurable_id.const_smul s))
          rw [lintegral_const_mul _ ((hmz.const_mul _).add_const _),
            lintegral_add_left (hmz.const_mul _), lintegral_const_mul _ hmz,
            setLIntegral_const, EuclideanSpace.volume_ball_fin_three]
          gcongr
          exact endpoint_lintegral_ball_inv_sq_le y hs
      _ = _ := by
          rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_mul (mul_nonneg hBν0 hA),
            ENNReal.ofReal_mul hBν0, ENNReal.ofReal_mul (mul_nonneg hBν0 hB),
            ENNReal.ofReal_mul hBν0]
          ring
  · have hzero : ∀ z ∈ ball (0 : Phys) 1,
        ENNReal.ofReal Bν * endpointPole ρ A B (y + s • z) ≤ 0 := by
      intro z hz
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1 : ‖s • z‖ ≤ s := by
        rw [norm_smul, Real.norm_of_nonneg hs]
        nlinarith [norm_nonneg z]
      have h2 : ‖y‖ ≤ ‖y + s • z‖ + ‖s • z‖ := by
        simpa using norm_sub_le (y + s • z) (s • z)
      rw [endpointPole_eq_zero (by linarith), mul_zero]
    calc ∫⁻ z in ball (0 : Phys) 1, ENNReal.ofReal Bν * endpointPole ρ A B (y + s • z)
        ≤ ∫⁻ _ in ball (0 : Phys) 1, 0 := setLIntegral_mono measurable_const hzero
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le

/-- The coefficient average of a pole sum at the reference point. -/
private theorem endpoint_lintegral_poleSum_lead_le (M : NeutralMotif Λ) {ζ : Coeff → ℝ}
    (hζ : CoeffSmear ζ) {Bν : ℝ} (hBν : ∀ z, radialLaw ζ z ≤ Bν) (c : Phys) (ℓ : ℝ) (x : Phys)
    {ρ A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s) (hsρ : s ≤ ρ / 6) :
    ∫⁻ a, endpointPoleSum M univ (endpointPole ρ A B) (x + s • lead c ℓ a x) ∂coeffMeasure ζ ≤
      endpointPoleSum M univ
        (endpointPole (7 * ρ / 6) (Bν * A * (48 * Real.pi)) (Bν * B * (Real.pi * 4 / 3))) x := by
  let _ := M.fintypeSite
  have hm : ∀ R : Phys, Measurable fun a : Coeff =>
      endpointPole ρ A B (x + s • lead c ℓ a x - R) := by
    intro R
    have hc : Continuous fun a : Coeff => x + s • lead c ℓ a x - R := by
      unfold lead trig
      fun_prop
    exact (endpoint_measurable_pole ρ A B).comp hc.measurable
  unfold endpointPoleSum
  simp only [indicator_univ]
  rw [lintegral_finsetSum' _ fun i _ =>
    ((Measurable.tsum fun n => hm (crystalNucleus M ⟨i, n⟩)).const_mul _).aemeasurable]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lintegral_const_mul _ (Measurable.tsum fun n => hm (crystalNucleus M ⟨i, n⟩)),
    lintegral_tsum fun n => (hm (crystalNucleus M ⟨i, n⟩)).aemeasurable]
  gcongr ENNReal.ofReal (M.charge i) * ?_
  refine tsum_le_tsum fun n => ?_
  have e : ∀ a : Coeff, x + s • lead c ℓ a x - crystalNucleus M ⟨i, n⟩ =
      (x - crystalNucleus M ⟨i, n⟩) + s • lead c ℓ a x := fun a => by abel
  simp only [e]
  exact endpoint_lintegral_pole_lead_le hζ hBν c ℓ x _ hA hB hs hsρ

/-! ## 7. The two endpoints and the assembly -/

/-- **The pointwise bound.** For maps `φ`, `ψ` equal to the identity outside the ball of radius
`2D` about `c`, with `|φ - id| ≤ r₀/8` and `|φ - ψ| ≤ δ ≤ r₀/4`, the integrand at `θ` is at most
`δ (L ρ(θ) + C₂ Σ_{|R - c| ≤ 2D + r₀} Z_R P(φ(x_θ) - R) + ρ(θ) Σ_R Z_R P(ψ(x_θ) - R))`, the
density restricted to the chart points within `2D` of `c`. -/
private theorem endpoint_pointwise (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G G₁ : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (hG₁ : IsPeriodicGreen Λ G₁)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) (Ĝ₁ : GreenLocalRepresentative Λ G₁)
    {χ : Phys → ℝ} {L r₀ C₂ δ D : ℝ} (hL : 0 ≤ L) (hχb : ∀ u, r₀ / 2 ≤ ‖u‖ → χ u = 0)
    (hW : ∀ X Y : Phys, (∀ p, crystalNucleus M p ≠ X) → (∀ p, crystalNucleus M p ≠ Y) →
      |nuclearRegular M Ĝ₁.value χ X - nuclearRegular M Ĝ₁.value χ Y| ≤ L * ‖X - Y‖)
    {P : Phys → ℝ≥0∞} (hP0 : P 0 = ⊤) (hPs : ∀ u : Phys, 3 * r₀ / 4 ≤ ‖u‖ → P u = 0)
    (hPp : ∀ u v : Phys, ‖u - v‖ ≤ r₀ / 4 →
      ‖cutoffCoulomb χ u - cutoffCoulomb χ v‖ₑ ≤ ‖u - v‖ₑ * (P u + P v))
    {c : Phys} {ρ : Cell → ℝ} (hsup : NuclearSup M (Λ.supercell l hl) c (2 * D + r₀) ρ C₂ r₀)
    (hδ : δ ≤ r₀ / 4) {φ ψ : Phys → Phys} (hid : ∀ x, 2 * D ≤ ‖x - c‖ → φ x = x ∧ ψ x = x)
    (hφ : ∀ x, ‖φ x - x‖ ≤ r₀ / 8) (hφψ : ∀ x, ‖φ x - ψ x‖ ≤ δ) (θ : Cell) :
    ENNReal.ofReal (ρ θ) *
        ‖nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c φ θ) -
          nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
            (ψ (chartPoint (Λ.supercell l hl) c θ)))‖ₑ ≤
      ENNReal.ofReal δ *
        (ENNReal.ofReal L * (chartPoint (Λ.supercell l hl) c ⁻¹' ball c (2 * D)).indicator
            (fun θ => ENNReal.ofReal (ρ θ)) θ +
          ENNReal.ofReal C₂ * endpointPoleSum M (closedBall c (2 * D + r₀)) P
            (φ (chartPoint (Λ.supercell l hl) c θ)) +
          (chartPoint (Λ.supercell l hl) c ⁻¹' ball c (2 * D)).indicator
              (fun θ => ENNReal.ofReal (ρ θ)) θ *
            endpointPoleSum M univ P (ψ (chartPoint (Λ.supercell l hl) c θ))) := by
  set x := chartPoint (Λ.supercell l hl) c θ with hx
  set U := chartPoint (Λ.supercell l hl) c ⁻¹' ball c (2 * D) with hU
  by_cases hθ : θ ∈ U
  · have hind : U.indicator (fun θ => ENNReal.ofReal (ρ θ)) θ = ENNReal.ofReal (ρ θ) :=
      indicator_of_mem hθ _
    have hXYe : ‖φ x - ψ x‖ₑ ≤ ENNReal.ofReal δ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hφψ x)
    have hV := endpoint_potential_sub_le M l hl hG hG₁ Ĝ Ĝ₁ hL hχb hW hP0 hPp
      ((hφψ x).trans hδ)
    have hloc := endpoint_localize M (Λ.supercell l hl) c hsup hPs θ (Z := φ x)
      (by rw [← hx]; have := hφ x; have := norm_nonneg (φ x - x); linarith)
    rw [← hind]
    calc _ ≤ U.indicator (fun θ => ENNReal.ofReal (ρ θ)) θ *
          (ENNReal.ofReal δ * (ENNReal.ofReal L + endpointPoleSum M univ P (φ x) +
            endpointPoleSum M univ P (ψ x))) := by
          gcongr
          exact hV.trans (by gcongr)
      _ = ENNReal.ofReal δ * (ENNReal.ofReal L * U.indicator (fun θ => ENNReal.ofReal (ρ θ)) θ +
            U.indicator (fun θ => ENNReal.ofReal (ρ θ)) θ * endpointPoleSum M univ P (φ x) +
            U.indicator (fun θ => ENNReal.ofReal (ρ θ)) θ * endpointPoleSum M univ P (ψ x)) := by
          ring
      _ ≤ _ := by gcongr
  · have hfar : 2 * D ≤ ‖x - c‖ := by
      have h := hθ
      rw [hU, mem_preimage, mem_ball, dist_eq_norm, not_lt] at h
      exact h
    have h1 : cellPush (Λ.supercell l hl) c φ θ = cellPoint (Λ.supercell l hl) x := by
      rw [cellPush, ← hx, (hid x hfar).1]
    rw [h1, (hid x hfar).2, sub_self, eNorm_zero, mul_zero]
    exact zero_le

/-- **The flow endpoint.** After a measure-preserving map, the localized pole sum integrates to
the number of nuclei times the pole integral. -/
private theorem endpoint_flow_term (M : NeutralMotif Λ) (S : Lattice) {P : Phys → ℝ≥0∞}
    (hPm : Measurable P) {KP KN C₂ R : ℝ} (hPI : ∫⁻ u, P u = ENNReal.ofReal KP) {c : Phys}
    (hN : endpointCount M (closedBall c R) ≤ ENNReal.ofReal KN) {φ : Phys → Phys}
    (hφ : MeasurePreserving φ volume volume) :
    ∫⁻ θ, ENNReal.ofReal C₂ * endpointPoleSum M (closedBall c R) P (φ (chartPoint S c θ))
        ∂cellMeasure S ≤
      ENNReal.ofReal (max C₂ 0) * (ENNReal.ofReal KN * ENNReal.ofReal KP) := by
  have hm : Measurable fun x => endpointPoleSum M (closedBall c R) P (φ x) :=
    (endpoint_measurable_poleSum M _ hPm).comp hφ.measurable
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr ?_ * ?_
  · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · calc _ ≤ ∫⁻ x, endpointPoleSum M (closedBall c R) P (φ x) :=
          endpoint_lintegral_chart_le _ c hm
      _ = ∫⁻ x, endpointPoleSum M (closedBall c R) P x :=
          hφ.lintegral_comp (endpoint_measurable_poleSum M _ hPm)
      _ = endpointCount M (closedBall c R) * ∫⁻ u, P u := endpoint_lintegral_poleSum M _ hPm
      _ ≤ _ := by
          rw [hPI]
          gcongr

/-- **The reference endpoint.** Tonelli, the coefficient average `E_a P(ψ_a(x) - R) ≤ P'(x - R)`
and localization. -/
private theorem endpoint_reference_term (M : NeutralMotif Λ) (S : Lattice) {μ : Measure Coeff}
    [SFinite μ] {P P' : Phys → ℝ≥0∞} (hPm : Measurable P) (hP'm : Measurable P')
    {r₀ C₂ D KP' KN : ℝ} (hP's : ∀ u : Phys, 7 * r₀ / 8 ≤ ‖u‖ → P' u = 0) (hr₀ : 0 < r₀)
    (hP'I : ∫⁻ u, P' u = ENNReal.ofReal KP') {c : Phys}
    (hN : endpointCount M (closedBall c (2 * D + r₀)) ≤ ENNReal.ofReal KN) {ρ : Cell → ℝ}
    (hρ : AEMeasurable ρ (cellMeasure S)) (hsup : NuclearSup M S c (2 * D + r₀) ρ C₂ r₀)
    {ψ : Coeff → Phys → Phys} (hψ : Measurable fun p : Coeff × Cell => ψ p.1 (chartPoint S c p.2))
    (havg : ∀ x, ∫⁻ a, endpointPoleSum M univ P (ψ a x) ∂μ ≤ endpointPoleSum M univ P' x) :
    ∫⁻ a, ∫⁻ θ, (chartPoint S c ⁻¹' ball c (2 * D)).indicator (fun θ => ENNReal.ofReal (ρ θ)) θ *
        endpointPoleSum M univ P (ψ a (chartPoint S c θ)) ∂cellMeasure S ∂μ ≤
      ENNReal.ofReal (max C₂ 0) * (ENNReal.ofReal KN * ENNReal.ofReal KP') := by
  have hUm : MeasurableSet (chartPoint S c ⁻¹' ball c (2 * D)) :=
    measurable_chartPoint S c measurableSet_ball
  have hρU : AEMeasurable ((chartPoint S c ⁻¹' ball c (2 * D)).indicator
      fun θ => ENNReal.ofReal (ρ θ)) (cellMeasure S) :=
    hρ.ennreal_ofReal.indicator hUm
  have hindne : ∀ θ, (chartPoint S c ⁻¹' ball c (2 * D)).indicator
      (fun θ => ENNReal.ofReal (ρ θ)) θ ≠ ⊤ := by
    intro θ
    by_cases h : θ ∈ chartPoint S c ⁻¹' ball c (2 * D)
    · rw [indicator_of_mem h]
      exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem h]
      exact ENNReal.zero_ne_top
  rw [lintegral_lintegral_swap
    (hρU.comp_snd.mul ((endpoint_measurable_poleSum M univ hPm).comp hψ).aemeasurable)]
  calc _ = ∫⁻ θ, (chartPoint S c ⁻¹' ball c (2 * D)).indicator
          (fun θ => ENNReal.ofReal (ρ θ)) θ *
        ∫⁻ a, endpointPoleSum M univ P (ψ a (chartPoint S c θ)) ∂μ ∂cellMeasure S :=
        lintegral_congr fun θ => lintegral_const_mul' _ _ (hindne θ)
    _ ≤ ∫⁻ θ, (chartPoint S c ⁻¹' ball c (2 * D)).indicator
          (fun θ => ENNReal.ofReal (ρ θ)) θ *
        endpointPoleSum M univ P' (chartPoint S c θ) ∂cellMeasure S :=
        lintegral_mono fun θ => by
          gcongr
          exact havg _
    _ ≤ ∫⁻ θ, ENNReal.ofReal C₂ * endpointPoleSum M (closedBall c (2 * D + r₀)) P'
          (chartPoint S c θ) ∂cellMeasure S :=
        lintegral_mono fun θ => endpoint_localize M S c hsup hP's θ (by
          rw [sub_self, norm_zero]
          linarith)
    _ = ENNReal.ofReal C₂ * ∫⁻ θ, endpointPoleSum M (closedBall c (2 * D + r₀)) P'
          (chartPoint S c θ) ∂cellMeasure S :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr ?_ * ?_
        · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        · calc _ ≤ ∫⁻ x, endpointPoleSum M (closedBall c (2 * D + r₀)) P' x :=
                endpoint_lintegral_chart_le _ c (endpoint_measurable_poleSum M _ hP'm)
            _ = endpointCount M (closedBall c (2 * D + r₀)) * ∫⁻ u, P' u :=
                endpoint_lintegral_poleSum M _ hP'm
            _ ≤ _ := by
                rw [hP'I]
                gcongr

/-- **Assembly.** A pointwise bound by three terms, two bounded for every coefficient vector and
one bounded after the coefficient average, integrates against a probability measure. -/
private theorem endpoint_assemble {μ : Measure Coeff} [IsProbabilityMeasure μ] {ν : Measure Cell}
    {F f₂ f₃ : Coeff → Cell → ℝ≥0∞} {f₁ : Cell → ℝ≥0∞} {δ : ℝ} {K₁ K₂ K₃ : ℝ≥0∞}
    (hf₁ : AEMeasurable f₁ ν) (hf₂ : ∀ a, AEMeasurable (f₂ a) ν)
    (hpt : ∀ᵐ a ∂μ, ∀ θ, F a θ ≤ ENNReal.ofReal δ * (f₁ θ + f₂ a θ + f₃ a θ))
    (h₁ : ∫⁻ θ, f₁ θ ∂ν ≤ K₁) (h₂ : ∀ a, ∫⁻ θ, f₂ a θ ∂ν ≤ K₂)
    (h₃ : ∫⁻ a, ∫⁻ θ, f₃ a θ ∂ν ∂μ ≤ K₃) :
    ∫⁻ a, ∫⁻ θ, F a θ ∂ν ∂μ ≤ ENNReal.ofReal δ * (K₁ + K₂ + K₃) := by
  calc ∫⁻ a, ∫⁻ θ, F a θ ∂ν ∂μ
      ≤ ∫⁻ a, ∫⁻ θ, ENNReal.ofReal δ * (f₁ θ + f₂ a θ + f₃ a θ) ∂ν ∂μ :=
        lintegral_mono_ae (hpt.mono fun a ha => lintegral_mono fun θ => ha θ)
    _ ≤ ∫⁻ a, ENNReal.ofReal δ * (K₁ + K₂ + ∫⁻ θ, f₃ a θ ∂ν) ∂μ := by
        refine lintegral_mono fun a => ?_
        have hf₁₂ : AEMeasurable (fun θ => f₁ θ + f₂ a θ) ν := hf₁.add (hf₂ a)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hf₁₂,
          lintegral_add_left' hf₁]
        gcongr
        exact h₂ a
    _ = ENNReal.ofReal δ * (K₁ + K₂ + ∫⁻ a, ∫⁻ θ, f₃ a θ ∂ν ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr

/-- Elementary bounds on the parameters: `C_f t ≤ r₀/8`, `t ≤ r₀/8` and
`C_f (tℓ/D + t²/ℓ) ≤ r₀/4` for `1 ≤ ℓ ≤ D` and `0 ≤ t ≤ min 1 (r₀/(8(C_f + 1)))`. -/
private theorem endpoint_params {Cf r₀ D ℓ t : ℝ} (hCf : 0 ≤ Cf) (hℓ : 1 ≤ ℓ)
    (hℓD : ℓ ≤ D) (ht : 0 ≤ t) (htt₀ : t ≤ min 1 (r₀ / (8 * (Cf + 1)))) :
    Cf * t ≤ r₀ / 8 ∧ t ≤ r₀ / 8 ∧ Cf * (t * ℓ / D + t ^ 2 / ℓ) ≤ r₀ / 4 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hD0 : 0 < D := by linarith
  have ht1 : t ≤ 1 := htt₀.trans (min_le_left _ _)
  have htr : t * (8 * (Cf + 1)) ≤ r₀ :=
    (le_div_iff₀ (by positivity)).mp (htt₀.trans (min_le_right _ _))
  have hCft : Cf * t ≤ r₀ / 8 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_nonneg ht hCf]
  refine ⟨hCft, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_nonneg ht hCf]
  · have h1 : t * ℓ / D ≤ t := by
      rw [div_le_iff₀ hD0]
      nlinarith
    have h2 : t ^ 2 / ℓ ≤ t := by
      rw [div_le_iff₀ hℓ0]
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left (show t * ℓ / D + t ^ 2 / ℓ ≤ 2 * t by linarith) hCf
    linarith

/-- The final bound as one real number. -/
private theorem endpoint_final_eq {Cf L Cm C₂ KN KP KP' e D : ℝ} (hCf : 0 ≤ Cf) (hL : 0 ≤ L)
    (hKN0 : 0 ≤ KN) (hKP0 : 0 ≤ KP) (hKP0' : 0 ≤ KP') (he0 : 0 ≤ e) (hD0 : 0 ≤ D) :
    ENNReal.ofReal (Cf * e) *
      (ENNReal.ofReal L * ENNReal.ofReal (max Cm 0 * (1 + D ^ 3)) +
        ENNReal.ofReal (max C₂ 0) * (ENNReal.ofReal (KN * (1 + D ^ 3)) * ENNReal.ofReal KP) +
        ENNReal.ofReal (max C₂ 0) * (ENNReal.ofReal (KN * (1 + D ^ 3)) * ENNReal.ofReal KP')) =
      ENNReal.ofReal (Cf * (L * max Cm 0 + max C₂ 0 * (KN * (KP + KP'))) * e * (1 + D ^ 3)) := by
  have hCm : 0 ≤ max Cm 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hD3 : 0 ≤ 1 + D ^ 3 := by positivity
  have hKND : 0 ≤ KN * (1 + D ^ 3) := mul_nonneg hKN0 hD3
  have hδ0 : 0 ≤ Cf * e := mul_nonneg hCf he0
  rw [show Cf * (L * max Cm 0 + max C₂ 0 * (KN * (KP + KP'))) * e * (1 + D ^ 3) =
      Cf * e * (L * (max Cm 0 * (1 + D ^ 3)) + max C₂ 0 * (KN * (1 + D ^ 3) * KP) +
        max C₂ 0 * (KN * (1 + D ^ 3) * KP')) by ring,
    ENNReal.ofReal_mul hδ0, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hL,
    ENNReal.ofReal_mul hC₂, ENNReal.ofReal_mul hC₂, ENNReal.ofReal_mul hKND,
    ENNReal.ofReal_mul hKND]

/-- **The endpoint comparison for fixed constants.** The profiles `P`, `P'`, the regular part
and the counting bound are the data fixed in `endpoint_comparison`. -/
private theorem endpoint_core (M : NeutralMotif Λ) {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ)
    {C₂ r₀ Cm Cf L KP KP' KN : ℝ} (hr₀ : 0 < r₀) (hCf : 0 ≤ Cf) (hL : 0 ≤ L) (hKN0 : 0 ≤ KN)
    (hKP0 : 0 ≤ KP) (hKP0' : 0 ≤ KP')
    (hflow₁ : ∀ (c : Phys) (D ℓ : ℝ) (a : Coeff), 0 < ℓ → ℓ ≤ D → ‖a‖ ≤ 1 → ∀ (t : ℝ) (x : Phys),
      ‖flow c D ℓ a t x - x‖ ≤ Cf * |t|)
    (hflow₃ : ∀ (c : Phys) (D ℓ : ℝ) (a : Coeff), 0 < ℓ → ℓ ≤ D → ‖a‖ ≤ 1 → ∀ (t : ℝ) (x : Phys),
      ‖flow c D ℓ a t x - (x + (t * cutoffAt c D x) • lead c ℓ a x)‖ ≤
        Cf * (|t| * ℓ / D + t ^ 2 / ℓ))
    {χ : Phys → ℝ} (hχb : ∀ u, r₀ / 2 ≤ ‖u‖ → χ u = 0) {G₁ : Cell → ℝ}
    (hG₁ : IsPeriodicGreen Λ G₁) (Ĝ₁ : GreenLocalRepresentative Λ G₁)
    (hW : ∀ X Y : Phys, (∀ p, crystalNucleus M p ≠ X) → (∀ p, crystalNucleus M p ≠ Y) →
      |nuclearRegular M Ĝ₁.value χ X - nuclearRegular M Ĝ₁.value χ Y| ≤ L * ‖X - Y‖)
    {P P' : Phys → ℝ≥0∞} (hPm : Measurable P) (hP'm : Measurable P') (hP0 : P 0 = ⊤)
    (hPs : ∀ u : Phys, 3 * r₀ / 4 ≤ ‖u‖ → P u = 0)
    (hP's : ∀ u : Phys, 7 * r₀ / 8 ≤ ‖u‖ → P' u = 0)
    (hPp : ∀ u v : Phys, ‖u - v‖ ≤ r₀ / 4 →
      ‖cutoffCoulomb χ u - cutoffCoulomb χ v‖ₑ ≤ ‖u - v‖ₑ * (P u + P v))
    (hPavg : ∀ (c : Phys) (ℓ : ℝ) (x : Phys) (s : ℝ), 0 ≤ s → s ≤ r₀ / 8 →
      ∫⁻ a, endpointPoleSum M univ P (x + s • lead c ℓ a x) ∂coeffMeasure ζ ≤
        endpointPoleSum M univ P' x)
    (hPI : ∫⁻ u, P u = ENNReal.ofReal KP) (hP'I : ∫⁻ u, P' u = ENNReal.ofReal KP')
    (hKN : ∀ (c : Phys) (D : ℝ), 1 ≤ D →
      endpointCount M (closedBall c (2 * D + r₀)) ≤ ENNReal.ofReal (KN * (1 + D ^ 3)))
    {l : ℕ} {hl : 1 ≤ l} {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G) {c : Phys} {D ℓ t : ℝ} (hℓ : 1 ≤ ℓ)
    (hℓD : ℓ ≤ D) (ht : 0 ≤ t) (htt₀ : t ≤ min 1 (r₀ / (8 * (Cf + 1)))) {ρ : Cell → ℝ}
    (hρ : AEMeasurable ρ (cellMeasure (Λ.supercell l hl)))
    (hsup : NuclearSup M (Λ.supercell l hl) c (2 * D + r₀) ρ C₂ r₀)
    (hmass : (∫⁻ θ in radialCoreBall (Λ.supercell l hl) c (2 * D), ENNReal.ofReal (ρ θ)
        ∂cellMeasure (Λ.supercell l hl)) ≤ ENNReal.ofReal (Cm * (1 + D ^ 3))) :
    (∫⁻ a, ∫⁻ θ, ENNReal.ofReal (ρ θ) *
        ‖nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c (flow c D ℓ a t) θ) -
          nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
            (referenceMap c D ℓ t a (chartPoint (Λ.supercell l hl) c θ)))‖ₑ
        ∂cellMeasure (Λ.supercell l hl) ∂coeffMeasure ζ) ≤
      ENNReal.ofReal (Cf * (L * max Cm 0 + max C₂ 0 * (KN * (KP + KP'))) *
        (t * ℓ / D + t ^ 2 / ℓ) * (1 + D ^ 3)) := by
  have := coeffMeasure_isProbability hζ
  have hℓ0 : 0 < ℓ := by linarith
  have hD0 : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  obtain ⟨hCft, ht8, hδ⟩ := endpoint_params hCf hℓ hℓD ht htt₀
  have he0 : 0 ≤ t * ℓ / D + t ^ 2 / ℓ := by positivity
  -- Measurability.
  have hcut : Continuous (cutoffAt c D) := (cutoffAt_contDiff c D).continuous
  have hrefc : Continuous fun q : Coeff × Phys => referenceMap c D ℓ t q.1 q.2 :=
    continuous_snd.add ((continuous_const.mul (hcut.comp continuous_snd)).smul
      (endpoint_continuous_lead c ℓ))
  have hpair : Measurable fun p : Coeff × Cell => (p.1, chartPoint (Λ.supercell l hl) c p.2) := by
    have h₁ : Measurable fun p : Coeff × Cell => chartPoint (Λ.supercell l hl) c p.2 :=
      (measurable_chartPoint _ c).comp measurable_snd
    have h₂ : Measurable fun p : Coeff × Cell => p.1 := measurable_fst
    exact h₂.prodMk h₁
  have hjoint : Measurable fun p : Coeff × Cell =>
      referenceMap c D ℓ t p.1 (chartPoint (Λ.supercell l hl) c p.2) := by
    have h := hrefc.measurable.comp hpair
    exact h
  have hρU : AEMeasurable (fun θ => ENNReal.ofReal L *
      (chartPoint (Λ.supercell l hl) c ⁻¹' ball c (2 * D)).indicator
        (fun θ => ENNReal.ofReal (ρ θ)) θ) (cellMeasure (Λ.supercell l hl)) :=
    (hρ.ennreal_ofReal.indicator (measurable_chartPoint _ c measurableSet_ball)).const_mul _
  have hf₂ : ∀ a : Coeff, AEMeasurable (fun θ =>
      ENNReal.ofReal C₂ * endpointPoleSum M (closedBall c (2 * D + r₀)) P
        (flow c D ℓ a t (chartPoint (Λ.supercell l hl) c θ))) (cellMeasure (Λ.supercell l hl)) :=
    fun a => ((((endpoint_measurable_poleSum M _ hPm).comp
      (flow_contDiff c a hℓ0 hℓD t).continuous.measurable).comp
        (measurable_chartPoint _ c)).const_mul _).aemeasurable
  -- The mass on the core ball.
  have hmassU : ∫⁻ θ, ENNReal.ofReal L *
        (chartPoint (Λ.supercell l hl) c ⁻¹' ball c (2 * D)).indicator
          (fun θ => ENNReal.ofReal (ρ θ)) θ ∂cellMeasure (Λ.supercell l hl) ≤
      ENNReal.ofReal L * ENNReal.ofReal (max Cm 0 * (1 + D ^ 3)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact (endpoint_lintegral_mass_le _ c D ρ).trans (hmass.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  -- The pointwise bound for almost every coefficient vector.
  have hpt := (coeffMeasure_ae_norm_lt hζ).mono fun a ha => endpoint_pointwise M l hl hG hG₁ Ĝ Ĝ₁
    hL hχb hW hP0 hPs hPp hsup hδ (φ := flow c D ℓ a t) (ψ := referenceMap c D ℓ t a)
    (fun x hx => ⟨flow_eq_self a hℓ0 hℓD hx t, referenceMap_eq_self hD0 ℓ t a hx⟩)
    (fun x => by
      have := hflow₁ c D ℓ a hℓ0 hℓD ha.le t x
      rw [abs_of_nonneg ht] at this
      linarith)
    (fun x => by
      have := hflow₃ c D ℓ a hℓ0 hℓD ha.le t x
      rwa [abs_of_nonneg ht] at this)
  rw [← endpoint_final_eq hCf hL hKN0 hKP0 hKP0' he0 hD0.le]
  exact endpoint_assemble hρU hf₂ hpt hmassU
    (fun a => endpoint_flow_term M _ hPm hPI (hKN c D hD1) (flow_measurePreserving c a hℓ0 hℓD t))
    (endpoint_reference_term M _ hPm hP'm hP's hr₀ hP'I (hKN c D hD1) hρ hsup hjoint
      fun x => hPavg c ℓ x _ (mul_nonneg ht (cutoffAt_nonneg _ _ _))
        ((mul_le_of_le_one_right ht (cutoffAt_le_one _ _ _)).trans ht8))

/-! ## 8. The endpoint comparison -/

/-- **Endpoint comparison of the nuclear potential (S3b.7).** For `1 ≤ ℓ ≤ D` and `0 ≤ t ≤ t₀`,
the coefficient average of `∫ ρ |V(φ_a^t θ) - V(Ψ_a^t θ)|` between the flow and the reference map
is at most `C (tℓ/D + t²/ℓ)(1 + D³)`, uniformly in the supercell, the representative, the centre
and the density `ρ`, given the bound `ρ ≤ C₂` within `r₀` of the nuclei near the ball and the mass
bound `Cm (1 + D³)` on the core ball.

Pointwise, the two endpoints are `δ = C_f (tℓ/D + t²/ℓ)` apart; the regular part contributes
`L δ` and each nucleus `R` contributes `δ Z_R (P(X - R) + P(Y - R))` with the pole profile
`P = 1_{|·| < 3r₀/4} (A |·|⁻² + B)`. At the flow endpoint the pole integral is taken after the
measure-preserving flow; at the reference endpoint after the coefficient average
(`lintegral_lead_coeffMeasure`, `E_a P(y + s Z_a) ≤ P'(y)`). Both are localized to the nuclei
within `2D + r₀` of `c`, whose number is `O(D³)`. The hypothesis `ChartFits` is not used. -/
theorem endpoint_comparison (M : NeutralMotif Λ) (ζ : Coeff → ℝ) (hζ : CoeffSmear ζ)
    (C₂ r₀ Cm : ℝ) (hr₀ : 0 < r₀) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧
    ∀ (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ), IsPeriodicGreen (Λ.supercell l hl) G →
    ∀ Ĝ : GreenLocalRepresentative (Λ.supercell l hl) G,
    ∀ (c : Phys) (D ℓ t : ℝ), 1 ≤ ℓ → ℓ ≤ D → 0 ≤ t → t ≤ t₀ →
      ChartFits (Λ.supercell l hl) (3 * D) →
    ∀ ρ : Cell → ℝ, AEMeasurable ρ (cellMeasure (Λ.supercell l hl)) →
      NuclearSup M (Λ.supercell l hl) c (2 * D + r₀) ρ C₂ r₀ →
      (∫⁻ θ in radialCoreBall (Λ.supercell l hl) c (2 * D), ENNReal.ofReal (ρ θ)
          ∂cellMeasure (Λ.supercell l hl)) ≤ ENNReal.ofReal (Cm * (1 + D ^ 3)) →
      (∫⁻ a, ∫⁻ θ, ENNReal.ofReal (ρ θ) *
          ‖nuclearPotential M l hl Ĝ.value (cellPush (Λ.supercell l hl) c (flow c D ℓ a t) θ) -
            nuclearPotential M l hl Ĝ.value (cellPoint (Λ.supercell l hl)
              (referenceMap c D ℓ t a (chartPoint (Λ.supercell l hl) c θ)))‖ₑ
          ∂cellMeasure (Λ.supercell l hl) ∂coeffMeasure ζ) ≤
        ENNReal.ofReal (C * (t * ℓ / D + t ^ 2 / ℓ) * (1 + D ^ 3)) := by
  -- The flow constant, the cutoff and the regular part.
  obtain ⟨Cf, hCf, hflow⟩ := flow_bounds
  obtain ⟨χ, hχs, hχ1, hχb, hχ01⟩ := exists_nuclearCutoff (r := r₀ / 2) (by positivity)
  have hχcs : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Phys) (r₀ / 2)) fun u hu =>
      hχb u (le_of_lt (by simpa [mem_closedBall, dist_zero_right] using hu))
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχcs hχs (by simp)
  obtain ⟨L, _B, hL, -, hLB⟩ := nuclearPotential_regular_lipschitz_uniform M
    (hχs.of_le (by exact_mod_cast le_top)) (by positivity : (0 : ℝ) < r₀ / 2 / 2) hχ1 hχb
  obtain ⟨G₁, hG₁, -, -⟩ := periodicGreen_exists Λ
  obtain ⟨Ĝ₁⟩ := green_local_regular green_euclidean_regularity hG₁
  have hW : ∀ X Y : Phys, (∀ p, crystalNucleus M p ≠ X) → (∀ p, crystalNucleus M p ≠ Y) →
      |nuclearRegular M Ĝ₁.value χ X - nuclearRegular M Ĝ₁.value χ Y| ≤ L * ‖X - Y‖ :=
    fun X Y hX hY => (hLB hG₁ Ĝ₁ X Y hX hY).1
  -- The radial law is bounded.
  obtain ⟨Bν, hBν'⟩ := (radialLaw_contDiff hζ).continuous.bounded_above_of_compact_support
    (radialLaw_hasCompactSupport hζ)
  have hBν : ∀ z, radialLaw ζ z ≤ Bν := fun z => (Real.le_norm_self _).trans (hBν' z)
  have hBν0 : 0 ≤ Bν := (radialLaw_nonneg hζ 0).trans (hBν 0)
  have hri : 0 < greenInjectivityRadius Λ := (greenInjectivityRadius_spec Λ).1
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hA₁ : (0 : ℝ) ≤ 1 + K * r₀ := by positivity
  have hB₁ : (0 : ℝ) ≤ K / r₀ := by positivity
  -- The pole profiles `P` (at both endpoints) and `P'` (after the coefficient average).
  obtain ⟨P, hPdef⟩ : ∃ P : Phys → ℝ≥0∞, P = endpointPole (3 * r₀ / 4) (1 + K * r₀) (K / r₀) :=
    ⟨_, rfl⟩
  obtain ⟨P', hP'def⟩ : ∃ P' : Phys → ℝ≥0∞, P' = endpointPole (7 * (3 * r₀ / 4) / 6)
      (Bν * (1 + K * r₀) * (48 * Real.pi)) (Bν * (K / r₀) * (Real.pi * 4 / 3)) :=
    ⟨_, rfl⟩
  have hPm : Measurable P := by
    rw [hPdef]
    exact endpoint_measurable_pole _ _ _
  have hP'm : Measurable P' := by
    rw [hP'def]
    exact endpoint_measurable_pole _ _ _
  have hP0 : P 0 = ⊤ := by
    rw [hPdef]
    exact endpointPole_zero (by positivity) (by positivity)
  have hPs : ∀ u : Phys, 3 * r₀ / 4 ≤ ‖u‖ → P u = 0 := fun u hu => by
    rw [hPdef]
    exact endpointPole_eq_zero hu
  have hP's : ∀ u : Phys, 7 * r₀ / 8 ≤ ‖u‖ → P' u = 0 := fun u hu => by
    rw [hP'def]
    exact endpointPole_eq_zero (by linarith)
  have hPp : ∀ u v : Phys, ‖u - v‖ ≤ r₀ / 4 →
      ‖cutoffCoulomb χ u - cutoffCoulomb χ v‖ₑ ≤ ‖u - v‖ₑ * (P u + P v) := fun u v huv => by
    rw [hPdef]
    exact endpoint_cutoffCoulomb_sub_le hr₀ hK hχb hχ01 huv
  have hPavg : ∀ (c : Phys) (ℓ : ℝ) (x : Phys) (s : ℝ), 0 ≤ s → s ≤ r₀ / 8 →
      ∫⁻ a, endpointPoleSum M univ P (x + s • lead c ℓ a x) ∂coeffMeasure ζ ≤
        endpointPoleSum M univ P' x := fun c ℓ x s hs hs8 => by
    rw [hPdef, hP'def]
    exact endpoint_lintegral_poleSum_lead_le M hζ hBν c ℓ x hA₁ hB₁ hs (by linarith)
  obtain ⟨KP, hKP0, hPI⟩ : ∃ KP : ℝ, 0 ≤ KP ∧ ∫⁻ u, P u = ENNReal.ofReal KP := by
    rw [hPdef]
    exact ⟨_, by positivity, endpoint_lintegral_pole (by positivity) hA₁ hB₁⟩
  obtain ⟨KP', hKP0', hP'I⟩ : ∃ KP : ℝ, 0 ≤ KP ∧ ∫⁻ u, P' u = ENNReal.ofReal KP := by
    rw [hP'def]
    exact ⟨_, by positivity, endpoint_lintegral_pole (by positivity) (by positivity)
      (by positivity)⟩
  -- The number of nuclei in the ball of radius `2D + r₀` is `O(D³)`.
  obtain ⟨KN, hKN0, hKN⟩ : ∃ KN : ℝ, 0 ≤ KN ∧ ∀ (c : Phys) (D : ℝ), 1 ≤ D →
      endpointCount M (closedBall c (2 * D + r₀)) ≤ ENNReal.ofReal (KN * (1 + D ^ 3)) := by
    refine ⟨M.q * ((2 + r₀ + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3,
      by positivity, fun c D hD => (endpoint_count_le M c (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)⟩
    have hD0 : 0 < D := by linarith
    have h1 : (2 * D + r₀ + greenInjectivityRadius Λ) / greenInjectivityRadius Λ ≤
        D * ((2 + r₀ + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_right hD hr₀.le, mul_le_mul_of_nonneg_right hD hri.le])
        hri.le
    calc (M.q : ℝ) * ((2 * D + r₀ + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3
        ≤ M.q * (D * ((2 + r₀ + greenInjectivityRadius Λ) / greenInjectivityRadius Λ)) ^ 3 := by
          gcongr
      _ = M.q * ((2 + r₀ + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3 * D ^ 3 := by
          ring
      _ ≤ M.q * ((2 + r₀ + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3 *
            (1 + D ^ 3) := by
          gcongr
          linarith
  have hC : 0 ≤ Cf * (L * max Cm 0 + max C₂ 0 * (KN * (KP + KP'))) :=
    mul_nonneg hCf (add_nonneg (mul_nonneg hL (le_max_right _ _))
      (mul_nonneg (le_max_right _ _) (mul_nonneg hKN0 (add_nonneg hKP0 hKP0'))))
  refine ⟨Cf * (L * max Cm 0 + max C₂ 0 * (KN * (KP + KP'))), min 1 (r₀ / (8 * (Cf + 1))), hC,
    lt_min one_pos (by positivity), ?_⟩
  intro l hl G hG Ĝ c D ℓ t hℓ hℓD ht htt₀ _ ρ hρ hsup hmass
  exact endpoint_core M hζ hr₀ hCf hL hKN0 hKP0 hKP0'
    (fun c D ℓ a hℓ hD ha t x => (hflow c D ℓ a hℓ hD ha t x).1)
    (fun c D ℓ a hℓ hD ha t x => (hflow c D ℓ a hℓ hD ha t x).2.2) hχb hG₁ Ĝ₁ hW hPm hP'm hP0
    hPs hP's hPp hPavg hPI hP'I hKN hG Ĝ hℓ hℓD ht htt₀ hρ hsup hmass

end Transport

end ThermalCrystals.Ground

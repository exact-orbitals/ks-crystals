import ThermalCrystals.Ground.TheoremJCuspDataLeafStatements
import ThermalCrystals.Ground.TheoremJDipoleAlgebra
import ThermalCrystals.Ground.TheoremJPi1Basic

/-! # Proof of the cusp-data leaf

The mean and dipole fields come from `physical_local_cusps_of_radial_tests`. The `rest` field comes
from the first-order Taylor expansion of `g = e^{ζ|x|} ψ`: the affine part has exactly the partial
waves of degree zero and one, the remainder is `O(|x|^{3/2})`, and the radial factor `e^{-ζ|x|}`
commutes with the partial waves.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.CuspDataLeaf

/-- Every real-linear scalar form on `ℝ³` is a coordinate dipole. -/
theorem lin_eq_dipole (L : Phys →L[ℝ] ℂ) :
    L = cornerParent_dipole (fun i => L (EuclideanSpace.single i 1)) := by
  ext y
  have hy : y = ∑ i : Fin 3, y i • (EuclideanSpace.single i (1 : ℝ) : Phys) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  simp [cornerParent_dipole, map_sum]

theorem continuous_on_sphere {u : Phys → ℂ} (hu : Continuous u) (r : ℝ) :
    Integrable (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) sphMeasure :=
  theoremJ_sphere_continuous_integrable
    (hu.comp ((continuous_const : Continuous fun _ : sphere (0 : Phys) 1 => r).smul
      continuous_subtype_val))

theorem pw_add (d : ℕ) {u v : Phys → ℂ} (hu : Continuous u) (hv : Continuous v) (x : Phys) :
    partialWave d (fun y => u y + v y) x = partialWave d u x + partialWave d v x := by
  unfold partialWave
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [angCoeff_add _ (continuous_on_sphere hu _) (continuous_on_sphere hv _), smul_add]

theorem pw0_const (c : ℂ) (x : Phys) : partialWave 0 (fun _ => c) x = c := by
  rw [partialWave_zero_eq]
  exact meanCoefficient_at_origin (fun _ : Phys => c)

theorem pw0_zero_pt (u : Phys → ℂ) : partialWave 0 u 0 = u 0 := by
  rw [partialWave_zero_eq, norm_zero]
  exact meanCoefficient_at_origin u

theorem pw1_zero_pt (u : Phys → ℂ) : partialWave 1 u 0 = 0 := by
  simp [partialWave, theoremJ_Y1_zero]

theorem pw1_const (c : ℂ) (x : Phys) : partialWave 1 (fun _ => c) x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact pw1_zero_pt _
  have : (fun _ : Phys => c) = partialWave 0 (fun _ => c) := funext fun y => (pw0_const c y).symm
  rw [this, partialWave_partialWave _ _ _ hx]; simp

theorem pw1_dipole (w : Fin 3 → ℂ) (x : Phys) :
    partialWave 1 (fun y => cornerParent_dipole w y) x = cornerParent_dipole w x := by
  have := partialWave_one_radial_dipole (fun _ => 1) w x
  simpa using this

theorem pw0_dipole (w : Fin 3 → ℂ) (x : Phys) (hx : x ≠ 0) :
    partialWave 0 (fun y => cornerParent_dipole w y) x = 0 := by
  have : (fun y => cornerParent_dipole w y) = partialWave 1 (fun y => cornerParent_dipole w y) :=
    funext fun y => (pw1_dipole w y).symm
  rw [this, partialWave_partialWave _ _ _ hx]; simp

/-- Sup bound for `partialWave 0`. -/
theorem pw0_norm_le (u : Phys → ℂ) (y : Phys) {M : ℝ}
    (hM : ∀ ω : sphere (0 : Phys) 1, ‖u (‖y‖ • (ω : Phys))‖ ≤ M) :
    ‖partialWave 0 u y‖ ≤ (‖Yk ⟨0, 0⟩ (0 : Phys)‖ ^ 2 * sphMeasure.real univ) * M := by
  rw [partialWave_zero_eq, norm_smul]
  have hc : ‖angCoeff ⟨0, 0⟩ u ‖y‖‖ ≤ ‖Yk ⟨0, 0⟩ (0 : Phys)‖ * M * sphMeasure.real univ := by
    unfold angCoeff
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => ?_)
    rw [norm_smul, theoremJ_Y00_const]
    exact mul_le_mul_of_nonneg_left (hM ω) (norm_nonneg _)
  calc ‖Yk ⟨0, 0⟩ (0 : Phys)‖ * ‖angCoeff ⟨0, 0⟩ u ‖y‖‖
      ≤ ‖Yk ⟨0, 0⟩ (0 : Phys)‖ * (‖Yk ⟨0, 0⟩ (0 : Phys)‖ * M * sphMeasure.real univ) :=
        mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = _ := by ring


/-- The Hölder-derivative Taylor remainder of `g` at the origin. -/
theorem taylor_remainder {R M : ℝ} (hM : 0 ≤ M) (g : Phys → ℂ) (D : Phys → Phys →L[ℝ] ℂ)
    (hD : ∀ x ∈ ball (0 : Phys) R, HasFDerivAt g (D x) x)
    (hH : ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
      ‖D x - D y‖ ≤ M * Real.sqrt ‖x - y‖) (hR : 0 < R) :
    ∀ z ∈ ball (0 : Phys) R,
      ‖g z - (g 0 + D 0 z)‖ ≤ M * ‖z‖ ^ (3 / 2 : ℝ) := by
  intro z hz
  have h0 : (0 : Phys) ∈ ball (0 : Phys) R := mem_ball_self hR
  set s : Set Phys := closedBall (0 : Phys) ‖z‖ with hs
  have hsR : s ⊆ ball (0 : Phys) R := fun x hx => by
    rw [mem_ball_zero_iff] at hz ⊢
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx) hz
  have hder : ∀ x ∈ s, HasFDerivWithinAt (fun y => g y - (g 0 + D 0 y)) (D x - D 0) s x := by
    intro x hx
    have := (hD x (hsR hx)).sub ((hasFDerivAt_const (g 0) x).add (D 0).hasFDerivAt)
    exact (this.congr_fderiv (by simp)).hasFDerivWithinAt
  have hb : ∀ x ∈ s, ‖D x - D 0‖ ≤ M * Real.sqrt ‖z‖ := by
    intro x hx
    have h1 := hH x (hsR hx) 0 h0
    rw [sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hM)
    exact mem_closedBall_zero_iff.1 hx
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hb
    (convex_closedBall (0 : Phys) ‖z‖) (x := 0) (y := z)
    (mem_closedBall_self (norm_nonneg _)) (by simp [hs])
  simp only [map_zero, add_zero, sub_self, sub_zero] at key
  refine key.trans (le_of_eq ?_)
  have : Real.sqrt ‖z‖ * ‖z‖ = ‖z‖ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ = ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖z‖ ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add' (norm_nonneg _) (by norm_num)).symm
      _ = _ := by norm_num
  rw [mul_assoc, this]


/-- The `rest` field: `ψ - Π₀ψ - Π₁ψ = O(|x|^{3/2})` on the ball. -/
theorem rest_bound {ζ R M : ℝ} (hR : 0 < R) (hζ : 0 ≤ ζ) (hM : 0 ≤ M) (ψ : Phys → ℂ)
    (D : Phys → Phys →L[ℝ] ℂ) (hψ : Continuous ψ)
    (hD : ∀ x ∈ ball (0 : Phys) R, HasFDerivAt (fun x => Real.exp (ζ * ‖x‖) • ψ x) (D x) x)
    (hH : ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
      ‖D x - D y‖ ≤ M * Real.sqrt ‖x - y‖) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : Phys) R,
      ‖ψ x - partialWave 0 ψ x - partialWave 1 ψ x‖ ≤ C * ‖x‖ ^ (3 / 2 : ℝ) := by
  set g : Phys → ℂ := fun x => Real.exp (ζ * ‖x‖) • ψ x with hg
  have hgc : Continuous g := by
    have : Continuous fun x : Phys => Real.exp (ζ * ‖x‖) := by fun_prop
    exact this.smul hψ
  set w : Fin 3 → ℂ := fun i => D 0 (EuclideanSpace.single i 1) with hw
  have hL : ∀ y, D 0 y = cornerParent_dipole w y := fun y => by
    conv_lhs => rw [lin_eq_dipole (D 0)]
  set ρ : Phys → ℂ := fun y => g y - (g 0 + D 0 y) with hρ
  have hρb := taylor_remainder hM g D hD hH hR
  have hρc : Continuous ρ := by
    refine hgc.sub (continuous_const.add (D 0).continuous)
  have hgeq : g = fun y => ((fun _ => g 0) y + cornerParent_dipole w y) + ρ y := by
    funext y; simp only [hρ, hL]; ring
  have hdipc : Continuous (cornerParent_dipole w) := (cornerParent_dipole w).continuous
  have hsum : Continuous fun y => (fun _ : Phys => g 0) y + cornerParent_dipole w y :=
    continuous_const.add hdipc
  -- radial factor
  set φ : ℝ → ℂ := fun t => ((Real.exp (-(ζ * t)) : ℝ) : ℂ) with hφ
  have hψg : ψ = fun y => φ ‖y‖ • g y := by
    funext y
    simp only [hφ, hg, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = ‖Yk ⟨0, 0⟩ (0 : Phys)‖ ^ 2 * sphMeasure.real univ := ⟨_, rfl⟩
  refine ⟨(1 + B0 + pi1Const) * M, fun x hx => ?_⟩
  have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [pw0_zero_pt, pw1_zero_pt]; simp
  -- rest in terms of `g`
  have hψx : ψ x = φ ‖x‖ • g x := by rw [hψg]
  have hp0 : partialWave 0 ψ x = φ ‖x‖ • partialWave 0 g x := by
    rw [hψg]; exact partialWave_radial_smul 0 φ g hx0
  have hp1 : partialWave 1 ψ x = φ ‖x‖ • partialWave 1 g x := by
    rw [hψg]; exact partialWave_radial_smul 1 φ g hx0
  have hrest : ψ x - partialWave 0 ψ x - partialWave 1 ψ x =
      φ ‖x‖ • (g x - partialWave 0 g x - partialWave 1 g x) := by
    rw [hp0, hp1, smul_sub, smul_sub, ← hψx]
  have hg0 : partialWave 0 g x = g 0 + partialWave 0 ρ x := by
    conv_lhs => rw [hgeq]
    rw [pw_add 0 hsum hρc, pw_add 0 continuous_const hdipc, pw0_const, pw0_dipole w x hx0]
    simp
  have hg1 : partialWave 1 g x = cornerParent_dipole w x + partialWave 1 ρ x := by
    conv_lhs => rw [hgeq]
    rw [pw_add 1 hsum hρc, pw_add 1 continuous_const hdipc, pw1_const, pw1_dipole]
    simp
  have hgx : g x = g 0 + cornerParent_dipole w x + ρ x := by
    conv_lhs => rw [hgeq]
  have hcore : g x - partialWave 0 g x - partialWave 1 g x =
      ρ x - partialWave 0 ρ x - partialWave 1 ρ x := by
    rw [hg0, hg1, hgx]; ring
  have hMs : ∀ ω : sphere (0 : Phys) 1, ‖ρ (‖x‖ • (ω : Phys))‖ ≤ M * ‖x‖ ^ (3 / 2 : ℝ) := by
    intro ω
    have hn : ‖‖x‖ • (ω : Phys)‖ = ‖x‖ := by
      rw [norm_smul, norm_norm, norm_eq_of_mem_sphere ω, mul_one]
    have := hρb (‖x‖ • (ω : Phys)) (by rw [mem_ball_zero_iff, hn]; exact hxR)
    rwa [hn] at this
  have hb0 := pw0_norm_le ρ x hMs
  have hb1 := partialWave_one_norm_le ρ x hMs
  rw [← hB0] at hb0
  have hρx := hρb x hx
  have hφn : ‖φ ‖x‖‖ ≤ 1 := by
    simp only [hφ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_le_one_iff]
    nlinarith [norm_nonneg x]
  rw [hrest, hcore, norm_smul]
  have hbd : ‖ρ x - partialWave 0 ρ x - partialWave 1 ρ x‖ ≤
      (1 + B0 + pi1Const) * M * ‖x‖ ^ (3 / 2 : ℝ) := by
    calc _ ≤ ‖ρ x‖ + ‖partialWave 0 ρ x‖ + ‖partialWave 1 ρ x‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ M * ‖x‖ ^ (3 / 2 : ℝ) + B0 * (M * ‖x‖ ^ (3 / 2 : ℝ)) +
          pi1Const * (M * ‖x‖ ^ (3 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  calc ‖φ ‖x‖‖ * ‖ρ x - partialWave 0 ρ x - partialWave 1 ρ x‖
      ≤ 1 * ((1 + B0 + pi1Const) * M * ‖x‖ ^ (3 / 2 : ℝ)) :=
        mul_le_mul hφn hbd (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- A bounded-Hölder derivative field is continuous on the ball. -/
theorem continuousOn_of_holder {R M : ℝ} (hM : 0 ≤ M) (D : Phys → Phys →L[ℝ] ℂ)
    (hH : ∀ x ∈ ball (0 : Phys) R, ∀ y ∈ ball (0 : Phys) R,
      ‖D x - D y‖ ≤ M * Real.sqrt ‖x - y‖) : ContinuousOn D (ball (0 : Phys) R) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨(ε / (2 * (M + 1))) ^ 2, by positivity, fun a ha hab => ?_⟩
  have h1 := hH a ha b hb
  have h2 : Real.sqrt ‖a - b‖ ≤ ε / (2 * (M + 1)) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [← dist_eq_norm]
    exact hab.le
  rw [dist_eq_norm]
  calc ‖D a - D b‖ ≤ M * Real.sqrt ‖a - b‖ := h1
    _ ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left h2 hM
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end ThermalCrystals.Ground.CuspDataLeaf

namespace ThermalCrystals.Ground

open CuspDataLeaf in
/-- Cusp data from `C^{1,1/2}` regularity after the cusp gauge, the low-mode radial
identities and a ½-Hölder source. -/
theorem theoremJ_cusp_cuspData_holds : theoremJ_cusp_cuspData_statement := by
  intro ζ R K M hR hζ hK ψ q D hψ hD hH htest hq hqK
  -- the Hölder constant is nonnegative
  have hM : 0 ≤ M := by
    set y : Phys := (R / 2) • (EuclideanSpace.single 0 (1 : ℝ) : Phys) with hy
    have hyn : ‖y‖ = R / 2 := by
      have h1 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Phys)‖ = 1 := by simp
      rw [hy, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hyb : y ∈ ball (0 : Phys) R := by rw [mem_ball_zero_iff, hyn]; linarith
    have h := hH y hyb 0 (mem_ball_self hR)
    rw [sub_zero, hyn] at h
    have hs : 0 < Real.sqrt (R / 2) := Real.sqrt_pos.2 (by positivity)
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_neg_of_pos hneg hs
    linarith [norm_nonneg (D y - D 0)]
  have hcont : ContinuousOn D (ball (0 : Phys) R) := continuousOn_of_holder hM D hH
  have reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ * ‖x‖) • ψ x) (ball (0 : Phys) R) := by
    have h := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0)
      (f := fun x : Phys => Real.exp (ζ * ‖x‖) • ψ x) isOpen_ball).2
      ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt,
        fun h => absurd h (by simp),
        contDiffOn_zero.2 (hcont.congr fun x hx => (hD x hx).fderiv)⟩
    rwa [zero_add] at h
  have hr : 0 < min (R / 2) 1 := lt_min (by positivity) one_pos
  have hrR : min (R / 2) 1 < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨β0, C₀, hC₀, C₁, hC₁, h⟩ : ∃ β0 : Fin 3 → ℂ, ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ),
      ∀ y ∈ ball (0 : Phys) (min (R / 2) 1),
        ‖partialWave 0 ψ y - (1 - ζ * ‖y‖) • ψ 0‖ ≤ C₀ * ‖y‖ ^ 2 ∧
        ‖partialWave 1 ψ y - (1 - (ζ / 2) * ‖y‖) • reconstructedDipole β0 y‖ ≤
          C₁ * ‖y‖ ^ (5 / 2 : ℝ) :=
    ⟨_, physical_local_cusps_of_radial_tests (H := ℂ) hr hrR (min_le_right _ _) hζ hK ψ q
      htest reg hq hqK⟩
  have hdip := lin_eq_dipole (reconstructedDipole β0)
  obtain ⟨C, hC⟩ := rest_bound hR hζ hM ψ D hψ hD hH
  refine ⟨fun b => reconstructedDipole β0 (EuclideanSpace.single b 1), ?_⟩
  refine ⟨hψ, ?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound C₀ ?_
    filter_upwards [ball_mem_nhds (0 : Phys) hr] with y hy
    have := (h y hy).1
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_two]
    simpa using this
  · refine Asymptotics.IsBigO.of_bound C₁ ?_
    filter_upwards [ball_mem_nhds (0 : Phys) hr] with y hy
    have := (h y hy).2
    rw [DFunLike.congr_fun hdip y] at this
    rw [Real.norm_of_nonneg (by positivity)]
    simpa using this
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [ball_mem_nhds (0 : Phys) hR] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact hC y hy

end ThermalCrystals.Ground

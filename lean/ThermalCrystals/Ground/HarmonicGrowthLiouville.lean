import ThermalCrystals.Ground.HarmonicGrowthRay
import ThermalCrystals.Ground.HarmonicGrowthPolynomial

/-! # Entire harmonic functions of polynomial growth are polynomials -/

noncomputable section
open MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Laplacian
namespace ThermalCrystals.Ground.HarmonicGrowth

private theorem scaled_compact_mass {n d : ℕ} {u : Space n → ℝ} {C : ℝ}
    (grow : ∀ x, |u x| ≤ C*(1+‖x‖)^d) (c : Space n) {k : Space n → ℝ}
    (kc : Continuous k) (ks : HasCompactSupport k) :
    ∃ A ≥ (0:ℝ), ∀ R ≥ (1:ℝ), |∫ y, u (c+R • y)*k (-y)| ≤ A*R^d := by
  have cp : 0 ≤ C := (abs_nonneg _).trans (by simpa using grow 0)
  obtain ⟨B,bc⟩ := ks.exists_bound_of_continuousOn (f := fun z => z) continuousOn_id
  let D := 1 + ‖c‖ + max B 0
  have dpos : 0 ≤ D := by dsimp [D]; positivity
  let m (y : Space n) := |k (-y)|
  have mi : Integrable m := (kc.comp continuous_neg).abs.integrable_of_hasCompactSupport
    (ks.comp_homeomorph (Homeomorph.neg _)).abs
  have mpos : 0 ≤ ∫ y, m y := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨C*D^d*(∫ y, m y),by positivity,fun R hR => ?_⟩
  have rpos : 0 ≤ R := by linarith
  have coef : 0 ≤ C*D^d*R^d := by positivity
  have point (y : Space n) : ‖u (c+R • y)*k (-y)‖ ≤ (C*D^d*R^d)*m y := by
    by_cases hy : -y ∈ tsupport k
    · have byn : ‖y‖ ≤ max B 0 := (by simpa using bc (-y) hy : ‖y‖ ≤ B).trans (le_max_left ..)
      have radius : 1+‖c+R • y‖ ≤ D*R := by
        have a := norm_add_le c (R • y)
        rw [norm_smul,Real.norm_of_nonneg rpos] at a
        have b := mul_le_mul_of_nonneg_left byn rpos
        dsimp [D]
        nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hR)]
      have val := (grow (c+R • y)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) radius d) cp)
      rw [mul_pow,← mul_assoc] at val
      simpa only [Real.norm_eq_abs,abs_mul,m] using mul_le_mul_of_nonneg_right val (abs_nonneg (k (-y)))
    · have hz : k (-y) = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hz,m]
  have bound := norm_integral_le_of_norm_le (mi.const_mul (C*D^d*R^d)) (ae_of_all _ point)
  rw [Real.norm_eq_abs,integral_const_mul] at bound
  exact bound.trans_eq (by ring)

private theorem growth_ray_zero_at_centre {n d : ℕ} {u : Space n → ℝ}
    (hu : ContDiff ℝ 2 u) (hl : ∀ x, (Δ u) x = 0) {C : ℝ}
    (grow : ∀ x, |u x| ≤ C*(1+‖x‖)^d) (c v : Space n) :
    iteratedDeriv (d+1) (fun s : ℝ => u (c+s • v)) 0 = 0 := by
  let a := iteratedDeriv (d+1) (fun s : ℝ => u (c+s • v)) 0
  let M := ∫ y : Space n, weight y
  have hp : 0 < M := weight_mass_pos n
  obtain ⟨hs,hc⟩ := rayWeight_regular v (d+1)
  obtain ⟨A,hA,cap⟩ := scaled_compact_mass grow c hs.continuous hc
  by_contra hne
  have nz : 0 < M * |a| := mul_pos hp (abs_pos.mpr hne)
  let R := 1 + max 1 (A/(M*|a|))
  have r1 : 1 ≤ R := by dsimp [R]; linarith [le_max_left (1:ℝ) (A/(M*|a|))]
  have r0 : 0 < R := lt_of_lt_of_le zero_lt_one r1
  have big : A/(M*|a|) < R := by dsimp [R]; linarith [le_max_right (1:ℝ) (A/(M*|a|))]
  have b := cap R r1
  rw [← harmonic_scaled_ray_jet hu hl c v (d+1) R,abs_mul,abs_mul,abs_of_pos hp,
    abs_of_pos (pow_pos r0 _),pow_succ] at b
  change M*(R^d*R*|a|) ≤ A*R^d at b
  have upper : (M*|a| *R)*R^d ≤ A*R^d := by convert b using 1; ring
  have lim := (le_of_mul_le_mul_right upper (pow_pos r0 d))
  linarith [(div_lt_iff₀ nz).mp big]

/-- At every point of every line the first derivative above the polynomial growth order vanishes. -/
theorem harmonic_growth_ray_zero {n d : ℕ} {u : Space n → ℝ}
    (harm : HarmonicOnNhd u univ) {C : ℝ} (grow : ∀ x, |u x| ≤ C*(1+‖x‖)^d)
    (v : Space n) (t : ℝ) : iteratedDeriv (d+1) (fun s : ℝ => u (s • v)) t = 0 := by
  have hu : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.mpr fun x => (harm x trivial).1
  have hl (x : Space n) : (Δ u) x = 0 := (harm x trivial).2.self_of_nhds
  let f := fun s : ℝ => u (s • v)
  have z := growth_ray_zero_at_centre hu hl grow (t • v) v
  have translate : (fun s : ℝ => u (t • v+s • v)) = fun s => f (s+t) := by
    funext s; rw [← add_smul,add_comm]
  rw [translate,iteratedDeriv_comp_add_const] at z
  simpa only [zero_add,f] using z

end ThermalCrystals.Ground.HarmonicGrowth

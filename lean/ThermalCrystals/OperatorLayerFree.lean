import ThermalCrystals.ProbesOperatorLayerDefs

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.OperatorLayerProbes
open DensityMatrix

lemma mul_exp_halved {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    t * Real.exp (-(β * t)) ≤ (2 / β) * Real.exp (-(β / 2 * t)) := by
  have hm : (β / 2 * t) * Real.exp (-(β / 2 * t)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (by simp)
  calc
    t * Real.exp (-(β * t)) = (2 / β) * ((β / 2 * t) * Real.exp (-(β / 2 * t))) *
        Real.exp (-(β / 2 * t)) := by
      rw [mul_assoc (2 / β), mul_assoc (β / 2 * t), ← Real.exp_add]
      rw [show -(β / 2 * t) + -(β / 2 * t) = -(β * t) by ring]
      field_simp
    _ ≤ (2 / β) * 1 * Real.exp (-(β / 2 * t)) := by gcongr
    _ = _ := by ring

/-- A free Fermi–Dirac state has finite kinetic energy in every fibre of the zone. -/
theorem free_kinetic_summable (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    Summable (fun m => fd β μ (L.kin κ m) * L.kin κ m) := by
  obtain ⟨_, hs⟩ := tsum_exp_neg_kin_le L (half_pos hβ)
  apply Summable.of_nonneg_of_le (fun m => mul_nonneg (fd_pos _ _ _).le (kin_nonneg L κ m))
    (fun m => ?_) ((hs κ hκ).1.mul_left (4 / β * Real.exp (β * μ)))
  calc
    fd β μ (L.kin κ m) * L.kin κ m ≤
        (2 * Real.exp (β * μ)) * (L.kin κ m * Real.exp (-(β * L.kin κ m))) := by
      have h := mul_le_mul_of_nonneg_right (fd_le_two_exp β μ (L.kin κ m)) (kin_nonneg L κ m)
      nlinarith
    _ ≤ (2 * Real.exp (β * μ)) * ((2 / β) * Real.exp (-(β / 2 * L.kin κ m))) :=
      mul_le_mul_of_nonneg_left (mul_exp_halved hβ _) (by positivity)
    _ = _ := by ring

theorem free_finiteKinetic (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) : (freeMatrix L hβ μ hκ).FiniteKinetic L κ := by
  rw [FiniteKinetic, kinetic_fourier _ (fun _ _ => rfl)]
  exact (freeEnum.summable_iff.mpr (free_kinetic_summable L hβ μ hκ)).tsum_ofReal_lt_top

/-- The exact free-fibre probe requested by A1, with finite kinetic energy constructed. -/
def freeFibreState (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) : FibreState L κ :=
  ⟨freeMatrix L hβ μ hκ, free_finiteKinetic L hβ μ hκ⟩

lemma free_entropy_pointwise (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    (κ : Fin 3 → ℝ) (m : Fin 3 → ℤ) :
    ‖occupationEntropy (fd β μ (L.kin κ m))‖ ≤
      β * (L.kin κ m * fd β μ (L.kin κ m) + |μ| * fd β μ (L.kin κ m)) +
        2 * Real.exp (β * μ) * Real.exp (-(β * L.kin κ m)) := by
  let t := L.kin κ m
  let n := fd β μ t
  have hs0 : 0 ≤ fdEntropy n := by
    rw [fdEntropy_eq_two_mul_binEntropy]
    apply mul_nonneg (by norm_num)
    exact Real.binEntropy_nonneg (by dsimp [n]; exact (div_nonneg (fd_pos β μ t).le (by norm_num))) (by dsimp [n]; linarith [fd_lt_two β μ t])
  have he := fd_gibbs_value hβ μ t
  change (t - μ) * n - fdEntropy n / β = -(2 / β) * Real.log (1 + Real.exp (-(β * (t - μ)))) at he
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(β * (t - μ))) by positivity)
  have hx : Real.exp (-(β * (t - μ))) = Real.exp (β * μ) * Real.exp (-(β * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hx] at he hlog
  have hn : 0 ≤ n := (fd_pos β μ t).le
  have hμ := mul_le_mul_of_nonneg_right (neg_le_abs μ) hn
  rw [occupationEntropy, norm_neg, Real.norm_eq_abs, abs_of_nonneg hs0]
  have he' : fdEntropy n = β * ((t - μ) * n) +
      2 * Real.log (1 + Real.exp (β * μ) * Real.exp (-(β * t))) := by
    apply (div_left_inj₀ hβ.ne').1
    rw [add_div, mul_div_cancel_left₀ _ hβ.ne', mul_div_assoc]
    linear_combination -he
  rw [he']
  have hμb := mul_le_mul_of_nonneg_left hμ hβ.le
  nlinarith

set_option maxHeartbeats 500000 in
/-- The trace entropy converges absolutely for the full free state. -/
theorem free_entropy_summable (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    Summable (fun i => occupationEntropy ((freeMatrix L hβ μ hκ).n i)) := by
  have hT : Summable (fun m => L.kin κ m * fd β μ (L.kin κ m)) := by
    simpa only [mul_comm] using free_kinetic_summable L hβ μ hκ
  have hN := summable_fd_kin_of_mem_BZ L hβ μ hκ
  obtain ⟨_, hs⟩ := tsum_exp_neg_kin_le L hβ
  have hmaj := ((hT.add (hN.mul_left |μ|)).mul_left β).add
    ((hs κ hκ).1.mul_left (2 * Real.exp (β * μ)))
  have he : Summable (fun m => occupationEntropy (fd β μ (L.kin κ m))) :=
    Summable.of_norm_bounded hmaj (free_entropy_pointwise L hβ μ κ)
  exact freeEnum.summable_iff.mpr he

end ThermalCrystals.OperatorLayerProbes

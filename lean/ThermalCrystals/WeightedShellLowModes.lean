module

public import ThermalCrystals.WeightedShellAnchorKinetic
public import ThermalCrystals.L2Norm

/-!
# The low frequencies

For Fourier modes with kinetic energy at most the count bound `K`, the square of the kinetic
energy is at most `K²`. The sum over the modes is evaluated by Parseval's identity, and at most
`125` cubes overlap at every point. -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-- Parseval's identity: the squared norms of a state with an electron in a Fourier mode,
multiplied by the cutoff `θ`, removed sum to the integral of `Σ_i θ(x_i)²` against the state. -/
theorem hasSum_cutoff_tag_mass (S : Lattice) {N : ℕ} (hN : 1 ≤ N) (θ : C(Cell,ℝ))
    (v : FermionSpace S N) :
    HasSum (fun e : Fin 2 × (Fin 3 → ℤ) => annihilatorSquare S (cutoffPlaneWave S θ e.1 e.2) v.val)
      (∫ q, (∑ i, θ (q i).1^2)*‖v.val q‖^2 ∂fermionConfigMeasure S N) := by
  obtain ⟨n,rfl⟩ : ∃ n, N=n+1 := ⟨N-1, by omega⟩
  let w := timesAmplitude S n (θ.comp ⟨Prod.fst,continuous_fst⟩) v.val
  have row := (hasSum_head_removal S w).mul_left (n+1:ℝ)
  have mass : ‖w‖^2 = ∫ q, θ (q 0).1^2 * ‖v.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
    rw [← integral_norm_sq_Lp]
    refine integral_congr_ae ?_
    filter_upwards [timesAmplitude_ae S n (θ.comp ⟨Prod.fst,continuous_fst⟩) v.val] with q hq
    dsimp only [w]; rw [hq,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]; rfl
  have perm := sum_window_perm (fun i k => mass_window_perm v.val v.prop (fun x => θ x^2) i k) 0
  rw [show (∫ q, (∑ i, θ (q i).1^2)*‖v.val q‖^2 ∂fermionConfigMeasure S (n+1)) =
      (n+1:ℝ)*‖w‖^2 by
    rw [mass]; simp only [Finset.sum_mul]; rw [integral_finsetSum _ fun i _ => cut_sq_integrable θ i v.val, perm]
    push_cast; ring]
  apply row.congr_fun
  intro e
  rw [annihilatorSquare, remove_cutoff]
  rfl

/-- The sum over the modes with kinetic energy at most `K` for one cube. -/
def shellLowFourierWork (S : Lattice) {N : ℕ} (θ : C(Cell,ℝ)) (K : ℝ) (v : FermionSpace S N) : ℝ :=
  ∑' e : Fin 2 × (Fin 3 → ℤ), if S.kin 0 e.2 ≤ K then
    S.kin 0 e.2 ^ 2 * annihilatorSquare S (cutoffPlaneWave S θ e.1 e.2) v.val else 0

theorem shellLowFourierWork_le (S : Lattice) {N : ℕ} (hN : 1 ≤ N) (θ : C(Cell,ℝ))
    (K : ℝ) (v : FermionSpace S N) :
    shellLowFourierWork S θ K v ≤ K^2 * ∫ q, (∑ i, θ (q i).1^2)*‖v.val q‖^2 ∂fermionConfigMeasure S N := by
  let f := fun e : Fin 2 × (Fin 3 → ℤ) => annihilatorSquare S (cutoffPlaneWave S θ e.1 e.2) v.val
  have hpos (e) : 0 ≤ f e := by
    cases N with
    | zero => simp [f,annihilatorSquare]
    | succ n => dsimp only [f,annihilatorSquare]; positivity
  have cost (e) : (if S.kin 0 e.2 ≤ K then S.kin 0 e.2 ^ 2 * f e else 0) ≤ K^2*f e := by
    split_ifs with he
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (kin_nonneg ..) he 2) (hpos e)
    · exact mul_nonneg (sq_nonneg _) (hpos e)
  have nn (e) : 0 ≤ (if S.kin 0 e.2 ≤ K then S.kin 0 e.2 ^ 2 * f e else 0) := by
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (sq_nonneg _) (hpos e)
  have mass := (hasSum_cutoff_tag_mass S hN θ v).mul_left (K^2)
  exact (Summable.tsum_le_tsum cost (Summable.of_nonneg_of_le nn cost mass.summable) mass.summable).trans_eq mass.tsum_eq

/-- The mass with an electron in a cube, summed over the cubes, is at most `125` times the first
moment of the electron count. -/
theorem shell_cube_mass_sum (S : Lattice) (y : Phys) {R h h₀ a : ℝ} (ha : 0 < a)
    (hh : 0 < h) (hsmall : h ≤ h₀) (cover : 3*(R+3*h₀) ≤ a)
    (fit : 2*a < greenInjectivityRadius S) {N : ℕ} (v : FermionSpace S N) :
    let b := toCell (toCoord S y)
    (∑ c ∈ labels R h, ∫ q, tagWeight S b h c q * ‖v.val q‖^2 ∂fermionConfigMeasure S N) ≤
      125 * WeightedDerivatives.moment S (countWindow S y a) 1 v.val := by
  intro b
  have hi (c) : Integrable (fun q => tagWeight S b h c q * ‖v.val q‖^2) (fermionConfigMeasure S N) :=
    tagSum_integrable (shellCubeCutoff S b h c) v.val
  rw [← integral_finsetSum _ (fun c _ => hi c), WeightedDerivatives.moment, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun c _ => hi c)) ((WeightedDerivatives.moment_integrable _ (measurableSet_radialCoreBall _ _ _) 1 v.val).const_mul _)
  intro q
  dsimp only
  rw [← Finset.sum_mul,pow_one, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have cnt : (∑ i, (countProfile_cartesian S y ha).val (q i).1) ≤ electronCount (countWindow S y a) q := by
    rw [electronCount_eq_sum]; exact Finset.sum_le_sum fun i _ => (countProfile_le_window S y ha fit _).2
  exact (tags_overlap S b R h h₀ hh hsmall q).trans (mul_le_mul_of_nonneg_left
    (((electronCount_le_physicalProfile S y ha cover fit q).trans cnt).trans (by linarith)) (by norm_num))

/-- The terms of the low frequencies, summed over the cubes and shells, are bounded by the moment
of order `m + 3` of the electron count. -/
theorem weighted_shell_low_modes (S : Lattice) (y : Phys) {R h₀ a : ℝ} (hh₀ : 0 < h₀)
    (ha : 0 < a) (cover : 3*(R+3*h₀) ≤ a) (fit : 2*a < greenInjectivityRadius S)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (F : Finset ℕ) (u : FermionSpace S N) :
    let χ := countProfile_cartesian S y ha
    let h := fun j => weightedShellSpacing h₀ (weightedShellCap j) m
    ∑ j ∈ F, (weightedShellCap j)^m * ∑ c ∈ labels R (h j),
      shellLowFourierWork S (shellCubeCutoff S (toCell (toCoord S y)) (h j) c) (weightedShellCap j)
        (countShell S N χ.val j u) ≤
      (125*(5*8^(m+2))) * WeightedDerivatives.moment S (countWindow S y a) (m+3) u.val := by
  intro χ h
  let K := weightedShellCap
  let v := fun j => countShell S N χ.val j u
  let b := toCell (toCoord S y)
  let M := fun j => WeightedDerivatives.moment S (countWindow S y a) 1 (v j).val
  have per (j) : K j ^ m * ∑ c ∈ labels R (h j),
      shellLowFourierWork S (shellCubeCutoff S b (h j) c) (K j) (v j) ≤ 125*((K j)^(m+2)*M j) := by
    have cap := weightedShellCap_one_le j
    have pos : 0 < K j := zero_lt_one.trans_le cap
    have hs := weightedShellSpacing_bounds cap hh₀ m
    have cube_sum := Finset.sum_le_sum (s := labels R (h j)) fun c _ =>
      shellLowFourierWork_le S hN (shellCubeCutoff S b (h j) c) (K j) (v j)
    rw [← Finset.mul_sum] at cube_sum
    have all := cube_sum.trans (mul_le_mul_of_nonneg_left
      (shell_cube_mass_sum S y ha hs.1 hs.2 cover fit (v j)) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left all (pow_nonneg pos.le m)).trans_eq (by
      change K j ^ m * (K j ^2 * (125 * M j)) = _
      rw [pow_add]; ring)
  have total := Finset.sum_le_sum (s := F) fun j _ => per j
  rw [← Finset.mul_sum] at total
  have moment := shell_moment_weight_sum S y ha fit (m+2) F u
  exact total.trans ((mul_le_mul_of_nonneg_left moment (by norm_num : (0:ℝ) ≤ 125)).trans_eq (by ring))

end ThermalCrystals.Interacting

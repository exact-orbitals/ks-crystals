module

public import ThermalCrystals.WeightedShellLongGibbs
public import ThermalCrystals.TaggedHessianHeatKinetic

/-!
# Sums over the shells and moments of the electron count

At most five shells overlap at every configuration, and the bound of the count on a shell is at
most eight times one plus the count. -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian RadialCountCutoff Spectator SmoothMultiplier

/-- The powers of the count bound, summed over the shells with their smooth cutoffs, are at most a
constant times the power of one plus the count. -/
theorem dyadic_shell_weight_sum {n : ℝ} (hn : 0 ≤ n) (d : ℕ) (F : Finset ℕ) :
    ∑ j ∈ F, (4*(2:ℝ)^j)^d * shellCutoff j n ^ 2 ≤ 5*8^d*(1+n)^d := by
  let B := (8*(1+n))^d
  have each (j : ℕ) : (4*(2:ℝ)^j)^d * shellCutoff j n ^ 2 ≤ B * shellCutoff j n ^ 2 := by
    by_cases h : padded j n
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (by positivity)
      linarith [h.1]
    · simp [shellCutoff_off h]
  calc
    _ ≤ ∑ j ∈ F, B * shellCutoff j n ^ 2 := Finset.sum_le_sum fun j _ => each j
    _ = B * ∑ j ∈ F, shellCutoff j n ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ B*5 := mul_le_mul_of_nonneg_left (shell_overlap hn F) (by dsimp [B]; positivity)
    _ = _ := by dsimp [B]; rw [mul_pow]; ring

/-- The first moments on the shells, weighted by a power of the count bound, sum to at most a
constant times a higher moment. -/
theorem shell_moment_weight_sum (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (d : ℕ) (F : Finset ℕ)
    {N : ℕ} (u : FermionSpace S N) :
    let χ := countProfile_cartesian S y ha
    let U := countWindow S y a
    ∑ j ∈ F, (4*(2:ℝ)^j)^d * WeightedDerivatives.moment S U 1 (countShell S N χ.val j u).val ≤
      5*8^d * WeightedDerivatives.moment S U (d+1) u.val := by
  intro χ U
  let μ := fermionConfigMeasure S N
  have mU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  let v := fun j => countShell S N χ.val j u
  let f := fun j (q : SectorConfig N) => (1+electronCount U q)^1 * ‖(v j).val q‖^2
  have hi (j) : Integrable (f j) μ := WeightedDerivatives.moment_integrable _ mU 1 (v j).val
  have eq : ∑ j ∈ F, (4*(2:ℝ)^j)^d * WeightedDerivatives.moment S U 1 (v j).val =
      ∫ q, ∑ j ∈ F, (4*(2:ℝ)^j)^d * f j q ∂μ := by
    rw [integral_finsetSum _ fun j _ => (hi j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  rw [eq, WeightedDerivatives.moment, ← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ fun j _ => (hi j).const_mul _)
    ((WeightedDerivatives.moment_integrable _ mU (d+1) u.val).const_mul _)
  have e : ∀ᵐ q ∂μ, ∀ j, ‖(v j).val q‖^2 =
      shellCutoff j (∑ i, χ.val (q i).1)^2 * ‖u.val q‖^2 :=
    ae_all_iff.mpr fun j => shell_sq_ae χ.val j u
  filter_upwards [e] with q hq
  let cnt := ∑ i, χ.val (q i).1
  let n := electronCount U q
  have nn : 0 ≤ cnt := Finset.sum_nonneg fun i _ => profile_nonneg S y ha fit _
  have cap : cnt ≤ n := by
    dsimp only [n,cnt]; rw [electronCount_eq_sum]; exact Finset.sum_le_sum fun i _ => (countProfile_le_window S y ha fit _).2
  have hn : 0 ≤ n := nn.trans cap
  have cost := (dyadic_shell_weight_sum nn d F).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith : 1+cnt ≤ 1+n) d) (by positivity))
  calc
    _ = ((1+n)*‖u.val q‖^2) * ∑ j ∈ F, (4*(2:ℝ)^j)^d * shellCutoff j cnt ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      dsimp only [f,n,cnt]; rw [hq j,pow_one]; ring
    _ ≤ ((1+n)*‖u.val q‖^2) * (5*8^d*(1+n)^d) := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = _ := by change _ = 5*8^d*((1+n)^(d+1)*‖u.val q‖^2); rw [pow_succ]; ring

/-- The cutoff of a cube as a continuous function on the cell. -/
def shellCubeCutoff (S : Lattice) (p : Cell) (h : ℝ) (c : FourierMode) : C(Cell,ℝ) :=
  ⟨theta S p h c, continuous_of_isSmoothCell (smooth_theta S p h c)⟩

/-- The mass with an electron in one cube is at most the first moment of the electron count. -/
theorem shell_cube_tag_mass (S : Lattice) (y : Phys) {R h h₀ a : ℝ} (ha : 0 < a)
    (hh : 0 < h) (hsmall : h ≤ h₀) (cover : 3*(R+3*h₀) ≤ a)
    (fit : 2*a < greenInjectivityRadius S) {c : FourierMode} (hc : c ∈ labels R h)
    {N : ℕ} (u : FermionSpace S N) :
    let θ := shellCubeCutoff S (toCell (toCoord S y)) h c
    (∫ q, (∑ i, θ (q i).1^2) * ‖u.val q‖^2 ∂fermionConfigMeasure S N) ≤
      WeightedDerivatives.moment S (countWindow S y a) 1 u.val := by
  intro θ
  apply integral_mono (tagSum_integrable θ u.val)
    (WeightedDerivatives.moment_integrable _ (measurableSet_radialCoreBall S y (2*a)) 1 u.val)
  intro q
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [pow_one]
  have bound : ∑ i, θ (q i).1^2 ≤ electronCount (patch S (toCell (toCoord S y)) R h₀) q := by
    rw [electronCount_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hit : theta S (toCell (toCoord S y)) h c (q i).1 = 0
    · rw [show θ (q i).1 = 0 from hit]
      by_cases inside : (q i).1 ∈ patch S (toCell (toCoord S y)) R h₀ <;> simp [Set.indicator,inside]
    · rw [Set.indicator_of_mem (input_support hh hsmall hc hit)]
      have r := theta_range S (toCell (toCoord S y)) h c (q i).1
      exact pow_le_one₀ r.1 r.2
  have trace := bound.trans (electronCount_le_physicalProfile S y ha cover fit q)
  have cnt : (∑ i, (countProfile_cartesian S y ha).val (q i).1) ≤ electronCount (countWindow S y a) q := by
    rw [electronCount_eq_sum]; exact Finset.sum_le_sum fun i _ => (countProfile_le_window S y ha fit _).2
  linarith

end ThermalCrystals.Interacting

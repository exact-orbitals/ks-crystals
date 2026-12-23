module

public import ThermalCrystals.PrescribedDensityFreePath
public import ThermalCrystals.PrescribedDensityMap

/-! The path from the constant free density to the prescribed density. The two masses may differ.
-/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity

/-- Linear interpolation from the constant `d₀` to the density `d`. -/
def densityPath (d₀ : ℝ) (d : C(Cell,ℝ)) (s : ℝ) : C(Cell,ℝ) :=
  (1-s) • ContinuousMap.const Cell d₀ + s • d

@[simp] theorem densityPath_zero (d₀ : ℝ) (d : C(Cell,ℝ)) : densityPath d₀ d 0 = ContinuousMap.const Cell d₀ := by
  simp [densityPath]

@[simp] theorem densityPath_one (d₀ : ℝ) (d : C(Cell,ℝ)) : densityPath d₀ d 1 = d := by simp [densityPath]

theorem continuous_targetPath (d₀ : ℝ) (d : C(Cell,ℝ)) : Continuous (densityPath d₀ d) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)

theorem densityPath_box {m M d₀ : ℝ} {d : C(Cell,ℝ)} (box : ∀ x, m ≤ d x ∧ d x ≤ M)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (x : Cell) :
    min m d₀ ≤ densityPath d₀ d s x ∧ densityPath d₀ d s x ≤ max M d₀ := by
  change min m d₀ ≤ (1-s)*d₀+s*d x ∧ (1-s)*d₀+s*d x ≤ max M d₀
  have a := mul_le_mul_of_nonneg_left (min_le_right m d₀) (sub_nonneg.mpr hs.2)
  have b := mul_le_mul_of_nonneg_left ((min_le_left m d₀).trans (box x).1) hs.1
  have c := mul_le_mul_of_nonneg_left (le_max_right M d₀) (sub_nonneg.mpr hs.2)
  have e := mul_le_mul_of_nonneg_left ((box x).2.trans (le_max_left M d₀)) hs.1
  constructor <;> linarith only [a,b,c,e]

theorem densityPath_laplacian {L : Lattice} {d : C(Cell,ℝ)} {g : Lp ℝ 2 μcell}
    (h : IsLaplacian L d g) (d₀ s : ℝ) : IsLaplacian L (densityPath d₀ d s) (s • g : Lp ℝ 2 μcell) := by
  have a := isLaplacian_add (isLaplacian_smul (1-s) (isLaplacian_const L d₀)) (isLaplacian_smul s h)
  have eqn : (s • g : Lp ℝ 2 μcell) =ᵐ[μcell] (fun x => (1-s)*0+s*g x) := by
    filter_upwards [Lp.coeFn_smul s g] with x hx
    change (s • g : Lp ℝ 2 μcell) x = s*(g x) at hx
    simpa only [mul_zero,zero_add] using hx
  refine ⟨a.1,(Lp.memLp (s • g)).integrable (by norm_num),fun n => ?_⟩
  exact (coeff_congr_ae (eqn.mono fun x hx => congrArg Complex.ofReal hx) n).trans (a.2.2 n)

end ThermalCrystals.PrescribedDensity

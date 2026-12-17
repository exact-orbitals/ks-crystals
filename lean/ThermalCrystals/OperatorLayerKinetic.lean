import ThermalCrystals.OperatorLayerTrace
import ThermalCrystals.Rellich

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ThermalCrystals.DensityMatrix
local instance kineticOperatorNormedGroup : NormedAddCommGroup (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance kineticOperatorNormedSpace : NormedSpace ℂ (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) :=
  ContinuousLinearMap.toNormedSpace

lemma coeff_eq_inner_vector (γ : DensityMatrix) (i : ℕ) (m : Fin 3 → ℤ) :
    coeff (γ.φ i) m = inner ℂ ((UnitAddTorus.mFourierBasis (d := Fin 3)) m) (γ.vector i) := by
  have h := coeff_eq_repr (γ.memL2 i) m
  exact h.trans ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr_apply_apply (cellToLp (γ.memL2 i)) m)

lemma coeff_vector_norm_le (γ : DensityMatrix) (i : ℕ) (m : Fin 3 → ℤ) :
    ‖coeff (γ.φ i) m‖ ≤ 1 := by
  rw [γ.coeff_eq_inner_vector]
  have h := norm_inner_le_norm (𝕜 := ℂ) ((UnitAddTorus.mFourierBasis (d := Fin 3)) m) (γ.vector i)
  simpa only [(UnitAddTorus.mFourierBasis (d := Fin 3)).orthonormal.norm_eq_one,
    γ.vector_norm, mul_one] using h

lemma mode_summable (γ : DensityMatrix) (m : Fin 3 → ℤ) :
    Summable (fun i => γ.n i * ‖coeff (γ.φ i) m‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) _ γ.trace_summable
  intro i
  have hi := γ.coeff_vector_norm_le i m
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hi) (γ.occ_nonneg i)).trans_eq (mul_one _)

/-- Fourier-mode occupation, a continuous matrix entry of the represented trace functional. -/
def modeOccupation (γ : DensityMatrix) (m : Fin 3 → ℤ) : ℝ :=
  (γ.traceFunctional (rankOne ℂ ((UnitAddTorus.mFourierBasis (d := Fin 3)) m)
    ((UnitAddTorus.mFourierBasis (d := Fin 3)) m))).re

theorem modeOccupation_eq (γ : DensityMatrix) (m : Fin 3 → ℤ) :
    γ.modeOccupation m = ∑' i, γ.n i * ‖coeff (γ.φ i) m‖ ^ 2 := by
  let e : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d := Fin 3)) m
  have hr := γ.traceFunctional_rankOne e e
  have hq := γ.operator_quadratic e
  have hx : γ.modeOccupation m = ∑' i, γ.n i * ‖inner ℂ (γ.vector i) e‖ ^ 2 :=
    (congrArg Complex.re hr).trans hq
  exact hx.trans (tsum_congr (fun i => by
    rw [γ.coeff_eq_inner_vector, norm_inner_symm]))


lemma modeOccupation_nonneg (γ : DensityMatrix) (m : Fin 3 → ℤ) : 0 ≤ γ.modeOccupation m := by
  rw [γ.modeOccupation_eq]
  exact tsum_nonneg fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)

/-- The kinetic energy depends only on Fourier matrix entries, hence on the operator.
Both sides are extended nonnegative sums. -/
theorem kineticENN_eq_modes (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ) :
    γ.kineticENN L κ = ∑' m, ENNReal.ofReal (L.kin κ m * γ.modeOccupation m) := by
  unfold kineticENN
  rw [tsum_prod', tsum_comm]
  apply tsum_congr
  intro m
  rw [γ.modeOccupation_eq, ← tsum_mul_left]
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (kin_nonneg L κ m) (mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)))
    ((γ.mode_summable m).mul_left (L.kin κ m))]
  apply tsum_congr
  intro i
  congr 1
  ring

/-- Kinetic lower semicontinuity in the actual trace-norm ambient space. -/
theorem kineticENN_liminf {γ : ℕ → DensityMatrix} {η : DensityMatrix}
    (hγ : Tendsto (fun j => (γ j).traceFunctional) atTop (𝓝 η.traceFunctional))
    (L : Lattice) (κ : Fin 3 → ℝ) :
    η.kineticENN L κ ≤ liminf (fun j => (γ j).kineticENN L κ) atTop := by
  let b : (Fin 3 → ℤ) → Lp ℂ 2 μcell := UnitAddTorus.mFourierBasis (d := Fin 3)
  have hc (m : Fin 3 → ℤ) : Tendsto
      (fun j => ENNReal.ofReal (L.kin κ m * (γ j).modeOccupation m)) atTop
      (𝓝 (ENNReal.ofReal (L.kin κ m * η.modeOccupation m))) := by
    let B : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell := rankOne ℂ (b m) (b m)
    have he : Tendsto (fun j => (γ j).traceFunctional B) atTop (𝓝 (η.traceFunctional B)) :=
      ((ContinuousLinearMap.apply ℂ ℂ B).continuous.tendsto _).comp hγ
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((Complex.continuous_re.tendsto _).comp he).const_mul (L.kin κ m))
  have hf := lintegral_liminf_le (u := (atTop : Filter ℕ)) (μ := (Measure.count : Measure (Fin 3 → ℤ)))
    (f := fun j m => ENNReal.ofReal (L.kin κ m * (γ j).modeOccupation m))
    (fun _ => measurable_of_countable _)
  simp only [lintegral_count, (hc _).liminf_eq] at hf
  simpa only [kineticENN_eq_modes] using hf

end ThermalCrystals.DensityMatrix

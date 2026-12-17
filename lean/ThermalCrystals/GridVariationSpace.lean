import ThermalCrystals.GridWitnessOperator
import ThermalCrystals.H1Basics

/-!
# The real space of bounded periodic variations with square-integrable derivatives

The derivative certificate is the physical Fourier multiplier. The space
contains constants: no mass or mean-zero constraint is imposed.
-/

open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

noncomputable section

namespace ThermalCrystals.GridMinimizer

/-- The inclusion on the probability cell, retaining the same a.e. class. -/
def boundedToL2 : Lp ℝ ∞ μcell →L[ℝ] Lp ℝ 2 μcell :=
  ({ toFun := fun u => ⟨u.1, Lp.antitone (show (2 : ℝ≥0∞) ≤ ∞ from le_top) u.2⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Lp ℝ ∞ μcell →ₗ[ℝ] Lp ℝ 2 μcell).mkContinuous 1
    (fun u => by
      change (eLpNorm (u : Cell → ℝ) 2 μcell).toReal ≤ 1 * ‖u‖
      rw [one_mul]
      exact ENNReal.toReal_mono (Lp.memLp u).ne
        (eLpNorm_le_eLpNorm_of_exponent_le (show (2 : ℝ≥0∞) ≤ ∞ from le_top)))

@[simp] theorem boundedToL2_coe (u : Lp ℝ ∞ μcell) :
    (boundedToL2 u : Cell → ℝ) = u := rfl

/-- Complexification of a real bounded variation in L². -/
def boundedComplex : Lp ℝ ∞ μcell →L[ℝ] CellHilbert :=
  (Complex.ofRealCLM.compLpL 2 μcell).comp boundedToL2

theorem boundedComplex_coe (u : Lp ℝ ∞ μcell) :
    (boundedComplex u : Cell → ℂ) =ᵐ[μcell] fun θ => (u θ : ℂ) := by
  exact ContinuousLinearMap.coeFn_compLpL _ _

/-- A Fourier coordinate as a continuous real-linear functional. -/
def fourierCoordinate (n : Fin 3 → ℤ) : CellHilbert →L[ℝ] ℂ :=
  (((lp.evalCLM ℂ (fun _ : Fin 3 → ℤ => ℂ) 2 n).comp
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toLinearIsometry.toContinuousLinearMap)).restrictScalars ℝ

@[simp] theorem fourierCoordinate_apply (n : Fin 3 → ℤ) (f : CellHilbert) :
    fourierCoordinate n f = coeff (f : Cell → ℂ) n :=
  (coeff_coeFn_eq_repr f n).symm

abbrev VariationAmbient := Lp ℝ ∞ μcell × (Fin 3 → CellHilbert)

/-- Defect in the i-th physical Fourier derivative equation. -/
def derivativeDefect (L : Lattice) (n : Fin 3 → ℤ) (i : Fin 3) :
    VariationAmbient →L[ℝ] ℂ :=
  (fourierCoordinate n).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) -
    (Complex.I * (L.momentum 0 n i : ℂ)) •
      ((fourierCoordinate n).comp (boundedComplex.comp (ContinuousLinearMap.fst ℝ _ _)))

/-- All bounded real variations with L² physical weak derivatives. This graph
submodule imposes no restriction on the integral of the variation. -/
def variationSubmodule (L : Lattice) : Submodule ℝ VariationAmbient :=
  ⨅ n, ⨅ i, (derivativeDefect L n i).ker

abbrev VariationSpace (L : Lattice) := variationSubmodule L

theorem variationSubmodule_closed (L : Lattice) :
    IsClosed (variationSubmodule L : Set VariationAmbient) := by
  simp only [variationSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter fun n => isClosed_iInter fun i =>
    (derivativeDefect L n i).isClosed_ker

instance (L : Lattice) : CompleteSpace (VariationSpace L) :=
  (variationSubmodule_closed L).isComplete.completeSpace_coe

theorem variation_equation (L : Lattice) (u : VariationSpace L)
    (n : Fin 3 → ℤ) (i : Fin 3) :
    coeff ((u.1.2 i) : Cell → ℂ) n =
      (Complex.I * (L.momentum 0 n i : ℂ)) *
        coeff (boundedComplex u.1.1 : Cell → ℂ) n := by
  have h := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp u.2 n) i
  change derivativeDefect L n i u.1 = 0 at h
  simpa [derivativeDefect, sub_eq_zero, smul_eq_mul] using h

/-- The real bounded part of a variation and its three physical derivatives. -/
def variationValue (L : Lattice) : VariationSpace L →L[ℝ] Lp ℝ ∞ μcell :=
  (ContinuousLinearMap.fst ℝ _ _).comp (variationSubmodule L).subtypeL

def variationGradient (L : Lattice) (i : Fin 3) : VariationSpace L →L[ℝ] CellHilbert :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (variationSubmodule L).subtypeL)

/-- Constant variations are present, including nonzero changes of total mass. -/
def constantVariation (L : Lattice) (c : ℝ) : VariationSpace L := by
  let u : Lp ℝ ∞ μcell := (memLp_const c).toLp (fun _ : Cell => c)
  refine ⟨(u, 0), ?_⟩
  simp only [variationSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  intro n i
  change fourierCoordinate n 0 -
    (Complex.I * (L.momentum 0 n i : ℂ)) * fourierCoordinate n (boundedComplex u) = 0
  rw [map_zero, fourierCoordinate_apply]
  have hc : (boundedComplex u : Cell → ℂ) =ᵐ[μcell] fun _ => (c : ℂ) := by
    filter_upwards [boundedComplex_coe u, (memLp_const c).coeFn_toLp] with θ hθ hcθ
    rw [hθ]
    exact congrArg Complex.ofReal hcθ
  rw [coeff_congr_ae hc]
  have hcoeff : coeff (fun _ : Cell => (c : ℂ)) n = (c : ℂ) *
      (if n = 0 then 1 else 0) := by
    have heq : (fun _ : Cell => (c : ℂ)) =
        (c : ℂ) • (fun θ => UnitAddTorus.mFourier (0 : Fin 3 → ℤ) θ) := by
      funext θ
      simp [UnitAddTorus.mFourier_zero]
    rw [heq, coeff_smul (memH1_mFourier 0).1 _ _, coeff_mFourier]
  rw [hcoeff]
  by_cases hn : n = 0
  · subst n
    simp [Lattice.momentum, Matrix.mulVec, dotProduct]
  · simp [hn]

@[simp] theorem constantVariation_gradient (L : Lattice) (c : ℝ) (i : Fin 3) :
    variationGradient L i (constantVariation L c) = 0 := rfl

/-- The graph derivative certificate entails the previously defined Fourier H¹
condition. In particular the ambient graph construction adds no rough variations. -/
theorem variation_memH1 (L : Lattice) (u : VariationSpace L) :
    MemH1 (boundedComplex u.1.1 : Cell → ℂ) := by
  let f : Cell → ℂ := boundedComplex u.1.1
  have hf : MemLp f 2 μcell := Lp.memLp _
  refine ⟨hf, ?_⟩
  have hgrad (i : Fin 3) : Summable (fun n : Fin 3 → ℤ =>
      (L.momentum 0 n i) ^ 2 * ‖coeff f n‖ ^ 2) := by
    have hp := (parseval (Lp.memLp (u.1.2 i))).summable
    convert hp using 1
    funext n
    rw [variation_equation L u]
    simp [f, mul_pow]
  have hsum : Summable (fun n : Fin 3 → ℤ =>
      (L.kin 0 n) * ‖coeff f n‖ ^ 2) := by
    convert (summable_sum (s := Finset.univ) (fun i _ => hgrad i)).mul_left (1 / 2 : ℝ) using 1
    funext n
    simp [Lattice.kin, Finset.sum_mul, mul_assoc]
  have hdom := ((parseval hf).summable.mul_left 7).add
    (hsum.mul_left (kinCoercConst L)⁻¹)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  have hκ : (0 : Fin 3 → ℝ) ∈ BZ := by
    simp [BZ, Set.mem_pi]
  have hb := kin_ge_of_mem_BZ L hκ n
  have hc := kinCoercConst_pos L
  have hb' : (1 + ∑ i : Fin 3, (n i : ℝ) ^ 2) ≤
      7 + (kinCoercConst L)⁻¹ * L.kin 0 n := by
    apply (mul_le_mul_iff_right₀ hc).mp
    field_simp
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hb' (sq_nonneg ‖coeff f n‖)
  simpa [add_mul, mul_assoc] using hm

end ThermalCrystals.GridMinimizer

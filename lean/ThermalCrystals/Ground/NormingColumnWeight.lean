module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import ThermalCrystals.Ground.TwoHoleColumnIMS

/-! # Multiplier costs and separated columns for the resolvent of the held two-hole form -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier
variable {S : Lattice} {n : ℕ}

theorem norm_sq_column (u : ColumnSpace' S n) :
    ‖u‖^2 = ∫ p, ‖u p‖^2 ∂twoTagColumnMeasure S n := by
  simpa only [Lp.toLp_coeFn] using norm_sq_toLp (Lp.memLp u)

/-- The localization gradient cost on the full exterior column includes all spectator indices
and components; the bound uses the pointwise total gradient and retains its constant. -/
theorem normingColumn_gradient_cost {g : Rep n} (G : FirstDerivatives S g) (u : ColumnSpace' S n)
    (L : ℝ) (bound : ∀ q, (∑ i, ∑ j, (G.d i j q)^2) ≤ L*(g q)^2) :
    (∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) u‖^2) ≤ L*‖twoHoleColumnMult S g u‖^2 := by
  let μ := twoTagColumnMeasure S n
  let cost (a : Rep n) (p : TwoColumnIndex n) := (a p.2.2.2)^2 * ‖u p‖^2
  have rep (a : Rep n) : (fun p => ‖twoHoleColumnMult S a u p‖^2) =ᵐ[μ] cost a := by
    filter_upwards [twoHoleColumnMult_ae a u] with p hp
    simp [hp,cost,mul_pow,Real.norm_eq_abs]
  have hi (a : Rep n) : Integrable (cost a) μ := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (twoHoleColumnMult S a u))).congr (rep a)
  have norm (a : Rep n) : ‖twoHoleColumnMult S a u‖^2 = ∫ p, cost a p ∂μ :=
    (norm_sq_column _).trans (integral_congr_ae (rep a))
  simp_rw [norm]
  rw [←integral_const_mul]
  calc _ = ∫ p, ∑ i, ∑ j, cost (G.d i j) p ∂μ := by
             rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi (G.d i j)))]
             simp only [integral_finsetSum _ (fun j _ => hi (G.d _ j))]
       _ ≤ _ := by
         apply integral_mono (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi (G.d i j))))
           ((hi g).const_mul L)
         intro p
         simp only [cost,← Finset.sum_mul,← mul_assoc]
         exact mul_le_mul_of_nonneg_right (bound _) (sq_nonneg _)

/-- The weighted localization inequality for the regular form, with its kinetic factor 1/2. -/
theorem GroundCell.twoHoleRegularForm_weighted {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (hN : M.q*l^3=n+2)
    (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (Z ζ : ℝ) (x y : Phys)
    {c R : Cell} {δ : ℝ} {v : ColumnSpace' (Λ.supercell l hl) n} (hv : TwoHoleFormDomain c R δ v)
    {g : Rep n} (G : FirstDerivatives (Λ.supercell l hl) g)
    (symmetric : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) (α : ℝ)
    (bound : ∀ q, (∑ i, ∑ j, (G.d i j q)^2) ≤ α^2*(g q)^2) :
    let W := twoHoleColumnMult (Λ.supercell l hl) g
    E.twoHoleRegularForm hN green c R Z ζ x y (W v) ≤
      (E.twoHoleRegularFormPair hN green c R Z ζ x y v (W (W v))).re + α^2/2*‖W v‖^2 := by
  dsimp only
  rw [E.twoHoleRegularForm_ims hN green Z ζ x y hv G symmetric]
  linarith only [normingColumn_gradient_cost G v (α^2) bound]

end ThermalCrystals.Ground

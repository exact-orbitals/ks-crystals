import ThermalCrystals.SharedFoldedDensityRegularity
import ThermalCrystals.SharedFoldedDensityCoherence
import ThermalCrystals.SharedFoldedDensityGraph
import ThermalCrystals.QuotientDensityGradient

/-! The tagged Hessians of the original Gibbs state bound its actual
primitive density uniformly in the supercell size, including all Cartesian
components of its gradient. -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "Mode" => Fin 3 → ℤ

/-- The constants depend only on the primitive lattice, its mass and the
intensive physical Hessian budget. This implication applies equally to
the full spin trace and each prescribed spin sector. -/
theorem folded_density_of_intensive_hessian (L : Lattice) (M : NeutralMotif L) (H : ℝ) :
    ∃ U K : ℝ, ∀ {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl),
      Summable B.tagHessianCost → (∑' t, B.tagHessianCost t) ≤ H →
      ∃ (D : C(Cell,ℝ)) (g : Cell → ℝ), B.primitiveDensity =ᵐ[μcell] D ∧
        (∀ x, |D x| ≤ U) ∧ IsLaplacian L B.primitiveDensity g ∧
        MemLp g 2 μcell ∧ lpNorm g 2 μcell ≤ K := by
  let R := ∑' n : Mode, ((primitiveWeight n)^2)⁻¹
  let C := 2*(19+2*(kinCoercConst L)⁻¹)^2
  let E := (L.vol^2)⁻¹*(16*R*(C*((M.q:ℝ)+H))^2)
  obtain ⟨A,hA,regular⟩ := folded_density_synthesis L
  refine ⟨(E+R)/2,A*Real.sqrt E,?_⟩
  intro β l hl B hs hh
  let q := tagBlock (count:=M.q*l^3) l
  let e := taggedFrequencyShift (count:=M.q*l^3) l
  let u := B.tagFourierAmplitude
  let c n := coeff (fun x => (B.primitiveDensity x:ℂ)) n
  let z n := (L.vol:ℂ)*c (-n)
  obtain ⟨energy,eb⟩ := B.folded_amplitude_graph hs
  obtain ⟨fc,fb⟩ := folded_coherence_square q e (tagBlock_shift hl) u z B.tagFourierAmplitude_density energy
  have scale n : (primitiveWeight n*‖c n‖)^2 =
      (L.vol^2)⁻¹*(primitiveWeight n*‖z n‖)^2 := by
    dsimp only [z,c]
    rw [GridMinimizer.coeff_real_neg,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (vol_pos L).le]
    field_simp [(vol_pos L).ne']
  have sc : Summable (fun n => (primitiveWeight n*‖c n‖)^2) := by
    simpa only [scale] using fc.mul_left (L.vol^2)⁻¹
  have massBound : (∑' i, (primitiveWeight (q i) * ‖u i‖)^2) ≤ C*((M.q:ℝ)+H) :=
    eb.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh _) (by positivity))
  have be : (∑' n, (primitiveWeight n*‖c n‖)^2) ≤ E := by
    simp only [scale,tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    exact fb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (tsum_nonneg fun _ => sq_nonneg _) massBound 2) (mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)))
  letI : IsFiniteMeasure B.primitiveMeasure := ⟨by simp [B.mass]⟩
  have hd : Integrable B.primitiveDensity (cellMeasure L) := Measure.integrable_toReal_rnDeriv
  exact regular ((integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (vol_pos L))
    ENNReal.ofReal_ne_top).mp hd) sc be

end ThermalCrystals.PhysicalBoundary

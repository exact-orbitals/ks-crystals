module

public import ThermalCrystals.FoldedDensityRegularity
public import ThermalCrystals.FoldedDensityCoherence
public import ThermalCrystals.FoldedDensityGraph
public import ThermalCrystals.QuotientDensityGradient
public import ThermalCrystals.FourierCoefficients

/-! # Densities with amplitudes bounded by those of a mixture

The tagged Hessian of a mixture of eigenstates bounds every density whose Fourier coefficients are
correlations of amplitudes bounded by those of the state, uniformly in the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
local notation "Mode" => Fin 3 → ℤ

/-- Let the Fourier coefficients of a real density on the primitive cell be correlations of
amplitudes that are bounded by the tagged amplitudes of the mixture. Then the density has a
bounded continuous version and its Laplacian is in `L²`. The bounds depend only on the primitive
lattice, the number of electrons per cell and the bound `H` of the tagged Hessian. -/
theorem folded_density_of_dominated_amplitude (L : Lattice) (M : NeutralMotif L) (H : ℝ) :
    ∃ U K : ℝ, ∀ {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : StateMixture M β l hl),
      Summable B.tagHessianCost → (∑' t, B.tagHessianCost t) ≤ H →
      ∀ {d : Cell → ℝ}, Integrable d μcell →
      ∀ u : TaggedCoefficientIndex (M.q*l^3) → ℂ, (∀ a, ‖u a‖ ≤ ‖B.tagFourierAmplitude a‖) →
      (∀ m : Mode, HasSum (fun a => conj (u (taggedFrequencyShift l m a))*u a)
        ((L.vol:ℂ)*coeff (fun x => (d x:ℂ)) (-m))) →
      ∃ (D : C(Cell,ℝ)) (g : Cell → ℝ), d =ᵐ[μcell] D ∧
        (∀ x, |D x| ≤ U) ∧ IsLaplacian L d g ∧
        MemLp g 2 μcell ∧ lpNorm g 2 μcell ≤ K := by
  let R := ∑' n : Mode, ((modeWeight n)^2)⁻¹
  let C := 2*(19+2*(kinCoercConst L)⁻¹)^2
  let E := (L.vol^2)⁻¹*(16*R*(C*((M.q:ℝ)+H))^2)
  obtain ⟨A,hA,regular⟩ := folded_density_synthesis L
  refine ⟨(E+R)/2,A*Real.sqrt E,?_⟩
  intro β l hl B hs hh d hd u hu correlation
  let q := tagBlock (count:=M.q*l^3) l
  let e := taggedFrequencyShift (count:=M.q*l^3) l
  let c n := coeff (fun x => (d x:ℂ)) n
  let z n := (L.vol:ℂ)*c (-n)
  obtain ⟨full,eb⟩ := B.folded_amplitude_graph hs
  have dominated a : (modeWeight (q a)*‖u a‖)^2 ≤
      (modeWeight (q a)*‖B.tagFourierAmplitude a‖)^2 :=
    pow_le_pow_left₀ (mul_nonneg (modeWeight_pos _).le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hu a) (modeWeight_pos _).le) 2
  have energy := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) dominated full
  obtain ⟨fc,fb⟩ := folded_coherence_square q e (tagBlock_shift hl) u z correlation energy
  have scale n : (modeWeight n*‖c n‖)^2 =
      (L.vol^2)⁻¹*(modeWeight n*‖z n‖)^2 := by
    dsimp only [z,c]
    rw [GridMinimizer.coeff_real_neg,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (vol_pos L).le]
    field_simp [(vol_pos L).ne']
  have sc : Summable (fun n => (modeWeight n*‖c n‖)^2) := by
    simpa only [scale] using fc.mul_left (L.vol^2)⁻¹
  have massBound : (∑' i, (modeWeight (q i) * ‖u i‖)^2) ≤ C*((M.q:ℝ)+H) :=
    (energy.tsum_le_tsum dominated full).trans
      (eb.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh _) (by positivity)))
  have be : (∑' n, (modeWeight n*‖c n‖)^2) ≤ E := by
    simp only [scale,tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    exact fb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (tsum_nonneg fun _ => sq_nonneg _) massBound 2) (mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)))
  exact regular hd sc be

end ThermalCrystals.Interacting

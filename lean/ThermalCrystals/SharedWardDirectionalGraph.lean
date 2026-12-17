import ThermalCrystals.SharedWardGradientPair
import ThermalCrystals.SmoothGateKinetic

/-! Directional mixed derivatives on the physical spin configuration space.
The two directional graph costs apply to a localized pair column before summing shells. -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

private theorem momentum_square (S : Lattice) (n : SectorFreq N) (i : Fin N) (a : Fin 3) :
    S.momentum 0 (n i) a ^ 2 ≤ 2 * sectorSymbol S n := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => S.kin 0 (n i))
    (fun _ _ => by unfold Lattice.kin; positivity) (Finset.mem_univ i)
  have g := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => S.momentum 0 (n i) j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  change _ ≤ sectorSymbol S n at h
  unfold Lattice.kin at h
  linarith

/-- Every physical Gibbs graph column has first derivatives in the full many-body H¹ space. -/
theorem first_memH1 (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i : Fin N) (a : Fin 3) : sectorMemH1 S (WardPilot.first S u i a) := by
  intro s
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by linarith [sectorSymbol_nonneg S n]) (sq_nonneg _)) _ (hu s)
  intro n
  rw [first_coefficient S u hu.memH1]
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [← mul_assoc, sq (1+2*sectorSymbol S n)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by linarith [sectorSymbol_nonneg S n])
  linarith [momentum_square S n i a]

private theorem graph_parseval (S : Lattice) (u : SpaceSpinL2 S N) :
    HasSum (fun t : SectorSpin N × SectorFreq N => ‖sectorCoeff S u t.1 t.2‖^2) (‖u‖^2) := by
  have eq (z : ℂ) : (conj z*z).re = ‖z‖^2 := by rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  have ip : (inner ℂ u u).re = ‖u‖^2 := by rw [inner_self_eq_norm_sq_to_K]; change ((‖u‖:ℂ)^2).re = _; rw [← Complex.ofReal_pow,Complex.ofReal_re]
  simpa only [eq,ip] using Complex.hasSum_re (sector_parseval S u u)

/-- Controlling the derivative in either tag uses the two directional graphs
on this same column, with no particle-number constant. -/
theorem mixed_graph_bound (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i k : Fin N) (a b : Fin 3) :
    2*‖WardPilot.first S (WardPilot.first S u k b) i a‖^2 ≤
      ‖WardPilot.second S u i a‖^2 + ‖WardPilot.second S u k b‖^2 := by
  have left := (graph_parseval S (WardPilot.first S (WardPilot.first S u k b) i a)).mul_left 2
  have right := (graph_parseval S (WardPilot.second S u i a)).add (graph_parseval S (WardPilot.second S u k b))
  apply hasSum_le _ left right
  intro ⟨s,n⟩
  simp only [first_coefficient S _ (first_memH1 S u hu k b),first_coefficient S u hu.memH1,
    GateKinetic.second_coefficient S u hu,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith only [mul_nonneg (sq_nonneg (S.momentum 0 (n i) a ^2 - S.momentum 0 (n k) b ^2)) (sq_nonneg ‖sectorCoeff S u s n‖)]

end ThermalCrystals.SharedWard

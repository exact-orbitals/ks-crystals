import ThermalCrystals.ContinuumTargetEnergy
import ThermalCrystals.ContinuumTargetGibbsTrial

/-! Control of positive thermal moments by the original state on each actual
fibre. Integrating the bound requires only the physical trace and kinetic
budget, independently of the measurability of any energy labeling. -/

open MeasureTheory Filter Set
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open Passage BottomLower

/-- The lattice constant is independent of both β and the potential. -/
theorem positive_trace_le_mass_kinetic (L : Lattice) (j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {β : ℝ}, 0 < β → ∀ {v : Cell → ℝ}, MemLp v 2 μcell →
      ∀ {k : Fin 3 → ℝ}, k ∈ BZ → ∀ E : Eigenbasis L v k,
      Summable (fun i => fd β 0 (E.ε i) * (max (E.ε i) 0)^j) ∧
      (∑' i, fd β 0 (E.ε i) * (max (E.ε i) 0)^j) ≤
        (C/β^j) * (1 + (∑' i, fd β 0 (E.ε i)) + kineticTrace β 0 E) := by
  obtain ⟨D,hD,H⟩ := fd_scaled_positive_moment (α:=3/4) (by norm_num) j
  let A := (occupationFreeTail L)^(1/4:ℝ)
  have hA : 0 ≤ A := Real.rpow_nonneg (occupationFreeTail_nonneg L) _
  refine ⟨D*A,mul_nonneg hD hA,fun {β} hβ {v} hv {k} hk E => ?_⟩
  obtain ⟨hs,hT⟩ := finite_fibre_kinetic (μ:=0) hβ hv hk E
  let F := fdMatrix β 0 E hs
  let X := F.trace + kineticTrace β 0 E
  have hx : 0 ≤ X := add_nonneg (tsum_nonneg F.occ_nonneg) ENNReal.toReal_nonneg
  have hh := fourier_occupation_three_quarters L hk F hT
  have z := hh.1.mul_left (D/β^j)
  have bound (i) := H hβ (E.ε i)
  have hi := Summable.of_nonneg_of_le (fun i => mul_nonneg (fd_pos β 0 (E.ε i)).le
      (pow_nonneg (le_max_right _ _) j)) bound z
  have h := (hi.tsum_le_tsum bound z).trans_eq (hh.1.tsum_mul_left (D/β^j))
  have htail : (∑' m, (1 + L.kin k m) ^ (-3 : ℝ))^(1/4:ℝ) ≤ A :=
    Real.rpow_le_rpow (tsum_nonneg fun m => Real.rpow_nonneg (add_nonneg zero_le_one (kin_nonneg L k m)) _)
      (freeTail_le L hk) (by norm_num)
  have hx' : X^(3/4:ℝ) ≤ 1+X :=
    (Real.rpow_le_rpow hx (by linarith : X ≤ 1+X) (by norm_num)).trans
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
  have hh' : (∑' i, (F.n i)^(3/4:ℝ)) ≤ (1+X)*A :=
    hh.2.trans (mul_le_mul hx' htail (Real.rpow_nonneg (tsum_nonneg fun m =>
      Real.rpow_nonneg (add_nonneg zero_le_one (kin_nonneg L k m)) _) _) (by linarith))
  refine ⟨hi,h.trans ((mul_le_mul_of_nonneg_left hh' (div_nonneg hD (pow_nonneg hβ.le _))).trans_eq ?_)⟩
  change D / β^j * ((1 + (F.trace + kineticTrace β 0 E))*A) =
    D*A / β^j * (1 + F.trace + kineticTrace β 0 E)
  ring

end ThermalCrystals.ContinuumTarget

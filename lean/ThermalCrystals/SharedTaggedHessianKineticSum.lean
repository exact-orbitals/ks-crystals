import ThermalCrystals.SharedWardW3Base
import ThermalCrystals.SharedTaggedHessianCost
import ThermalCrystals.SmoothGateKinetic

/-! The intensive tagged Hessian trace controls the canonical kinetic energy
series of the same physical Gibbs columns. -/
noncomputable section
open MeasureTheory Complex
namespace ThermalCrystals.PhysicalBoundary
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- One H² column: its kinetic form is at most half its mass per tag plus half
of its diagonal Cartesian Hessian. -/
theorem kinetic_le_mass_hessian (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) :
    (sectorKin S u u).re ≤
      (N:ℝ)/2*‖u‖^2 + (1/2)*∑ i : Fin N, ∑ a : Fin 3, ‖WardPilot.second S u i a‖^2 := by
  let c (p : SectorSpin N × SectorFreq N) := ‖sectorCoeff S u p.1 p.2‖
  let k (p : SectorSpin N × SectorFreq N) (i : Fin N) (a : Fin 3) := S.momentum 0 (p.2 i) a
  have kin := diagonal_kinetic S u hu.memH1
  have mass := diagonal_mass S u
  have sec (i : Fin N) (a : Fin 3) := diagonal_mass S (WardPilot.second S u i a)
  have sec' (i : Fin N) (a : Fin 3) : HasSum (fun p => (k p i a)^4 * c p^2)
      (‖WardPilot.second S u i a‖^2) := by
    apply (sec i a).congr_fun
    intro p
    rw [GateKinetic.second_coefficient S u hu]
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,k,c]
    ring
  have hes := hasSum_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
    hasSum_sum (s := (Finset.univ : Finset (Fin 3))) fun a _ => sec' i a
  have total := (mass.mul_left ((N:ℝ)/2)).add (hes.mul_left (1/2))
  apply hasSum_le _ kin total
  intro p
  have one (i : Fin N) : S.kin 0 (p.2 i) ≤ 1/2 + (1/2)*∑ a, (k p i a)^4 := by
    have power : (S.kin 0 (p.2 i))^2 ≤ ∑ a, (k p i a)^4 := kin_sq_le_quartic S (p.2 i)
    nlinarith [sq_nonneg (S.kin 0 (p.2 i) - 1)]
  have sym : sectorSymbol S p.2 ≤ (N:ℝ)/2 + (1/2)*∑ i, ∑ a, (k p i a)^4 := by
    unfold sectorSymbol
    calc
      _ ≤ ∑ i : Fin N, (1/2 + (1/2)*∑ a, (k p i a)^4) := Finset.sum_le_sum fun i _ => one i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        ring
  have cp : 0 ≤ c p^2 := sq_nonneg _
  change c p^2 * sectorSymbol S p.2 ≤ (N:ℝ)/2 * c p^2 + (1/2)*∑ i, ∑ a, (k p i a)^4 * c p^2
  calc
    _ ≤ c p^2 * ((N:ℝ)/2 + (1/2)*∑ i, ∑ a, (k p i a)^4) := mul_le_mul_of_nonneg_left sym cp
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      ring_nf
      simp only [Finset.mul_sum, Finset.sum_mul]
      ring_nf

/-- The canonical kinetic series is summable whenever the intensive tagged
Hessian series is. This is the kinetic input of the signed Ward balance. -/
theorem GibbsCell.kinetic_summable_of_hessian (B : GibbsCell M β l hl)
    (hc : Summable B.tagHessianCost) :
    Summable (fun t => canonicalGibbs B.levels t * (sectorKin (L.supercell l hl) (B.ψ t) (B.ψ t)).re) := by
  let S := L.supercell l hl
  let N := M.q*l^3
  have lpos : (0:ℝ) < (l:ℝ)^3 := by have : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
                                    positivity
  have bound (t : ℕ) : canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re ≤
      ((M.q*l^3:ℕ):ℝ)/2 * canonicalGibbs B.levels t + ((l:ℝ)^3/2) * B.tagHessianCost t := by
    have k := kinetic_le_mass_hessian S (B.ψ t) (B.graph t)
    rw [B.ortho.norm_eq_one t, one_pow, mul_one] at k
    have hp := (canonicalGibbs_pos B.levels t).le
    have e : ((l:ℝ)^3/2) * B.tagHessianCost t = canonicalGibbs B.levels t *
        ((1/2)*∑ i : Fin (M.q*l^3), ∑ a : Fin 3, ‖WardPilot.second S (B.ψ t) i a‖^2) := by
      unfold GibbsCell.tagHessianCost
      field_simp
      rfl
    calc canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re
        ≤ canonicalGibbs B.levels t * (((M.q*l^3:ℕ):ℝ)/2 +
            (1/2)*∑ i : Fin (M.q*l^3), ∑ a : Fin 3, ‖WardPilot.second S (B.ψ t) i a‖^2) :=
          mul_le_mul_of_nonneg_left k hp
      _ = _ := by rw [e]; ring
  have nonneg (t : ℕ) : 0 ≤ canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re := by
    apply mul_nonneg (canonicalGibbs_pos B.levels t).le
    exact (diagonal_kinetic S (B.ψ t) (B.graph t).memH1).nonneg
      fun p => mul_nonneg (sq_nonneg _) (sectorSymbol_nonneg _ _)
  exact Summable.of_nonneg_of_le nonneg bound
    (((canonicalGibbs_summable B.levels).mul_left _).add (hc.mul_left _))

end ThermalCrystals.PhysicalBoundary

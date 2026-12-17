import ThermalCrystals.GibbsFermionMembership
import ThermalCrystals.PhysicalSpectatorThermalProbe
import ThermalCrystals.PhysicalSpectatorGibbsReadout
import ThermalCrystals.PhysicalSpectatorBalance

/-! # Detailed balance for the measured physical spectator transfer

The adjoint replacement first annihilates the measured probe from the original
eigenstate. The bound retains its physical occupation even as the mollifier
concentrates. It applies to the full or any fixed-spin canonical trace.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Mode (site : Lattice) := Lp ℂ 2 (spaceSpinMeasure site)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

def physicalReplacement (S : Lattice) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (f : Mode S) :
    (N : ℕ) → (FermionSpace S N →L[ℂ] FermionSpace S N)
  | 0 => 0
  | n+1 => probeTransfer S n u hu (J n) f

def ambientReplacement (S : Lattice) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (f : Mode S) (N : ℕ) : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  (FermionSpace S N).subtypeL.comp ((physicalReplacement S u hu J f N).comp (FermionSpace S N).orthogonalProjectionOnto)

theorem replacement_val (S : Lattice) {N : ℕ} (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (f : Mode S) (z : FermionSpace S N) :
    ambientReplacement S u hu J f N z.val = (allProbeColumn S u hu J z f).val := by
  simp only [ambientReplacement,ContinuousLinearMap.comp_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.subtypeL_apply]
  cases N <;> rfl

theorem replacement_reverse (S : Lattice) {N : ℕ} (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) (f : Mode S) (z : FermionSpace S N) :
    ‖(ambientReplacement S u hu J f N).adjoint z.val‖^2 ≤ annihilatorSquare S f z.val := by
  simp only [ambientReplacement,ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  cases N with
  | zero => simp [physicalReplacement,annihilatorSquare]
  | succ n =>
    rw [annihilatorSquare_eq]
    change ‖((probeTransfer S n u hu (J n) f).adjoint z).val‖^2 ≤ _
    simp only [probeTransfer,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have contract {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
        [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]
        (A : X →L[ℂ] Y) (hA : ‖A‖ ≤ 1) (y : Y) : ‖A.adjoint y‖ ≤ ‖y‖ := by
      exact (A.adjoint.le_opNorm y).trans ((mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.adjoint.norm_map A).le.trans hA) (norm_nonneg y)).trans_eq (one_mul _))
    exact (contract (annihilate S n u hu) (annihilate_norm_le ..) _).trans (contract (J n) (hJ n) _)

end ThermalCrystals.PhysicalSpectator

namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
private abbrev Mode (site : Lattice) := Lp ℂ 2 (spaceSpinMeasure site)

theorem GibbsCell.thermalProbe_as_operator (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1) (f : Mode S) :
    B.thermalProbe u hu J hJ f = B.operatorColumn (ambientReplacement S u hu J f N) := by
  apply lp.ext
  funext a
  change _ * inner ℂ _ (allProbeColumn S u hu J (B.fermionKet a.2) f).val =
    _ * inner ℂ _ (ambientReplacement S u hu J f N (B.fermionKet a.2).val)
  rw [replacement_val]

theorem GibbsCell.measured_low_window (B : GibbsCell M β l hl) (u : Mode S) (hu : ‖u‖ = 1)
    (J : ∀ n, FermionSpace S n →L[ℂ] FermionSpace S n) (hJ : ∀ n, ‖J n‖ ≤ 1)
    (a : C(Cell × Fin 2,ℝ)) (unit : ‖amplitudeMode S a‖ = 1) (w : Mode S) (R : ℝ) :
    let T := B.thermalProbe u hu J hJ
    let f := amplitudeMode S (a*a)
    ‖inner ℂ (T f) (T w - highTransfer B.levels.energy R (T w))‖ ≤
      Real.exp (β*R/2)*Real.sqrt (∫ q, ∑ i : Fin N, a (q i)^2 ∂B.configurationLaw)*‖w‖ := by
  intro T f
  let A := ambientReplacement S u hu J f N
  let W := ambientReplacement S u hu J w N
  have rev (j) : canonicalGibbs B.levels j * ‖A.adjoint (B.ψ j)‖^2 ≤
      canonicalGibbs B.levels j * annihilatorSquare S f (B.ψ j) :=
    mul_le_mul_of_nonneg_left (replacement_reverse S u hu J hJ f (B.fermionKet j)) (canonicalGibbs_pos _ _).le
  have input := B.mollifier_annihilator_bound a unit
  have rs := Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _)) rev input.1
  have c (j) : canonicalGibbs B.levels j * ‖W (B.ψ j)‖^2 ≤ canonicalGibbs B.levels j * ‖w‖^2 := by
    apply mul_le_mul_of_nonneg_left _ (canonicalGibbs_pos _ _).le
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hz : ‖B.fermionKet j‖ = 1 := B.ortho.norm_eq_one j
    change ‖ambientReplacement S u hu J w N (B.fermionKet j).val‖ ≤ _
    rw [replacement_val]
    exact (allProbeColumn_le S u hu J hJ _ w).trans_eq (by rw [hz,mul_one])
  have sumw := (canonicalGibbs_summable B.levels).mul_right (‖w‖^2)
  have ss := Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _)) c sumw
  have endw : (∑' j, canonicalGibbs B.levels j * ‖W (B.ψ j)‖^2) ≤ ‖w‖^2 :=
    (ss.tsum_le_tsum c sumw).trans_eq (by rw [tsum_mul_right,canonicalGibbs_sum_one,one_mul])
  change ‖inner ℂ (B.thermalProbe u hu J hJ f) (B.thermalProbe u hu J hJ w - highTransfer _ _ (B.thermalProbe u hu J hJ w))‖ ≤ _
  simp only [B.thermalProbe_as_operator]
  apply (B.lowTransfer_operator_bound A W R).trans
  apply mul_le_mul _ ((Real.sqrt_le_sqrt endw).trans_eq (Real.sqrt_sq (norm_nonneg w))) (Real.sqrt_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((rs.tsum_le_tsum rev input.1).trans input.2)) (Real.exp_nonneg _)

end ThermalCrystals.PhysicalBoundary

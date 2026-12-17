import ThermalCrystals.Ground.PhysicalSecondTagGraphNorm
import ThermalCrystals.Ground.GenericTwoTagExteriorGate

/-! # The physical IMS error as a single bounded Hilbert-valued operator -/

noncomputable section
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic LiftRegularity

/-- All spectator gradient multipliers in a single ℓ² sum with the physical
kinetic normalization. The formula covers the empty spectator sector. -/
def spectatorIMSMap {n : ℕ} (S : Lattice) {g : Rep n} (G : FirstDerivatives S g) :
    ColumnSpace' S n →L[ℝ] PiLp 2 (fun _ : Fin n × Fin 3 => ColumnSpace' S n) :=
  Real.sqrt (1/2) • ((PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun ij : Fin n × Fin 3 => (twoHoleColumnMult S (G.d ij.1 ij.2)).restrictScalars ℝ)))

theorem spectatorIMSMap_norm_sq {n : ℕ} (S : Lattice) {g : Rep n} (G : FirstDerivatives S g) (u : ColumnSpace' S n) :
    ‖spectatorIMSMap S G u‖^2 = (1/2:ℝ)*∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) u‖^2 := by
  let row : PiLp 2 (fun _ : Fin n × Fin 3 => ColumnSpace' S n) :=
    WithLp.toLp 2 (fun ij => twoHoleColumnMult S (G.d ij.1 ij.2) u)
  change ‖Real.sqrt (1/2) • row‖^2=_
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by norm_num),
    PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]

section
variable {F H V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

end

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "S" => Λ.supercell l hl
local instance physicalIMSCarrierReal : InnerProductSpace ℝ Q.Carrier := InnerProductSpace.complexToReal
local instance physicalIMSColumnReal : InnerProductSpace ℝ (ColumnSpace' S n) := InnerProductSpace.complexToReal

theorem PhysicalSecondTagFields.lp_mask_ims (F : PhysicalSecondTagFields Q a D K) (ha : 0<a)
    {g : Rep n} (G : FirstDerivatives S g) (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (A : Q.Carrier →L[ℝ] Q.Carrier) (compat : (Q.evaluation.restrictScalars ℝ).comp A=
      ((twoHoleColumnMult S g).restrictScalars ℝ).comp (Q.evaluation.restrictScalars ℝ)) :
    ∀ᵐ y ∂volume, ∀ u : Q.Carrier,
      inner ℝ (F.lp 0 Fin.elim0 y (A u)) (A u)=inner ℝ (F.lp 0 Fin.elim0 y u) (A (A u))+
        ‖spectatorIMSMap S G (Q.evaluation u)‖^2 := by
  filter_upwards [F.lp_ae 0 Fin.elim0] with y hy
  intro u
  rw [show F.lp 0 Fin.elim0 y=F.op 0 Fin.elim0 y from hy,spectatorIMSMap_norm_sq]
  exact F.mask_ims ha G symm A compat y u

end GroundCell
end ThermalCrystals.Ground

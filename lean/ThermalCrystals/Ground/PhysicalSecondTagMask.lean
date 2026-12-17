import ThermalCrystals.Ground.PhysicalSecondTagLp
import ThermalCrystals.Ground.NormingFormMultiplier

/-! # Real spectator masks on the physical second-tag carrier -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic LiftRegularity
open private mult_ims from ThermalCrystals.Ground.NormingFormMultiplier
attribute [local instance] InnerProductSpace.complexToReal

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "S" => Λ.supercell l hl

theorem physicalEvaluation_injective (Q : Γ.NormingExteriorForm hN gr X Y δ C) :
    Function.Injective (Q.evaluation.restrictScalars ℝ) := by
  intro u v eq
  apply ext_inner_right ℂ
  intro w
  rw [Q.represents,Q.represents]
  change Q.evaluation u=Q.evaluation v at eq
  rw [eq]

/-- An actual real symmetric spectator gate has a bounded lift to the physical
form carrier. Its operator norm is absent from the derivative-flux estimate. -/
theorem exists_physical_secondTagMask (Q : Γ.NormingExteriorForm hN gr X Y δ C)
    {g : Rep n} (G : FirstDerivatives S g) (range : ∀ q, |g q|≤1)
    (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q) :
    ∃ A : Q.Carrier →L[ℝ] Q.Carrier, (Q.evaluation.restrictScalars ℝ).comp A=
      ((twoHoleColumnMult S g).restrictScalars ℝ).comp (Q.evaluation.restrictScalars ℝ) := by
  let L := ∑ i, ∑ j, ‖G.d i j‖^2
  have hL : 0≤L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have bound (q) : (∑ i, ∑ j, (G.d i j q)^2)≤L := by
    apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [←sq_abs (G.d i j q)]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr ((G.d i j).norm_coe_le_norm q)
  choose f act size using Γ.normingExteriorForm_multiplier Q G range symm bound
  have inj : Function.Injective Q.evaluation := physicalEvaluation_injective Q
  let A : Q.Carrier →ₗ[ℝ] Q.Carrier :=
    { toFun := f
      map_add' x y := inj (by rw [act,map_add,map_add,map_add,act,act])
      map_smul' t x := by
        apply inj
        change Q.evaluation (f (t•x))=Q.evaluation (t•f x)
        rw [act]
        change ((twoHoleColumnMult S g).restrictScalars ℝ) ((Q.evaluation.restrictScalars ℝ) (t•x))=
          (Q.evaluation.restrictScalars ℝ) (t•f x)
        rw [map_smul,map_smul,map_smul]
        exact congrArg (fun v => t•v) (act x).symm }
  refine ⟨A.mkContinuous (Real.sqrt (4+L)) (fun u => ?_),?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    have ev : ‖Q.evaluation u‖≤‖u‖ := (Q.evaluation.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
    have sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 ev
    change ‖f u‖^2 ≤ (4+L)*‖u‖^2
    linarith only [size u,mul_le_mul_of_nonneg_left sq hL]
  · ext1 u
    exact act u

/-- The sign and coefficient of the entire reference IMS error are unchanged
at every point of the clipped physical chart. -/
theorem PhysicalSecondTagFields.mask_ims (F : PhysicalSecondTagFields Q a D K) (ha : 0<a)
    {g : Rep n} (G : FirstDerivatives S g) (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (A : Q.Carrier →L[ℝ] Q.Carrier) (compat : (Q.evaluation.restrictScalars ℝ).comp A=
      ((twoHoleColumnMult S g).restrictScalars ℝ).comp (Q.evaluation.restrictScalars ℝ))
    (y : Phys) (u : Q.Carrier) :
    inner ℝ (F.op 0 Fin.elim0 y (A u)) (A u)=inner ℝ (F.op 0 Fin.elim0 y u) (A (A u))+
      (1/2:ℝ)*∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) (Q.evaluation u)‖^2 := by
  have act (v : Q.Carrier) : Q.evaluation (A v)=twoHoleColumnMult S g (Q.evaluation v) := DFunLike.congr_fun compat v
  have acts (v : Q.Carrier) : ⇑(Q.evaluation (A v)) =ᵐ[columnMeasure' S n] fun p => (g p.2.2.2:ℂ)*Q.evaluation v p := by
    rw [act];exact twoHoleColumnMult_ae ..
  have ref := mult_ims Γ Q G symm u (A u) (A (A u)) (act u) (act (A u))
  have hy := mem_closedBall_zero_iff.mp (chartClip_mem ha y)
  rw [F.clip_pair,F.clip_pair]
  change secondTagFormPair Q _ _ _=secondTagFormPair Q _ _ _+_
  rw [F.matrix.value _ hy,F.matrix.value _ hy,show (inner ℂ (A u) (A u)).re=‖A u‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,ref,
    realMultiplierPair_mask _ _ _ A acts u (A u)]
  ring
end GroundCell
end ThermalCrystals.Ground

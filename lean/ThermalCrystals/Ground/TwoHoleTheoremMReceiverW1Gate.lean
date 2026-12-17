import ThermalCrystals.Ground.LiftWeightedIMS
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Symbol
import ThermalCrystals.Ground.PhysicalSecondTagIMS
import ThermalCrystals.Ground.NormingColumnWeight

/-! # Realization of the weighted gate and the two kinetic IMS observations -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic LiftRegularity
open private norm_sq_column from ThermalCrystals.Ground.NormingColumnWeight

/-- Integrate a gradient estimate against a different, wider weight.
Keep the 1/2 in spectatorIMSMap when passing to the column norm. -/
theorem m1_ims_column_le {S : Lattice} {n : ℕ} {g h : Rep n}
    (G : FirstDerivatives S g) {C : ℝ} (pc : 0 ≤ C)
    (cost : ∀ q, (∑ i, ∑ j, (G.d i j q)^2) ≤ 2*C*(h q)^2)
    (u : ColumnSpace' S n) :
    ‖spectatorIMSMap S G u‖^2 ≤ ‖Real.sqrt C • twoHoleColumnMult S h u‖^2 := by
  let μ := columnMeasure' S n
  let f (a : Rep n) (p : ColumnIndex' n) := (a p.2.2.2)^2 * ‖u p‖^2
  have rep (a : Rep n) : (fun p => ‖twoHoleColumnMult S a u p‖^2) =ᵐ[μ] f a := by
    filter_upwards [twoHoleColumnMult_ae a u] with p hp
    simp [hp, f, norm_mul, mul_pow, Real.norm_eq_abs]
  have hi (a : Rep n) : Integrable (f a) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (twoHoleColumnMult S a u))).congr (rep a)
  have eq (a : Rep n) : ‖twoHoleColumnMult S a u‖^2 = ∫ p, f a p ∂μ :=
    (norm_sq_column _).trans (integral_congr_ae (rep a))
  have bd : (∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) u‖^2) ≤ 2*C*‖twoHoleColumnMult S h u‖^2 := by
    simp_rw [eq]
    rw [← integral_const_mul]
    calc
      _ = ∫ p, ∑ i, ∑ j, f (G.d i j) p ∂μ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi (G.d i j)))]
        simp only [integral_finsetSum _ (fun j _ => hi (G.d _ j))]
      _ ≤ _ := by
        apply integral_mono (integrable_finsetSum _ (fun i _ =>
          integrable_finsetSum _ (fun j _ => hi (G.d i j)))) ((hi h).const_mul _)
        intro p
        simp only [f, ← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (cost _) (sq_nonneg _)
  rw [spectatorIMSMap_norm_sq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt pc]
  linarith only [bd]

namespace GroundCell
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn g X Y σ C}
local notation "S" => Λ.supercell l hl

/-- Existence on each cell only. The multiplier norm does not enter the
uniform gain. Weighted masks need not be contractions. -/
private theorem m1_lift_weight (Q : E.NormingExteriorForm hn g X Y σ C)
    {b : Rep n} (G : FirstDerivatives S b) (sym : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q) :
    ∃ A : Q.Carrier →L[ℝ] Q.Carrier, (Q.evaluation.restrictScalars ℝ).comp A =
      ((twoHoleColumnMult S b).restrictScalars ℝ).comp (Q.evaluation.restrictScalars ℝ) := by
  let H := ‖b‖ + 1
  let L := ∑ i, ∑ j, ‖G.d i j‖^2
  have pH : 0 < H := by unfold H; positivity
  have pL : 0 ≤ L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have range (q : SectorConfig n) : |b q| ≤ H :=
    (b.norm_coe_le_norm q).trans (le_add_of_nonneg_right zero_le_one)
  have grad (q) : (∑ i, ∑ j, (G.d i j q)^2) ≤ L := by
    apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs (G.d i j q)]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr ((G.d i j).norm_coe_le_norm q)
  choose f act size using E.norming_form_multiplier_bound Q G pH range sym grad
  have inj := physicalEvaluation_injective Q
  let I := Q.evaluation.restrictScalars ℝ
  let P := (twoHoleColumnMult S b).restrictScalars ℝ
  have eq (u) : I (f u) = P (I u) := act u
  let T : Q.Carrier →ₗ[ℝ] Q.Carrier :=
    { toFun := f
      map_add' := fun x y => inj (by
        change I (f (x+y)) = I (f x + f y)
        rw [eq, map_add, map_add, map_add, eq, eq])
      map_smul' := fun c x => inj (by
        change I (f (c • x)) = I (c • f x)
        rw [eq, map_smul, map_smul, map_smul, eq]) }
  refine ⟨T.mkContinuous (Real.sqrt (4*H^2 + L)) (fun u => ?_), ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), add_mul]
    have ev : ‖Q.evaluation u‖ ≤ ‖u‖ := (Q.evaluation.le_opNorm u).trans
      (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
    exact (size u).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ev 2) pL))
  · exact ContinuousLinearMap.ext eq

/-- Lift a symmetric multiplier through the evaluation on this cell. -/
theorem m1_weight_lift (Q : E.NormingExteriorForm hn g X Y σ C)
    {b : Rep n} (G : FirstDerivatives S b) (sym : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q) :
    ∃ A : Q.Carrier →L[ℝ] Q.Carrier, (Q.evaluation.restrictScalars ℝ).comp A =
      ((twoHoleColumnMult S b).restrictScalars ℝ).comp (Q.evaluation.restrictScalars ℝ) :=
  m1_lift_weight Q G sym

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1500000 in
/-- The physical varying-domain IMS inequality with error controlled by
a wider observation. Neither the form lift norm nor the ambient weight
norm is used. -/
theorem PhysicalSecondTagFields.m1_weighted_gate
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D)
    {b h : Rep n} (G : FirstDerivatives S b) (sym : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q)
    {R : ℝ} (pr : 0 ≤ R) (cost : ∀ q, (∑ i, ∑ j, (G.d i j q)^2) ≤ 2*R*(h q)^2) :
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    let P := ((twoHoleColumnMult S b).restrictScalars ℝ).compLpL 2 (volume : Measure Phys)
    let N := (Real.sqrt R • (twoHoleColumnMult S h).restrictScalars ℝ).compLpL 2
      (volume : Measure Phys)
    ∃ A : T.Carrier →L[ℝ] T.Carrier, J.comp A = P.comp J ∧ Function.Injective J ∧
      P.toLinearMap.IsSymmetric ∧ ∀ z, ‖A z‖^2 ≤ inner ℝ z (A (A z)) + ‖N (J z)‖^2 := by
  intro I T J P N
  have lift := m1_lift_weight Q G sym
  let A := lift.choose
  let L := (twoHoleColumnMult S b).restrictScalars ℝ
  let V := Real.sqrt R • (twoHoleColumnMult S h).restrictScalars ℝ
  have eq : I.comp A = L.comp I := lift.choose_spec
  have sy : L.toLinearMap.IsSymmetric := fun u v =>
    congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleColumnMult S b)) u v)
  let B₀ := F.lp 0 Fin.elim0
  have ims : ∀ᵐ y ∂(volume : Measure Phys), ∀ u : Q.Carrier,
      inner ℝ (B₀ y (A u)) (A u) ≤ inner ℝ (B₀ y u) (A (A u)) + ‖V (I u)‖^2 := by
    filter_upwards [F.lp_mask_ims ha G sym A eq] with y hy
    intro u
    exact (hy u).trans_le (add_le_add le_rfl (m1_ims_column_le G pr cost (Q.evaluation u)))
  have data := secondTagVaryingDomain_mask (m := 3) I (physicalEvaluation_injective Q)
    A L V eq sy B₀ T ims
  let M := T.toGraph.symm.toContinuousLinearMap.comp
    ((energyMaskMap (m := 3) I (physicalEvaluation_injective Q) A L eq).comp
      T.toGraph.toContinuousLinearMap)
  have symP : P.toLinearMap.IsSymmetric := fun u v => symmetric_column_pair (n := 3) L sy u v
  exact ⟨M, data.1, data.2.1, symP, data.2.2⟩

end GroundCell
end ThermalCrystals.Ground

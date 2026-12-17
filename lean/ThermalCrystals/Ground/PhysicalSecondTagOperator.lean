import ThermalCrystals.Ground.PhysicalSecondTagMatrix
import ThermalCrystals.Ground.LiftRealFormOperator

/-! # Uniform bounded operator fields for the varying second-tag form and its jets -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

private theorem realJet_bilin (mat : PhysicalSecondTagMatrix Q a) (d : ℕ) (dir : Fin d → Phys)
    (y : Phys) (hy : ‖y‖≤a) :
    ∃ L : Q.Carrier →ₗ[ℝ] Q.Carrier →ₗ[ℝ] ℝ, ∀ u v, L u v=secondTagMatrixJet Q d dir y u v := by
  let E := Q.evaluation.restrictScalars ℝ
  let T := Γ.secondTagPotentialJet hN gr X Y d dir y
  let P := realMultiplierBilin E T (mat.integrable d dir y hy)
  cases d with
  | zero =>
    refine ⟨innerₗ Q.Carrier+P,?_⟩
    intro u v
    change (inner ℂ u v).re+realMultiplierPair E T u v=secondTagFormPair Q u v y
    exact (mat.value y hy u v).symm
  | succ d =>
    exact ⟨P, fun u v => (mat.derivative _ (Nat.succ_pos _) dir y hy u v).symm⟩

private theorem jet_estimates (cert : PhysicalSecondTagChart Q a D K)
    (d : ℕ) (dir : Fin d → Phys) (u v : Q.Carrier) (y : Phys) (hy : ‖y‖≤a) :
    let f := fun z => secondTagMatrixJet Q d dir z u v
    let p := ∏ i, ‖dir i‖
    ‖f y‖≤(K d*p)*‖u‖*‖v‖ ∧ DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖≤(K (d+1)*p)*‖u‖*‖v‖ := by
  intro f p
  let P := ContinuousLinearMap.inr ℝ Phys Phys
  let t := fun i => P (dir i)
  let F := referenceChartPair Q u v
  let T := iteratedFDeriv ℝ d F
  let L := Complex.reCLM.comp (ContinuousMultilinearMap.apply ℝ _ ℂ t)
  have pt : (∏ i, ‖t i‖)=p := by simp only [t,P,ContinuousLinearMap.inr_apply,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),p]
  have p0 : 0≤p := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have bl : ‖L‖≤p := by
    apply ContinuousLinearMap.opNorm_le_bound _ p0
    intro A
    exact (Complex.abs_re_le_norm _).trans ((A.le_opNorm t).trans_eq (by rw [pt,mul_comm]))
  have gy : ‖P y‖≤a := by simpa only [P,ContinuousLinearMap.inr_apply,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hy
  have sF := cert.regular u v _ gy
  have ht : DifferentiableAt ℝ T (P y) := (sF.iteratedFDeriv_right (m:=1) (by simp)).differentiableAt (by simp)
  have ht0 : ‖T (P y)‖≤K d*(‖u‖*‖v‖) := cert.jets d u v _ gy
  have ht1 : ‖fderiv ℝ T (P y)‖≤K (d+1)*(‖u‖*‖v‖) := by
    rw [show T=iteratedFDeriv ℝ d F from rfl,norm_fderiv_iteratedFDeriv]
    exact cert.jets _ u v _ gy
  have hd : HasFDerivAt f ((L.comp (fderiv ℝ T (P y))).comp P) y :=
    (L.hasFDerivAt.comp (P y) ht.hasFDerivAt).comp y P.hasFDerivAt
  refine ⟨?_,hd.differentiableAt,?_⟩
  · change ‖L (T (P y))‖≤_
    exact (L.le_opNorm _).trans ((mul_le_mul bl ht0 (norm_nonneg _) p0).trans_eq (by ring))
  · rw [hd.fderiv]
    calc ‖(L.comp (fderiv ℝ T (P y))).comp P‖ ≤ ‖L.comp (fderiv ℝ T (P y))‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le ..
         _ ≤ ‖L.comp (fderiv ℝ T (P y))‖ := mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..)
         _ ≤ ‖L‖ * ‖fderiv ℝ T (P y)‖ := ContinuousLinearMap.opNorm_comp_le ..
         _ ≤ p * (K (d+1)*(‖u‖*‖v‖)) := mul_le_mul bl ht1 (fderiv ℝ T (P y)).opNorm_nonneg p0
         _ = _ := by ring

/-- Every fixed list of second-tag directions yields a norm-continuous global
real operator field. On the closed ball it represents the original physical
matrix element, and outside it represents that same element at the radial clip. -/
theorem PhysicalSecondTagChart.exists_jet_operator (cert : PhysicalSecondTagChart Q a D K)
    (mat : PhysicalSecondTagMatrix Q a) (ha : 0<a) (hK : ∀ d, 0≤K d) (d : ℕ) (dir : Fin d → Phys) :
    ∃ B : Phys → Q.Carrier →L[ℝ] Q.Carrier, Continuous B ∧ (∀ y, ‖B y‖≤K d*(∏ i, ‖dir i‖)) ∧
      (∀ y u v, inner ℝ (B y u) v=secondTagMatrixJet Q d dir (chartClip a y) u v) ∧
      ∀ y∈closedBall (0:Phys) a, ∀ u v, inner ℝ (B y u) v=secondTagMatrixJet Q d dir y u v := by
  let p := ∏ i, ‖dir i‖
  have p0 : 0≤p := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  exact exists_chart_form_operator (fun y u v => secondTagMatrixJet Q d dir y u v) ha
    (mul_nonneg (hK d) p0) (mul_nonneg (hK (d+1)) p0)
    (fun y hy => realJet_bilin mat d dir y (mem_closedBall_zero_iff.mp hy))
    (fun y hy u v => (jet_estimates cert d dir u v y (mem_closedBall_zero_iff.mp hy)).1)
    (fun u v y hy => (jet_estimates cert d dir u v y (mem_closedBall_zero_iff.mp hy)).2)

end GroundCell
end ThermalCrystals.Ground

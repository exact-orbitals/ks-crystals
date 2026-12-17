import ThermalCrystals.Ground.PhysicalJointPotential

/-! # Bounded form operators for the actual x-dependent remainder and its jets -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity
open private opNorm_of_pair from ThermalCrystals.Ground.LiftRealFormOperator
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D K)
local notation "P" => Phys × Phys

def jointPhysicalJet (Q : Γ.NormingExteriorForm hN gr X Y δ C) (d : ℕ) (t : Fin d → P)
    (z : P) (u v : Q.Carrier) : ℝ := (iteratedFDeriv ℝ d (referenceChartPair Q u v) z t).re

private theorem full_bilin (data : JointPotentialMatrix Q b) (d : ℕ) (t : Fin d → P) (z : P) (hz : ‖z‖≤b) :
    ∃ L : Q.Carrier →ₗ[ℝ] Q.Carrier →ₗ[ℝ] ℝ, ∀ u v, L u v=jointPhysicalJet Q d t z u v := by
  let E := Q.evaluation.restrictScalars ℝ
  let c (p : ColumnIndex' n) := iteratedFDeriv ℝ d (fun x => Γ.twoHolePotentialIncrement hN gr X Y x p.2.2.2) z t
  let L := realMultiplierBilin E c (fun u v => (data.jets d t z hz u v).1)
  cases d with
  | zero =>
    refine ⟨innerₗ Q.Carrier+L,?_⟩
    intro u v
    have h := congrArg Complex.re ((data.jets 0 t z hz u v).2.1 rfl)
    change (inner ℂ u v).re + realMultiplierPair E _ u v = (referenceChartPair Q u v z).re
    rw [Complex.sub_re] at h
    change (referenceChartPair Q u v z).re-(inner ℂ u v).re=realMultiplierPair E c u v at h
    linarith only [h]
  | succ d =>
    exact ⟨L,fun u v => (congrArg Complex.re ((data.jets _ t z hz u v).2.2 (Nat.succ_pos d))).symm⟩

include F in
private theorem full_estimates (d : ℕ) (t : Fin d → P) (u v : Q.Carrier) (z : P) (hz : ‖z‖≤a) :
    let q := fun w => jointPhysicalJet Q d t w u v
    let p := ∏ i, ‖t i‖
    ‖q z‖≤(K d*p)*‖u‖*‖v‖ ∧ DifferentiableAt ℝ q z ∧ ‖fderiv ℝ q z‖≤(K (d+1)*p)*‖u‖*‖v‖ := by
  intro q p
  let T := iteratedFDeriv ℝ d (referenceChartPair Q u v)
  let L := Complex.reCLM.comp (ContinuousMultilinearMap.apply ℝ _ ℂ t)
  have hp : 0≤p := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have bl : ‖L‖≤p := by
    apply ContinuousLinearMap.opNorm_le_bound _ hp
    intro A
    exact (Complex.abs_re_le_norm _).trans ((A.le_opNorm t).trans_eq (mul_comm ..))
  have dt : DifferentiableAt ℝ T z := ((F.chart.regular u v z hz).iteratedFDeriv_right (m:=1) (by simp)).differentiableAt (by simp)
  have s0 := F.chart.jets d u v z hz
  have s1 : ‖fderiv ℝ T z‖≤K (d+1)*(‖u‖*‖v‖) := by
    rw [show T=iteratedFDeriv ℝ d (referenceChartPair Q u v) from rfl,norm_fderiv_iteratedFDeriv]
    exact F.chart.jets _ u v z hz
  have hd : HasFDerivAt q (L.comp (fderiv ℝ T z)) z := L.hasFDerivAt.comp z dt.hasFDerivAt
  refine ⟨?_,hd.differentiableAt,?_⟩
  · exact (L.le_opNorm _).trans ((mul_le_mul bl s0 (norm_nonneg _) hp).trans_eq (by ring))
  · rw [hd.fderiv]
    exact (L.opNorm_comp_le _).trans ((mul_le_mul bl s1 (fderiv ℝ T z).opNorm_nonneg hp).trans_eq (by ring))

structure FullSpectatorFields (Q : Γ.NormingExteriorForm hN gr X Y δ C) (b : ℝ) (K : ℕ → ℝ) where
  op : (d : ℕ) → (Fin d → P) → P → Q.Carrier →L[ℝ] Q.Carrier
  continuous : ∀ d t, Continuous (op d t)
  norm_le : ∀ d t z, ‖op d t z‖≤K d*∏ i, ‖t i‖
  patch : ∀ d t z, ‖z‖≤b → ∀ u v, inner ℝ (op d t z u) v=jointPhysicalJet Q d t z u v

def PhysicalSecondTagFields.fullFields (data : JointPotentialMatrix Q b) (hb : 0<b) (small : b≤a) (pos : ∀ d,0≤K d) :
    FullSpectatorFields Q b K := by
  have pick (d : ℕ) (t : Fin d → P) :=
    exists_chart_form_operator (fun z u v => jointPhysicalJet Q d t z u v) hb
      (mul_nonneg (pos d) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      (mul_nonneg (pos (d+1)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      (fun z h => full_bilin data d t z (mem_closedBall_zero_iff.mp h))
      (fun z h u v => (full_estimates F d t u v z ((mem_closedBall_zero_iff.mp h).trans small)).1)
      (fun u v z h => (full_estimates F d t u v z ((mem_closedBall_zero_iff.mp h).trans small)).2)
  exact ⟨fun d t => (pick d t).choose,fun d t => (pick d t).choose_spec.1,fun d t => (pick d t).choose_spec.2.1,
    fun d t z h => (pick d t).choose_spec.2.2.2 z (mem_closedBall_zero_iff.mpr h)⟩

/-- The true x-dependent potential is the difference of physical operator
jets. Pure y derivatives retain the first-order smallness in the x radius. -/
def FullSpectatorFields.remainder (G : FullSpectatorFields Q b K) (d : ℕ) (t : Fin d → P) (z : P) :=
  G.op d t z - G.op d (fun i => (0,(t i).2)) (0,z.2)

theorem FullSpectatorFields.remainder_continuous (G : FullSpectatorFields Q b K) (d : ℕ) (t : Fin d → P) :
    Continuous (G.remainder d t) :=
  (G.continuous d t).sub ((G.continuous d _).comp (continuous_const.prodMk continuous_snd))

end ThermalCrystals.Ground.GroundCell

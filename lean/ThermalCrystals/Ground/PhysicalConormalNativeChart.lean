import ThermalCrystals.Ground.PhysicalConormalGate
import ThermalCrystals.Ground.PhysicalConormalPairAction
import ThermalCrystals.Ground.PhysicalConormalSupportedAction
import ThermalCrystals.Ground.PhysicalConormalSplitChart
import ThermalCrystals.Ground.PhysicalConormalTransverseMove
/-! # The original ground-state exterior form as a normalized complex conormal chart -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic LiftRegularity ColumnEngine TransverseDomain
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "volY" => (volume : Measure Phys)
local notation "L" => Λ.supercell l hl
local notation "P" => Phys × Phys

/-- Common cap on a prescribed finite range of unintegrated scalar form derivatives. -/
def conormalJetCap (K : ℕ → ℝ) (k : ℕ) := ∑ j ∈ Finset.range (k+1), K j

private theorem jet_le {K : ℕ → ℝ} (nn : ∀ j, 0≤K j) {j k : ℕ} (hj : j≤k) : K j≤conormalJetCap K k :=
  Finset.single_le_sum (fun i _ => nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
private theorem jet_cap_mul {K : ℕ → ℝ} (nn : ∀ j, 0≤K j) {j k : ℕ} (hj : j≤k)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : K j*(a*b)≤conormalJetCap K k*a*b :=
  (mul_le_mul_of_nonneg_right (jet_le nn hj) (mul_nonneg ha hb)).trans_eq (mul_assoc ..).symm
theorem conormalAlpha_pos (hD : 1≤D) : 0<2*D := by linarith

/-- The selected pair increment varies only in the primary displacement. The second
tag stays fixed when the reference is subtracted. -/
def conormalPairIncrement (g : GreenLocalRepresentative L Γ.cell.green) (X Y : Cell) (z : P) :=
  twoHoleSelectedPairIncrement g X Y z.1 z.2-twoHoleSelectedPairIncrement g X Y 0 z.2

/-- The actual physical chart exists for each finite Taylor order k with all three
terms realized on the original supported transverse Hilbert space. Its trace and
selected-pair row are both explicit. -/
theorem PhysicalSecondTagFields.exists_physical_conormal_chart (F : PhysicalSecondTagFields Q a D K)
    (G : FullSpectatorFields Q b K) (data : JointPotentialMatrix Q b) (ba : b≤a) (nn : ∀ i, 0≤K i)
    (hD : 1≤D) (k : ℕ) {r : ℝ} (hr : 0<r) (rb : r≤b) (small : K 1*r≤1/(2*D))
    (B : ℕ → ℝ) (bn : ∀ i, 0≤B i)
    (reg : ContDiffOn ℝ ∞ (conormalPairIncrement gr X Y) (ball 0 b))
    (pairCap : ∀ i z, z∈ball 0 b → ‖iteratedFDeriv ℝ i (conormalPairIncrement gr X Y) z‖≤B i)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀⊆ball 0 b)
    {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) :
    let J := conormalGate Q (conormalAlpha_pos hD) mY d sg η sm comp
    ∃ A : J.ChartForm (ball 0 r) k (n*3) 0 ((2*D)*(2*conormalJetCap K k+conormalJetCap B k)) ((2*D)*conormalJetCap B k),
      (∀ x, ‖x‖<b → ∀ u v, A.action x u v=(2*D) • ∫ y in Y₀, referenceChartPair Q (u.val y) (v.val y) (x,y)) ∧
      (∀ x, ‖x‖<b → ∀ u v, A.pair x u v=(2*D) • ∫ y in Y₀, conormalPairIncrement gr X Y (x,y) •
        inner ℂ (Q.evaluation (u.val y)) (Q.evaluation (v.val y))) ∧
      ∀ i, A.derivative i=Real.sqrt (2*D) •
        conormalSpectatorDerivative (Q:=Q) mY (d.d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) η
          (sm.continuous.memLp_top_of_hasCompactSupport comp volume) := by
  classical
  intro J
  let S := supported Q.Carrier mY
  let hA := F.exists_supported_action G ba nn hD mY cap
  let A := hA.choose
  have rep := hA.choose_spec.1
  let hP := exists_supported_scalar_pair_action Q.evaluation Q.contractive (conormalPairIncrement gr X Y) bn reg pairCap mY cap
  let P₁ := hP.choose
  have prep := hP.choose_spec.1
  let T := conormalSpectatorMap Q d sg
  have act := conormalSpectatorMap_act Q d sg
  have jm := conormalGate_form_ae Q (conormalAlpha_pos hD) mY d sg η sm comp
  let hη := sm.continuous.memLp_top_of_hasCompactSupport comp volume
  let drow (i : Fin (n*3)) := conormalSpectatorDerivative (Q:=Q) mY
    (d.d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) η hη
  have capA : 0≤conormalJetCap K k := Finset.sum_nonneg fun i _ => nn i
  have subset : ball (0:Phys) r ⊆ ball 0 b := ball_subset_ball rb
  have sa (u v : S) : ContDiffOn ℝ k (fun x => A x u v) (ball 0 r) :=
    ((hA.choose_spec.2.1 u v).mono subset).of_le (by simp)
  have sp (u v : S) : ContDiffOn ℝ k (fun x => P₁ x u v) (ball 0 r) :=
    ((hP.choose_spec.2.1 u v).mono subset).of_le (by simp)
  have bA (i) (hi : i≤k) (x : Phys) (hx : x∈ball 0 r) (u v : S) :
      ‖iteratedFDeriv ℝ i (fun x => A x u v) x‖≤conormalJetCap K k*‖u‖*‖v‖ := by
    exact (hA.choose_spec.2.2.1 i x (mem_ball_zero_iff.mp (subset hx)) u v).trans
      (jet_cap_mul nn hi _ _ (norm_nonneg _) (norm_nonneg _))
  have bP (i) (hi : i≤k) (x : Phys) (hx : x∈ball 0 r) (u v : S) :
      ‖iteratedFDeriv ℝ i (fun x => P₁ x u v) x‖≤conormalJetCap B k*‖u‖*‖v‖ := by
    exact (hP.choose_spec.2.2 i x (mem_ball_zero_iff.mp (subset hx)) u v).trans
      (jet_cap_mul bn hi _ _ (norm_nonneg _) (norm_nonneg _))
  have move (x : Phys) (hx : x∈ball 0 r) (f h : S) :
      A x (J.form (J.form f)) h-A 0 (J.form (J.form f)) h=A x (J.form f) (J.form h)-A 0 (J.form f) (J.form h) :=
    F.supported_increment_move mY G data ba cap (mem_ball_zero_iff.mp (subset hx)) T act η J.form jm A rep f h
  have ims (x : Phys) (hx : x∈ball 0 r) (f : S) :
      (A x (J.form f) (J.form f)).re=(A x (J.form (J.form f)) f).re+(∑ i, ‖drow i f‖^2)/2 := by
    have eqn := F.supported_ims mY G ba cap (mem_ball_zero_iff.mp (subset hx)) d sg T act η hη J.form jm (A x)
      (rep x (mem_ball_zero_iff.mp (subset hx))) f
    have sum := Equiv.sum_comp (finProdFinEquiv.symm : Fin (n*3) ≃ Fin n × Fin 3)
      (fun ij => ‖conormalSpectatorDerivative (Q:=Q) mY (d.d ij.1 ij.2) η hη f‖^2)
    simp only [Fintype.sum_prod_type] at sum
    exact eqn.trans (congrArg (fun s : ℝ => (A x (J.form (J.form f)) f).re+s/2) sum.symm)
  have low (x : Phys) (hx : x∈ball 0 r) (u : S) : ‖u‖^2≤(2*D)*(A x u u).re :=
    hA.choose_spec.2.2.2 x (mem_ball_zero_iff.mp (subset hx))
      ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (nn 1)).trans small) u
  let chooseChart := AngularChartDomain.Mask.normalized_physical_split_chart
    (G:=conormalTransverseChart Q (conormalAlpha_pos hD) mY) (k:=k) (m:=n*3) J isOpen_ball (mem_ball_self hr)
    (conormalAlpha_pos hD).le capA A P₁ sa sp bA bP move drow ims low
  let B₁ := chooseChart.choose
  have action := chooseChart.choose_spec.2.2.2.1
  have pair := chooseChart.choose_spec.2.1
  refine ⟨B₁,?_,?_,chooseChart.choose_spec.2.2.2.2⟩
  · intro x hx u v
    exact (congrArg (fun form : S →L⋆[ℂ] S →L[ℂ] ℂ => form u v) (action x)).trans
      (congrArg ((2*D) • ·) (rep x hx u v))
  · intro x hx u v
    exact (congrArg (fun form : S →L⋆[ℂ] S →L[ℂ] ℂ => form u v) (pair x)).trans
      (congrArg ((2*D) • ·) (prep x hx u v))

end ThermalCrystals.Ground.GroundCell

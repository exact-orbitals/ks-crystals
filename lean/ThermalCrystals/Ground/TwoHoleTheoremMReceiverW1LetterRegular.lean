import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterVarying
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordForm

/-! # The regular form and its reference shift on the first receiver test -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap LiftRegularity PhysicalBoundary TopZero GateKinetic
open private form_test_int from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordTransfer
open private topJoint_scalar_pair from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroJointTest
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private letter_neg from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green X Y σ C}
    {d : ℕ}
local notation "N" => (2*d+3)

private theorem letter_matrix (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a)
    (θ : Q.Carrier) {O : Set (Chart d)} (ho : MeasurableSet O)
    (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a)
    {φ : PartialWaveSpace d → ℝ} {β : Phys → ℝ}
    (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (sy : ContDiff ℝ ∞ β) (cy : HasCompactSupport β)
    (sub : tsupport φ ×ˢ tsupport β ⊆ O)
    {W : Chart d → Q.Carrier} (mw : MemLp W 2 volume)
    (V : Column N (Column 3 Q.Carrier))
    (read : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport β → V x y = W (x,y)) :
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    (pair φ β (fun z => inner ℂ (F.op 0 Fin.elim0 z.2 θ) (W z))).re =
      ∫ y, β y * inner ℝ (F.op 0 Fin.elim0 y (probe b V y)) θ := by
  intro b
  let q := fun z : Chart d => inner ℂ (F.op 0 Fin.elim0 z.2 θ) (W z)
  let L := secondTagFormAction (F.lp 0 Fin.elim0)
  let R := L.compLpL 2 (volume : Measure (PartialWaveSpace d)) V
  have iq : Integrable (fun z : Chart d => (φ z.1 * β z.2) • q z) := by
    let T := fun y => innerSL ℂ (F.op 0 Fin.elim0 y θ)
    have ct : Continuous T := (innerSL ℂ).continuous.comp
      ((F.continuous 0 Fin.elim0).clm_apply continuous_const)
    exact form_test_int ho hy T ct sx cx sy cy sub mw
  have rev : Integrable (fun z : Phys × PartialWaveSpace d => (β z.1 * φ z.2) • q z.swap) := by
    have h : Integrable (fun z : Chart d => (φ z.1 * β z.2) • q z)
        ((volume : Measure (PartialWaveSpace d)).prod (volume : Measure Phys)) := iq
    refine h.swap.congr ?_
    filter_upwards with z
    change (φ z.2 * β z.1) • q z.swap = _
    rw [mul_comm]
  have tr : inner ℝ (∫ y, β y • probe b R y) θ = (pair φ β q).re := by
    refine Eq.trans ?_ (congrArg Complex.re (pair_swap φ β q))
    refine topZero_contract_pair sy.continuous cy sx.continuous cx R θ (fun z => q z.swap) rev ?_
    filter_upwards [read,L.coeFn_compLpL V] with x hx ex
    filter_upwards [hx,F.lp_ae 0 Fin.elim0,secondTagFormAction_ae (F.lp 0 Fin.elim0) (V x)]
      with y e h p
    intro iy ix
    change R x = L (V x) at ex
    change L (V x) y = _ at p
    change inner ℝ (R x y) θ = (q (x,y)).re
    have e1 : R x y = F.op 0 Fin.elim0 y (W (x,y)) :=
      (congrArg (fun u => u y) ex).trans (p.trans ((congrArg (fun T => T (V x y)) h).trans
        (congrArg (F.op 0 Fin.elim0 y) (e ix iy))))
    exact (congrArg (fun t => inner ℝ t θ) e1).trans (m2_top_zero_word_real F ha θ (W (x,y)) y).symm
  have goal : (pair φ β q).re = ∫ y, β y * inner ℝ (F.op 0 Fin.elim0 y (probe b V y)) θ := by
    refine tr.symm.trans ((topJoint_scalar_pair β sy.continuous cy _ θ).trans ?_)
    have pf : probe b R = L (probe b V) := probe_fiber L b V
    refine integral_congr_ae ?_
    filter_upwards [F.lp_ae 0 Fin.elim0,secondTagFormAction_ae (F.lp 0 Fin.elim0) (probe b V)]
      with y h p
    change L (probe b V) y = _ at p
    have e1 : probe b R y = F.op 0 Fin.elim0 y (probe b V y) :=
      (congrArg (fun u => u y) pf).trans (p.trans (congrArg (fun T => T (probe b V y)) h))
    exact congrArg (fun t => β y * inner ℝ t θ) e1
  exact goal

/-- Both local inputs for the regular-form transfer. Use J = Jδ,
f = J(δ/2) mode and m = mode. The fixed test condition follows
from m1_letter_gate_pair. The padded and joint Q values are identified
by evaluation, without taking any derivative of the mask. -/
theorem m1_letter_regular_read (θ : Q.Carrier)
    (J : ColumnSpace' (Λ.supercell l hl) n →L[ℂ] ColumnSpace' (Λ.supercell l hl) n)
    (sym : J.toLinearMap.IsSymmetric) (fix : Q.evaluation θ = J (Q.evaluation θ))
    (f m : Chart d → ColumnSpace' (Λ.supercell l hl) n)
    (absorb : ∀ z, J (f z) = J (m z))
    {O : Set (Chart d)} (ho : MeasurableSet O)
    {U : Chart d → ℂ} {W w : Chart d → Q.Carrier}
    (scalar : U =ᵐ[volume.restrict O] (fun z => inner ℂ (Q.evaluation θ) (J (m z))))
    (fine : (fun z => Q.evaluation (W z)) =ᵐ[volume.restrict O] f)
    (root : (fun z => Q.evaluation (w z)) =ᵐ[volume.restrict O] f)
    (V : Column N (Column 3 Q.Carrier)) (ξ : Cutoff N) (η : Cutoff 3)
    (rep : ∀ᵐ x ∂volume, ⇑(V x) =ᵐ[volume] fun y => η y • ξ x • w (x,y))
    {φ : PartialWaveSpace d → ℝ} («ω» : Cutoff 3)
    (px : ∀ x ∈ tsupport φ, ξ x = 1) (py : ∀ y ∈ tsupport (⇑«ω»), η y = 1)
    (sub : tsupport φ ×ˢ tsupport (⇑«ω») ⊆ O) :
    (U =ᵐ[volume.restrict O] (fun z => inner ℂ (Q.evaluation θ) (Q.evaluation (W z)))) ∧
    ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → V x y = W (x,y) := by
  constructor
  · filter_upwards [scalar,fine] with z h e
    have step : inner ℂ (Q.evaluation θ) (J (f z)) = inner ℂ (Q.evaluation θ) (f z) :=
      (sym (Q.evaluation θ) (f z)).symm.trans (congrArg (fun t => inner ℂ t (f z)) fix.symm)
    exact h.trans ((congrArg (inner ℂ (Q.evaluation θ)) (absorb z).symm).trans
      (step.trans (congrArg (inner ℂ (Q.evaluation θ)) e.symm)))
  · have same : w =ᵐ[volume.restrict O] W :=
      (root.trans fine.symm).mono (fun _ e => physicalEvaluation_injective Q e)
    rw [EventuallyEq,ae_restrict_iff' ho,Measure.volume_eq_prod] at same
    filter_upwards [rep,Measure.ae_ae_of_ae_prod same] with x a h
    filter_upwards [a,h] with y e b
    intro ix iy
    change V x y = η y • ξ x • w (x,y) at e
    rw [e,px x ix,py y iy,one_smul,one_smul,b (sub ⟨ix,iy⟩)]

/-- Use V = firstLiftFluxRow ξ η of the fine empty Q preimage.
W is the extension from m1_adjoint_fine_inputs. The two Q values
only need to agree on the supports of φ and ω. The shift enters with
positive sign next to the tested physical form, before moving it to
the ordinary side. -/
theorem PhysicalSecondTagFields.m1_letter_regular
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a)
    (θ : Q.Carrier) {O : Set (Chart d)} (ho : MeasurableSet O)
    (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a)
    {φ : PartialWaveSpace d → ℝ} {ψ : Phys → ℝ}
    (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ)
    («ω» : Cutoff 3) (k : Fin 3) (sub : tsupport φ ×ˢ tsupport (⇑«ω») ⊆ O)
    {W : Chart d → Q.Carrier} (mw : MemLp W 2 volume) (U : Chart d → ℂ)
    (scalar : U =ᵐ[volume.restrict O] (fun z => inner ℂ (Q.evaluation θ) (Q.evaluation (W z))))
    (V : Column N (Column 3 Q.Carrier))
    (read : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → V x y = W (x,y)) :
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    let p := yTestDerivative k (⇑«ω» * ψ)
    (pair φ (-p) (fun z => m3ReceiverForm F θ z.2 (W z))).re + C * (pair φ (-p) U).re =
      -(∫ y, p y * inner ℝ (F.op 0 Fin.elim0 y (probe b V y)) θ) := by
  intro b p
  have sp := yTestDerivative_smooth k («ω».contDiff.mul sy)
  have cp : HasCompactSupport p :=
    (show HasCompactSupport (⇑«ω» * ψ) from cy.mul_left).fderiv_apply ℝ (yAxis k)
  have small : tsupport p ⊆ tsupport (⇑«ω») :=
    (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans tsupport_mul_subset_left
  have inside : tsupport φ ×ˢ tsupport p ⊆ O := fun _ h => sub ⟨h.1,small h.2⟩
  have mass : pair φ p U =
      pair φ p (fun z => inner ℂ (Q.evaluation θ) (Q.evaluation (W z))) := by
    unfold pair
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' ho).mp scalar] with z hz
    by_cases h : z ∈ O
    · rw [hz h]
    · have e : φ z.1 * p z.2 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := twoHoleTheoremMTensor φ p) (x := z)
          fun q => h (inside (twoHoleTheoremMTensor_tsupport φ p q))
      rw [e,zero_smul,zero_smul]
  have shift := m2_top_zero_word_form F θ rfl ho hy sx cx sp cp inside mw
    (u := fun z => Q.evaluation (W z)) (Q.evaluation.comp_memLp' mw) (EventuallyEq.refl _ _)
  have shift' : pair φ p (fun z => m3ReceiverForm F θ z.2 (W z)) + C • pair φ p U =
      pair φ p (fun z => inner ℂ (F.op 0 Fin.elim0 z.2 θ) (W z)) :=
    (congrArg (fun t => pair φ p (fun z => m3ReceiverForm F θ z.2 (W z)) + C • t) mass).trans shift
  have hit := letter_matrix F ha θ ho hy sx cx sp cp inside mw V
    (read.mono fun _ hx => hx.mono fun _ h ix iy => h ix (small iy))
  have rr : (pair φ p (fun z => m3ReceiverForm F θ z.2 (W z))).re + C * (pair φ p U).re =
      ∫ y, p y * inner ℝ (F.op 0 Fin.elim0 y (probe b V y)) θ := by
    refine Eq.trans ?_ ((congrArg Complex.re shift').trans hit)
    rw [Complex.add_re,Complex.smul_re,smul_eq_mul]
  have n1 : (pair φ (-p) (fun z => m3ReceiverForm F θ z.2 (W z))).re =
      -(pair φ p (fun z => m3ReceiverForm F θ z.2 (W z))).re :=
    (congrArg Complex.re (letter_neg φ p _)).trans (Complex.neg_re _)
  have n2 : (pair φ (-p) U).re = -(pair φ p U).re :=
    (congrArg Complex.re (letter_neg φ p U)).trans (Complex.neg_re _)
  refine Eq.trans ?_ (congrArg Neg.neg rr)
  refine (congrArg₂ (fun s t => s + C * t) n1 n2).trans ?_
  ring

end ThermalCrystals.Ground.GroundCell

import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerBalance
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterRegular
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
import ThermalCrystals.Ground.TwoHoleGateTransport
import ThermalCrystals.Ground.LiftScalarTransport

/-! # The two physical scalar terms of the signed pair -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap LiftRegularity PhysicalBoundary TopZero GateKinetic Transport
open private letter_matrix from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterRegular
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
local notation "S" => Λ.supercell l hl

section Source
local notation "n" => (M.q*l^3-2)
local notation "K" => ColumnSpace' S n

end Source

variable {n d : ℕ} {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green X Y σ C}

/-- Restore the physical C shift before splitting the ordered form.
Use W from m1_letter_bottom and the measured preimages from the padded
graph. The fine value is needed only through one gate on supp ω. -/
theorem PhysicalSecondTagFields.m1_tower_pair_regular
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a)
    (j k : Fin 3) («ω» : Cutoff 3) (inside : tsupport (⇑«ω») ⊆ ball (0 : Phys) a)
    {O : Set (Chart d)} (ho : MeasurableSet O) (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a)
    {Y₀ : Set Phys} (small : tsupport (⇑«ω») ⊆ Y₀)
    {φ : PartialWaveSpace d → ℝ} {ψ : Phys → ℝ}
    (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ)
    (sub : tsupport φ ×ˢ tsupport (⇑«ω») ⊆ O)
    (u : List (Fin 3) → Column 3 Q.Carrier)
    (g : List (Fin 3) → Fin 3 → Column 3 Q.Carrier)
    (step : ∀ w : List (Fin 3), w = [] ∨ w = [k] →
      HasHilbertWeakGradientN (u w) (fun i => g w i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ Y₀ → g w i y = u (i::w) y)
    {b : Rep n} (G : FirstDerivatives S b)
    (perm : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q)
    (A : Q.Carrier →L[ℝ] Q.Carrier)
    (act : ∀ v, Q.evaluation (A v) = twoHoleColumnMult S b (Q.evaluation v))
    (θ : Q.Carrier) {W : Chart d → Q.Carrier} (mw : MemLp W 2 volume) (U : Chart d → ℂ) :
    let Θ := A (A θ)
    let p : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    let fine := probe p (topZeroSlices W)
    let τ := yTestDerivative k (yTestDerivative j (⇑«ω» * ψ))
    let B₁ := fun i => F.lp 1 (Fin.cons (yAxis i) Fin.elim0)
    let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
    let L := A.compLpL 2 (volume : Measure Phys)
    let q := jetColumn (fun y => ψ y • A θ)
    U =ᵐ[volume.restrict O] (fun z => inner ℂ (Q.evaluation Θ) (Q.evaluation (W z))) →
    (∀ᵐ y ∂volume, y ∈ tsupport (⇑«ω») →
      twoHoleColumnMult S b (Q.evaluation (fine y)) =
        twoHoleColumnMult S b (Q.evaluation (u [] y))) →
    (pair φ τ (fun z => m3ReceiverForm F Θ z.2 (W z))).re + C * (pair φ τ U).re =
      inner ℝ (secondTagFormAction B₂ (L (cutColumn «ω» (u [])))) q +
      inner ℝ (secondTagFormAction (B₁ k) (L (cutColumn «ω» (u [j])))) q +
      inner ℝ (secondTagFormAction (B₁ j) (L (cutColumn «ω» (u [k])))) q +
      inner ℝ (secondTagFormAction (F.lp 0 Fin.elim0) (cutColumn «ω» (u [j,k]))) (L q) := by
  intro Θ p fine τ B₁ B₂ L q scalar agree
  have st : ContDiff ℝ ∞ τ := yTestDerivative_smooth k (yTestDerivative_smooth j («ω».contDiff.mul sy))
  have cm : HasCompactSupport (⇑«ω» * ψ) := cy.mul_left
  have ct : HasCompactSupport τ := (cm.fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k)
  have sj : tsupport (yTestDerivative j (⇑«ω» * ψ)) ⊆ tsupport (⇑«ω») :=
    (tsupport_fderiv_apply_subset ℝ (yAxis j)).trans tsupport_mul_subset_left
  have subτ : tsupport τ ⊆ tsupport (⇑«ω») := (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans sj
  have chart : tsupport φ ×ˢ tsupport τ ⊆ O := fun _ h => sub ⟨h.1,subτ h.2⟩
  have mass : pair φ τ U =
      pair φ τ (fun z => inner ℂ (Q.evaluation Θ) (Q.evaluation (W z))) :=
    by
      unfold pair
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' ho).mp scalar] with z hz
      by_cases h : z ∈ O
      · rw [hz h]
      · have e : φ z.1 * τ z.2 = 0 :=
          image_eq_zero_of_notMem_tsupport (f := twoHoleTheoremMTensor φ τ) (x := z)
            fun q => h (chart (twoHoleTheoremMTensor_tsupport φ τ q))
        rw [e,zero_smul,zero_smul]
  have shift := m2_top_zero_word_form F Θ rfl ho hy sx cx st ct chart mw
    (u := fun z => Q.evaluation (W z)) (Q.evaluation.comp_memLp' mw) (EventuallyEq.refl _ _)
  have shift' : pair φ τ (fun z => m3ReceiverForm F Θ z.2 (W z)) + C • pair φ τ U =
      pair φ τ (fun z => inner ℂ (F.op 0 Fin.elim0 z.2 Θ) (W z)) :=
    (congrArg (fun t => pair φ τ (fun z => m3ReceiverForm F Θ z.2 (W z)) + C • t) mass).trans shift
  have hit := letter_matrix F ha Θ ho hy sx cx st ct chart mw (topZeroSlices W)
    ((topZeroSlices_ae mw).mono fun _ hx => hx.mono fun _ h _ _ => h)
  have rr : (pair φ τ (fun z => m3ReceiverForm F Θ z.2 (W z))).re + C * (pair φ τ U).re =
      ∫ y, τ y * inner ℝ (F.op 0 Fin.elim0 y (fine y)) Θ := by
    refine Eq.trans ?_ ((congrArg Complex.re shift').trans hit)
    rw [Complex.add_re,Complex.smul_re,smul_eq_mul]
  exact rr.trans (F.m1_tower_seed_matrix ha j k «ω» inside small u g step G perm A act fine
    agree sy cy θ)

end ThermalCrystals.Ground.GroundCell

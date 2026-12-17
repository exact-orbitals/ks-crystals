import ThermalCrystals.Ground.PhysicalSecondTagFlux
import ThermalCrystals.Ground.PhysicalSecondTagSourceHardy
import ThermalCrystals.Ground.PhysicalSecondTagWeak

/-! # Receiver-first form differentiation on the physical chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity GateKinetic PhysicalBoundary
open private scalar_mem from ThermalCrystals.Ground.PhysicalSecondTagSourceHardy
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green X Y σ C}
    (F : PhysicalSecondTagFields Q a D B)
local notation "S" => Λ.supercell l hl

private def seedMatrix (d : ℕ) (dir : Fin d → Phys)
    (v : Column 3 Q.Carrier) (φ : Phys → ℝ) (θ : Q.Carrier) : ℝ :=
  ∫ y, φ y * inner ℝ (F.op d dir y (v y)) θ

private theorem seed_matrix_edge (ha : 0 < a) (d : ℕ) (dir : Fin d → Phys)
    (u : Column 3 Q.Carrier) (g : Fin 3 → Column 3 Q.Carrier)
    (weak : HasHilbertWeakGradientN u (fun i => g i))
    (k : Fin 3) (v : Column 3 Q.Carrier)
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (sub : tsupport φ ⊆ ball (0 : Phys) a)
    (matchv : ∀ᵐ y ∂volume, y ∈ tsupport φ → g k y = v y) (θ : Q.Carrier) :
    seedMatrix F d dir u (yTestDerivative k φ) θ =
      -(seedMatrix F (d+1) (Fin.cons (yAxis k) dir) u φ θ + seedMatrix F d dir v φ θ) := by
  have ev : seedMatrix F d dir v φ θ = seedMatrix F d dir (g k) φ θ := by
    unfold seedMatrix
    apply integral_congr_ae
    filter_upwards [matchv] with y hy
    by_cases h : y ∈ tsupport φ
    · rw [hy h]
    · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]
  rw [ev]
  exact F.weak_derivative ha d dir u g weak φ hs hc sub θ k

/-- Read the coefficient on the cut column and the test on the other side
of the inner product. Both scalar factors stay inside the integral. -/
private theorem seed_matrix_pairing {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R : Lp (H →L[ℝ] H) ∞ (volume : Measure Phys)) (T : Phys → H →L[ℝ] H)
    (read : ⇑R =ᵐ[volume] T) (v : Column 3 H) (η : Cutoff 3)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (A : H →L[ℝ] H) (θ : H) :
    (∫ y, (⇑η * ψ) y * inner ℝ (T y (v y)) (A θ)) =
      inner ℝ (secondTagFormAction R (cutColumn η v))
        (A.compLpL 2 volume (jetColumn (fun y => ψ y • θ))) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read, secondTagFormAction_ae R (cutColumn η v), cutColumn_ae η v,
    A.coeFn_compLpL (jetColumn (fun y => ψ y • θ)), jetColumn_ae (scalar_mem hs.continuous hc θ)]
    with y b c h e z
  rw [c, b, h, e, z, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
    Pi.mul_apply, mul_assoc]

private theorem seed_matrix_action (d : ℕ) (dir : Fin d → Phys)
    (v : Column 3 Q.Carrier) (η : Cutoff 3)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (A : Q.Carrier →L[ℝ] Q.Carrier) (θ : Q.Carrier) :
    seedMatrix F d dir v (⇑η * ψ) (A θ) =
      inner ℝ (secondTagFormAction (F.lp d dir) (cutColumn η v))
        (A.compLpL 2 volume (jetColumn (fun y => ψ y • θ))) :=
  seed_matrix_pairing (H := Q.Carrier) (F.lp d dir) (F.op d dir) (F.lp_ae d dir) v η hs hc A θ

set_option maxHeartbeats 1100000 in
private theorem seed_matrix_twice (ha : 0 < a) (j k : Fin 3)
    (u : List (Fin 3) → Column 3 Q.Carrier)
    (g : List (Fin 3) → Fin 3 → Column 3 Q.Carrier)
    {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (sub : tsupport φ ⊆ ball (0 : Phys) a)
    (step : ∀ w : List (Fin 3), w = [] ∨ w = [k] →
      HasHilbertWeakGradientN (u w) (fun i => g w i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ tsupport φ → g w i y = u (i::w) y)
    (θ : Q.Carrier) :
    let t : Fin 3 → Fin 1 → Phys := fun i => Fin.cons (yAxis i) Fin.elim0
    seedMatrix F 0 Fin.elim0 (u []) (yTestDerivative k (yTestDerivative j φ)) θ =
      seedMatrix F 2 (Fin.cons (yAxis j) (t k)) (u []) φ θ +
      seedMatrix F 1 (t k) (u [j]) φ θ + seedMatrix F 1 (t j) (u [k]) φ θ +
      seedMatrix F 0 Fin.elim0 (u [j,k]) φ θ := by
  intro t
  obtain ⟨w,h⟩ := step [] (by simp)
  obtain ⟨v,e⟩ := step [k] (by simp)
  have sj : tsupport (yTestDerivative j φ) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (yAxis j)
  have first := seed_matrix_edge F ha 0 Fin.elim0 (u []) (g []) w k (u [k])
    (yTestDerivative_smooth j hs) (hc.fderiv_apply ℝ (yAxis j)) (sj.trans sub)
    ((h k).mono fun _ a b => a (sj b)) θ
  have left := seed_matrix_edge F ha 1 (t k) (u []) (g []) w j (u [j]) hs hc sub (h j) θ
  have right := seed_matrix_edge F ha 0 Fin.elim0 (u [k]) (g [k]) v j (u [j,k]) hs hc sub (e j) θ
  rw [first,left,right]
  abel

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 1400000 in
/-- The only row inputs are the projected seed_form_difference outputs
at [] and [k]. At the positive orders, move precisely one of the two
gates to the lower row. The degree-zero operator stays on the left of
the equation with the twice-gated test. -/
theorem PhysicalSecondTagFields.m1_seed_form_pair
    (ha : 0 < a) (j k : Fin 3) (η : Cutoff 3)
    (inside : tsupport (⇑η) ⊆ ball (0 : Phys) a)
    {O : Set Phys} (sub : tsupport (⇑η) ⊆ O)
    (u : List (Fin 3) → Column 3 Q.Carrier)
    (g : List (Fin 3) → Fin 3 → Column 3 Q.Carrier)
    (step : ∀ w : List (Fin 3), w = [] ∨ w = [k] →
      HasHilbertWeakGradientN (u w) (fun i => g w i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ O → g w i y = u (i::w) y)
    {b : Rep n} (A : Q.Carrier →L[ℝ] Q.Carrier)
    (act : ∀ z, Q.evaluation (A z) = twoHoleColumnMult S b (Q.evaluation z))
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q.Carrier) :
    let τ := yTestDerivative k (yTestDerivative j (⇑η * ψ))
    let B₁ := fun i => F.lp 1 (Fin.cons (yAxis i) Fin.elim0)
    let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
    let W := A.compLpL 2 (volume : Measure Phys)
    let q := jetColumn (fun y => ψ y • A θ)
    (∫ y, τ y * inner ℝ (F.op 0 Fin.elim0 y (u [] y)) (A (A θ))) =
      inner ℝ (secondTagFormAction B₂ (W (cutColumn η (u [])))) q +
      inner ℝ (secondTagFormAction (B₁ k) (W (cutColumn η (u [j])))) q +
      inner ℝ (secondTagFormAction (B₁ j) (W (cutColumn η (u [k])))) q +
      inner ℝ (secondTagFormAction (F.lp 0 Fin.elim0) (cutColumn η (u [j,k]))) (W q) := by
  intro τ B₁ B₂ W q
  have t : tsupport (⇑η * ψ) ⊆ tsupport (⇑η) := tsupport_mul_subset_left
  have acts z : ⇑(Q.evaluation (A z)) =ᵐ[columnMeasure' S n]
      fun x => (b x.2.2.2 : ℂ) * Q.evaluation z x := by
    rw [act]
    exact twoHoleColumnMult_ae ..
  have move (d : ℕ) (hd : 0 < d) (dir : Fin d → Phys) (v : Column 3 Q.Carrier) :
      seedMatrix F d dir v (⇑η * ψ) (A (A θ)) =
        inner ℝ (secondTagFormAction (F.lp d dir) (W (cutColumn η v))) q :=
    (seed_matrix_action F d dir v η hs hc A (A θ)).trans
      (secondTagFormAction_mask_pair _ A (F.lp_mask ha d hd dir _ A acts) _ q)
  have eq := seed_matrix_twice F ha j k u g (φ := ⇑η * ψ)
    (η.contDiff.mul hs) hc.mul_left (t.trans inside)
    (fun w hw => ⟨(step w hw).1, fun i => ((step w hw).2 i).mono
      fun _ h hy => h (sub (t hy))⟩) (A (A θ))
  let dir : Fin 3 → Fin 1 → Phys := fun i => Fin.cons (yAxis i) Fin.elim0
  have first := congrArg₂ (· + ·)
    (move 2 (by decide) (Fin.cons (yAxis j) (dir k)) (u []))
    (move 1 (by decide) (dir k) (u [j]))
  have positive := congrArg₂ (· + ·) first (move 1 (by decide) (dir j) (u [k]))
  exact eq.trans (congrArg₂ (· + ·) positive
    (seed_matrix_action F 0 Fin.elim0 (u [j,k]) η hs hc A (A θ)))

end ThermalCrystals.Ground.GroundCell

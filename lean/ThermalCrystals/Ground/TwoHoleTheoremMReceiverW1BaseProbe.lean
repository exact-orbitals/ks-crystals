import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTensor
import ThermalCrystals.Ground.PhysicalSecondTagSignedSource
import ThermalCrystals.Ground.PhysicalSecondTagLp
import ThermalCrystals.Ground.LiftRadialDriftColumnGradient

/-! # Differentiate the effective X form against scalar receiver tests -/

/-! # The first tested receiver equation, without a second form derivative -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {m : ℕ} {E X H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private columnMatrix map_line from ThermalCrystals.Ground.LiftJointMatrixDerivative

private theorem first_receiver_matrix_probe (U : Set Phys)
    (B : Phys → E →L[ℝ] E) (D : Fin 3 → Phys → E →L[ℝ] E)
    (cb : Continuous B) (cd : ∀ i, Continuous (D i))
    (sym : ∀ y, (B y).toLinearMap.IsSymmetric) (dsym : ∀ i y, (D i y).toLinearMap.IsSymmetric)
    (der : ∀ i y, y ∈ U → HasLineDerivAt ℝ B (D i y) y (yAxis i))
    (u : Column 3 (Column m E)) (du : Fin 3 → Column 3 (Column m E))
    (weak : HasHilbertWeakGradientN u (fun i => du i))
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (inside : tsupport φ ⊆ U)
    (θ : Column m E) (i : Fin 3) :
    jointFormTest B u θ (yTestDerivative i φ) =
      -(jointFormTest (D i) u θ φ + jointFormTest B (du i) θ φ) := by
  let M := columnMatrix (F := E) m
  have conv (A : E →L[ℝ] E) (v : Column m E) :
      inner ℝ (M A v) θ = ∫ x, inner ℝ (A (v x)) (θ x) := by
    change inner ℝ (A.compLpL 2 volume v) θ = _
    rw [L2.inner_def]
    exact integral_congr_ae ((A.coeFn_compLpL v).mono fun x h => congrArg (fun z => inner ℝ z (θ x)) h)
  have lifted (i : Fin 3) (y : Phys) (hy : y ∈ U) :
      HasLineDerivAt ℝ (fun x => M (B x)) (M (D i y)) y (EuclideanSpace.single i (1 : ℝ)) := by
    simpa only [yAxis] using (map_line (E := E →L[ℝ] E) (V := Column m E →L[ℝ] Column m E)
      M (f := B) (der i y hy))
  have equation := weak_matrix_derivative U (fun y => M (B y)) (fun i y => M (D i y))
    (M.continuous.comp cb) (fun i => M.continuous.comp (cd i))
    (fun y => symmetric_column_pair _ (sym y)) (fun i y => symmetric_column_pair _ (dsym i y))
    lifted u du weak φ hs hc inside θ i
  simpa only [conv, jointFormTest, yTestDerivative, yAxis] using equation

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity Metric
attribute [local instance 2200] IsScalarTower.left
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
  {hN : M.q * l ^ 3 = n + 2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
  {X Y : Cell} {δ C a D : ℝ} {B : ℕ → ℝ} {Q : E.NormingExteriorForm hN g X Y δ C}

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private receiver_seed_column_cross from ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedField
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {m : ℕ} {X Q : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private theorem probe_inner (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (u : Column 3 X) (v : X) :
    inner ℝ (yProbe φ u) v = ∫ y, φ y * inner ℝ (u y) v := by
  have hi := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hs.continuous hc
  change (innerSLFlip ℝ v) (∫ y, φ y • u y) = _
  rw [← (innerSLFlip ℝ v).integral_comp_comm hi]
  exact integral_congr_ae (.of_forall fun y => real_inner_smul_left _ _ _)

private theorem flux_probe (P : X →L[ℝ] Column m Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) (b : Phys → Q →L[ℝ] Q)
    (rep : ⇑B =ᵐ[volume] b) (u : Column 3 (Column m Q)) (v : X)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    inner ℝ (yProbe φ (m1StepFlux P B u)) v = jointFormTest b u (P v) φ := by
  rw [probe_inner φ hs hc, jointFormTest]
  apply integral_congr_ae
  filter_upwards [rep,m1_step_flux_pair P B u] with y hy hp
  rw [hp v,hy,L2.inner_def]
  exact congrArg (fun r => φ y * r) (integral_congr_ae
    (((b y).coeFn_compLpL (u y)).mono fun x h => congrArg (fun z => inner ℝ z (P v x)) h))

private theorem flux_move (P : X →L[ℝ] Column m Q) (A : Q →L[ℝ] Q) (R : X →L[ℝ] X)
    (read : P.comp R = (A.compLpL 2 volume).comp P)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (pair : ∀ᵐ y ∂volume, ∀ u v, inner ℝ (B y u) (A v) = inner ℝ (B y (A u)) v)
    (u : Column 3 X) (v : X)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    inner ℝ (yProbe φ (m1StepFlux P B (P.compLpL 2 volume u))) (R v) =
      inner ℝ (yProbe φ (m1StepFlux P B ((P.comp R).compLpL 2 volume u))) v := by
  have eq z : P (R z) = A.compLpL 2 volume (P z) := DFunLike.congr_fun read z
  rw [probe_inner φ hs hc, probe_inner φ hs hc]
  apply integral_congr_ae
  filter_upwards [pair, m1_step_flux_pair P B (P.compLpL 2 volume u),
    m1_step_flux_pair P B ((P.comp R).compLpL 2 volume u), P.coeFn_compLpL u,
    (P.comp R).coeFn_compLpL u] with y hy ha hb hu hr
  rw [ha, hb, hu, hr, comp_apply, eq, eq]
  exact congrArg (fun r => φ y * r) (receiver_seed_column_cross A (B y) hy (P (u y)) (P v))

private theorem form_probe (P : X →L[ℝ] Column m Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) (b : Phys → Q →L[ℝ] Q)
    (rep : ⇑B =ᵐ[volume] b) (u : Column 3 X) (v : X)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    let Z := ContinuousLinearMap.id ℝ X - P.adjoint.comp P
    inner ℝ (yProbe φ (secondTagFormAction (receiverSeedXField P B) u)) v =
      inner ℝ (Z (yProbe φ u)) v + jointFormTest b (P.compLpL 2 volume u) (P v) φ := by
  intro Z
  let U := P.compLpL 2 volume u
  let V := m1StepFlux P B U
  have eq : secondTagFormAction (receiverSeedXField P B) u = Z.compLpL 2 volume u + V := by
    apply Lp.ext
    filter_upwards [receiverSeedXField_ae P B, secondTagFormAction_ae (receiverSeedXField P B) u,
      m1_step_flux_pair P B U, Lp.coeFn_add (Z.compLpL 2 volume u) V,
      Z.coeFn_compLpL u, P.coeFn_compLpL u] with y he h hv ha hz hu
    change U y = P (u y) at hu
    rw [h, he, ha, Pi.add_apply, hz]
    apply ext_inner_right ℝ
    intro t
    change inner ℝ (receiverSeedFiberOp P ((B y).compLpL 2 volume) (u y)) t =
      inner ℝ (Z (u y) + m1StepFlux P B U y) t
    rw [inner_add_left, hv, hu]
    simp only [Z, receiverSeedFiberOp, add_apply, comp_apply, id_apply, sub_apply,
      inner_add_left, inner_sub_left, adjoint_inner_left]
    abel
  have hm : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  rw [eq, ← flux_probe P B b rep _ v φ hs hc]
  simp only [yProbe, ← probe_apply hm, map_add, probe_fiber, inner_add_left, U, V]

set_option maxHeartbeats 850000 in
/-- The constant X kinetic part differentiates only the row. The
spectator part also contributes exactly one B₁(k) term. Move one
copy of the weight across that derivative by its true pairing. -/
theorem m1_form_derivative_probe (P : X →L[ℝ] Column m Q) (A : Q →L[ℝ] Q) (R : X →L[ℝ] X)
    (read : P.comp R = (A.compLpL 2 volume).comp P)
    (B C : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (b : Phys → Q →L[ℝ] Q) (db : Fin 3 → Phys → Q →L[ℝ] Q)
    (Ω : Set Phys) (cb : Continuous b) (cd : ∀ i, Continuous (db i))
    (sym : ∀ y, (b y).toLinearMap.IsSymmetric) (dsym : ∀ i y, (db i y).toLinearMap.IsSymmetric)
    (der : ∀ i y, y ∈ Ω → HasLineDerivAt ℝ b (db i y) y (yAxis i))
    (k : Fin 3) (rep : ⇑B =ᵐ[volume] b) (dc : ⇑C =ᵐ[volume] db k)
    (pair : ∀ᵐ y ∂volume, ∀ u v, inner ℝ (C y u) (A v) = inner ℝ (C y (A u)) v)
    (u : Column 3 X) (du : Fin 3 → Column 3 X) (weak : HasHilbertWeakGradientN u (fun i => du i))
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (sub : tsupport φ ⊆ Ω) (v : X) :
    let W := secondTagFormAction (receiverSeedXField P B)
    inner ℝ (yProbe (yTestDerivative k φ) (W u)) (R v) =
      -(inner ℝ (yProbe φ (W (du k))) (R v) +
        inner ℝ (yProbe φ (m1StepFlux P C ((P.comp R).compLpL 2 volume u))) v) := by
  intro W
  have h := first_receiver_matrix_probe Ω b db cb cd sym dsym der (P.compLpL 2 volume u)
    (fun i => P.compLpL 2 volume (du i)) (weakGradient_fiber P u du weak)
    φ hs hc sub (P (R v)) k
  unfold W
  rw [form_probe P B b rep u _ _ (yTestDerivative_smooth k hs) (hc.fderiv_apply ℝ _),
    yProbe_first weak φ hs hc k, map_neg, inner_neg_left, form_probe P B b rep _ _ φ hs hc,
    ← flux_move P A R read C pair u v φ hs hc, flux_probe P C (db k) dc _ _ φ hs hc, h]
  abel

end ThermalCrystals.Ground.LiftRegularity

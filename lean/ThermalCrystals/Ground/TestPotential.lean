module

public import ThermalCrystals.Ground.ColumnTest
public import ThermalCrystals.Ground.CoulombCuspRegularityTools

/-! # The change of the potential against a test with bounded weights

Let `Θ` be a form vector that lives where the product of the field amplitude and the count weight is
at most `W`. Then the change of the potential, when the second tag moves from `0` to `y`, times `Θ`
is a column that is Lipschitz continuous in `y`, with a constant that is linear in the norm of `Θ`
(`exists_testPotential`). It turns the form at the tags `(0, y)` into the inner product of the form
space. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open Interacting Transport SmoothMultiplier

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
  {η : NeutralSmear} {c R : Phys} {r_obs δ a b C C' W : ℝ} {K : ℕ}
  {F : Phys × Phys → C(HoleExterior M l hl c R δ, ℝ)}

/-- At a configuration of weight at most `W` the change of the potential is Lipschitz continuous. -/
theorem _root_.ThermalCrystals.Ground.IncrementJets.lipschitz {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    (jets : IncrementJets Γ hN g η c R r_obs δ a C K F) (hK : 1 ≤ K) (hC : 0 ≤ C)
    {q : HoleExterior M l hl c R δ} (weight : Γ.tagWeight η c R r_obs q.val ≤ W)
    {z z' : Phys × Phys} (hz : z ∈ ball 0 a) (hz' : z' ∈ ball 0 a) :
    |F z q - F z' q| ≤ C * W * ‖z - z'‖ := by
  have diff {x : Phys × Phys} (hx : x ∈ ball (0 : Phys × Phys) a) :
      HasFDerivWithinAt (fun x => F x q) ((ContinuousMap.evalCLM ℝ q).comp (fderiv ℝ F x))
        (ball 0 a) x := by
    have h := ((jets.smooth.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
    exact ((ContinuousMap.evalCLM ℝ q :
      C(HoleExterior M l hl c R δ, ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x h).hasFDerivWithinAt
  have hW : 0 ≤ W := le_trans (mul_nonneg (zero_le_one.trans
    (Γ.one_le_twoHoleFieldFn η c R _ _ r_obs _))
      (zero_le_one.trans (one_le_twoHoleCountMajorant l _ _ _))) weight
  refine (convex_ball (0 : Phys × Phys) a).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => diff hx) (fun x hx => ?_) hz' hz
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hW) fun v => ?_
  have bound := jets.bound 1 hK x hx q fun _ => v
  rw [iteratedFDeriv_one_apply, Fin.prod_univ_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left weight hC)
    (norm_nonneg _))

variable {hn : 2 ≤ M.q * l ^ 3} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}

private theorem norm_mult_le {S : Lattice} {n : ℕ} {h : Rep n} {f : ColumnSpace' S n} {B : ℝ}
    (bound : ∀ᵐ p ∂twoTagColumnMeasure S n, f p ≠ 0 → |h p.2.2.2| ≤ B) :
    ‖symbolMult S h f‖ ≤ B * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [symbolMult_ae h f, bound] with p h₁ h₂
  rw [h₁, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : f p = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (h₂ h) (norm_nonneg _)

private theorem form_eq {A I P X w : ℂ} {C : ℝ} (h₁ : X = A + C * P) (h₂ : X - I = w) :
    A = I + w - C * P := by
  rw [← h₂, h₁]
  ring

/-- **The form at the tags `(0, y)` against a test with bounded weights.** -/
theorem exists_testPotential (Q : Γ.TagForm hn g c R δ C') (mat : JointPotentialMatrix Q b)
    (jets : IncrementJets Γ (Nat.sub_add_cancel hn).symm g η c R r_obs δ a C K F) (hK : 1 ≤ K)
    (hC : 0 ≤ C) {r : ℝ} (hra : r ≤ a) (hrb : r ≤ b) (hW : 0 ≤ W)
    {J : Rep (M.q * l ^ 3 - 2)} (hJ : ∀ q ∉ HoleExterior M l hl c R δ, J q = 0)
    (range : ∀ q, |J q| ≤ 1) {Θ : Q.Carrier}
    (fixed : symbolMult (Λ.supercell l hl) J (Q.evaluation Θ) = Q.evaluation Θ)
    (weight : ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) (M.q * l ^ 3 - 2), Q.evaluation Θ p ≠ 0 →
      Γ.tagWeight η c R r_obs p.2.2.2 ≤ W) :
    ∃ w : Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2),
      HalfHolderOn r (C * W * (1 + √(2 * r)) * ‖Q.evaluation Θ‖) w ∧
      ∀ y ∈ ball (0 : Phys) r, ∀ v : Q.Carrier,
        Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g (reducePosition (Λ.supercell l hl) c)
            (reducePosition (Λ.supercell l hl) R) (centreCharge M c) (centreCharge M R) 0 y
            (Q.evaluation Θ) (Q.evaluation v) =
          inner ℂ Θ v + inner ℂ (w y) (Q.evaluation v) -
            C' * inner ℂ (Q.evaluation Θ) (Q.evaluation v) := by
  have near {y : Phys} (hy : y ∈ ball (0 : Phys) r) : ‖((0 : Phys), y)‖ < r := by
    have small := mem_ball_zero_iff.mp hy
    exact max_lt (by rw [norm_zero]; exact (norm_nonneg _).trans_lt small) small
  have inside {y : Phys} (hy : y ∈ ball (0 : Phys) r) :
      ((0 : Phys), y) ∈ ball (0 : Phys × Phys) a := mem_ball_zero_iff.mpr ((near hy).trans_le hra)
  have ext (G : C(HoleExterior M l hl c R δ, ℝ)) {B : ℝ} (hB : 0 ≤ B)
      (bound : ∀ q, Γ.tagWeight η c R r_obs q.val ≤ W → |G q| ≤ B) :
      ‖exteriorMult (Λ.supercell l hl) hJ G (Q.evaluation Θ)‖ ≤ B * ‖Q.evaluation Θ‖ := by
    refine norm_mult_le (h := zeroExtension hJ G) ?_
    filter_upwards [weight] with p hp h
    by_cases hs : p.2.2.2 ∈ HoleExterior M l hl c R δ
    · rw [zeroExtension_of_mem hJ G hs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (range _)).trans (bound ⟨_, hs⟩ (hp h))
    · rwa [zeroExtension_of_notMem hJ G hs, abs_zero]
  refine ⟨fun y => exteriorMult (Λ.supercell l hl) hJ (F (0, y)) (Q.evaluation Θ), ?_, ?_⟩
  · refine (HalfHolderOn.of_lipschitz (A := C * W * ‖Q.evaluation Θ‖) (by positivity)
      (fun y hy => ?_) fun y hy y' hy' => ?_).mono (le_of_eq (by ring))
    · refine ext _ (mul_nonneg hC hW) fun q hq => ?_
      have := jets.bound 0 (Nat.zero_le _) _ (inside hy) q Fin.elim0
      rw [iteratedFDeriv_zero_apply, Fin.prod_univ_zero, mul_one] at this
      exact this.trans (mul_le_mul_of_nonneg_left hq hC)
    · have sub : exteriorMult (Λ.supercell l hl) hJ (F (0, y)) (Q.evaluation Θ) -
          exteriorMult (Λ.supercell l hl) hJ (F (0, y')) (Q.evaluation Θ) =
          exteriorMult (Λ.supercell l hl) hJ (F (0, y) - F (0, y')) (Q.evaluation Θ) := by
        rw [map_sub]
        rfl
      rw [sub]
      refine (ext _ (B := C * W * ‖y - y'‖) (by positivity) fun q hq => ?_).trans_eq (by ring)
      have := jets.lipschitz hK hC hq (inside hy) (inside hy')
      refine this.trans_eq ?_
      rw [Prod.mk_sub_mk, sub_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  · intro y hy v
    have jet := (mat.jets 0 Fin.elim0 (0, y) ((near hy).le.trans hrb) Θ v).2.1 rfl
    simp only [iteratedFDeriv_zero_apply] at jet
    have value := inner_exteriorMult hJ (F (0, y)) (jets.value _ (inside hy)) (Q.evaluation v)
      (Q.evaluation Θ) fixed
    have flip : inner ℂ (exteriorMult (Λ.supercell l hl) hJ (F (0, y)) (Q.evaluation Θ))
        (Q.evaluation v) = inner ℂ (Q.evaluation Θ)
          (exteriorMult (Λ.supercell l hl) hJ (F (0, y)) (Q.evaluation v)) := symbolMult_symm _ _ _
    have pull : inner ℂ (exteriorMult (Λ.supercell l hl) hJ (F (0, y)) (Q.evaluation Θ))
        (Q.evaluation v) = ∫ p, ((Γ.twoHolePotentialIncrement (Nat.sub_add_cancel hn).symm g
          (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R) (0, y) p.2.2.2 : ℝ) : ℂ)
            * (conj (Q.evaluation Θ p) * Q.evaluation v p)
              ∂twoTagColumnMeasure (Λ.supercell l hl) (M.q * l ^ 3 - 2) := by
      rw [flip, ← inner_conj_symm, value, ← integral_conj]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
      ring
    refine form_eq (X := referenceChartPair Q Θ v (0, y)) ?_ (jet.trans pull.symm)
    rw [referenceChartPair, twoHoleShiftedFormPair, twoHoleSiteCharge_reducePosition,
      twoHoleSiteCharge_reducePosition]

end ThermalCrystals.Ground.GroundCell

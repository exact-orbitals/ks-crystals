module

public import ThermalCrystals.Ground.NormingTest
public import ThermalCrystals.Ground.SecondTrace
public import ThermalCrystals.Ground.TagCell

/-! # The norming test of one cell

The norming vector of a cell is not small behind the mask of width `32 s`. The jets of the lifted
modes behind this mask and behind its two weighted forms bound everything that the norming test
needs, so there are two form vectors, `Ξ` and its image, with uniform bounds which detect the
gradient of the harmonic polynomial of the modes (`exists_cell_test`). -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier

attribute [local instance] InnerProductSpace.complexToReal

namespace TagCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
  {hn : 2 ≤ M.q * l ^ 3} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {c R : Phys} {d₀ : ℕ} {s : ℝ} {last : ℕ} {shift : ℝ} {η : NeutralSmear} {ρ : ℝ}
  {hη : GreenSmear ρ η.profile} {r_obs r C P : ℝ}

/-- The configurations outside the holes of width `16 s` where the two weights are less than `K`. -/
def testSet (T : TagCell Γ hn g c R d₀ s last shift η hη r_obs r C P) (K : ℝ) :
    Set (TwoColumnIndex (M.q * l ^ 3 - 2)) :=
  {p | twoHoleSymbol (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
      (16 * s / l) _ p = 1 ∧
    normingJointSquare (normingPair T.weights.count T.weights.field) p.2.2.2 < K ^ 2}

/-- The value of a mode on the axis behind a weighted mask of depth at most `4`, as the image of the
second trace. -/
theorem mask_secondTrace (T : TagCell Γ hn g c R d₀ s last shift η hη r_obs r C P) (hs : 0 < s)
    (hr : 0 < r) {p q : ℝ} {i : ℕ} (hi : i ≤ 4) {d : ℕ} (hd : d ≤ d₀) {a : Fin (2 * d + 1)} {C₁ : ℝ}
    {mode source form}
    (J : Γ.LiftedModeJets hn g c R T.space (symbolMult (Λ.supercell l hl)
      (Γ.tagWeightedMask η hη c R r_obs (4 * s) p q i)) d a r C₁ mode source form) {y : Phys}
    (hy : ‖y‖ < r) :
    symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) p q i)
        (Γ.twoHoleSecondTrace hn c R (centreCharge M c) (centreCharge M R) s d a y) =
      Real.exp (-centreCharge M R * ‖y‖) • mixedPointValue mode 0 y := by
  obtain ⟨_, _, _, J₅, -⟩ := T.modes 5 le_rfl 0 0 (by simp) (by simp) d hd a
  have h := GroundCell.mask_secondTrace (by positivity : 0 < 4 * s) (by omega : i + 1 ≤ 5) hr J₅ J hy
  rwa [show 8 * (4 * s) / (2 : ℝ) ^ 5 = s by ring] at h

/-- The values of a mode and of its form jet. -/
theorem exists_value_bound (d : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} {Γ : GroundCell M l hl} {hn : 2 ≤ M.q * l ^ 3}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w shift : ℝ}
    {Q : Γ.TagForm hn g c R w shift} {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} {a : Fin (2 * d + 1)} {r C : ℝ}
    {mode source form}, 0 ≤ C → Γ.LiftedModeJets hn g c R Q T d a r C mode source form →
      ∀ X y, ‖mixedPointValue mode X y‖ ≤ A * C ∧ ‖mixedPointValue form X y‖ ≤ A * C := by
  obtain ⟨A₁, h₁, value⟩ := mixed_pointValue.{0} (2 * d + 3) 3 (d + 4) 2 (by omega) (by norm_num)
  obtain ⟨A₂, h₂, value'⟩ := mixed_pointValue.{0} (2 * d + 3) 3 (d + 3) 2 (by omega) (by norm_num)
  refine ⟨√A₁ + √A₂, by positivity, ?_⟩
  intro Λ M l hl Γ hn g c R w shift Q T a r C mode source form hC J X y
  have root {A x y : ℝ} (hA : 0 ≤ A) (h : x ^ 2 ≤ A * y) (hy : y ≤ C ^ 2) : x ≤ √A * C := by
    refine (abs_le_of_sq_le_sq' (h.trans ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hA]
    exact mul_le_mul_of_nonneg_left hy hA
  have e₁ := root h₁ ((value _ _ J.mode_jet).2.2 X y) J.mode_bound
  have e₂ := root h₂ ((value' _ _ J.form_jet).2.2 X y) J.form_bound
  have p₁ : 0 ≤ √A₁ * C := by positivity
  have p₂ : 0 ≤ √A₂ * C := by positivity
  exact ⟨e₁.trans (by linarith), e₂.trans (by linarith)⟩

/-- The coarsest mask of the second trace: it is the image of a bounded form vector, and its product
with the sum of the two weights is bounded. -/
theorem exists_trace_bound (d : ℕ) (hC : 0 ≤ C) (hs : 0 < s) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      {Γ : GroundCell M l hl} {hn : 2 ≤ M.q * l ^ 3}
      {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {last : ℕ}
      {shift : ℝ} {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile} {r_obs P : ℝ}
      (T : TagCell Γ hn g c R d₀ s last shift η hη r_obs r C P), d ≤ d₀ → ∀ a : Fin (2 * d + 1),
      let v := symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 0)
        (Γ.twoHoleSecondTrace hn c R (centreCharge M c) (centreCharge M R) s d a 0)
      (∃ z : T.space.Carrier, ‖z‖ ≤ B ∧ T.space.evaluation z = v) ∧
        ‖twoHoleColumnMult (Λ.supercell l hl) (T.weights.count + T.weights.field) v‖ ≤ B := by
  obtain ⟨A, hA, value⟩ := exists_value_bound d
  refine ⟨2 * (A * C), by positivity, ?_⟩
  intro Λ M l hl Γ hn g c R last shift η ρ hη r_obs P T hd a v
  have at_zero {y : Phys} (hy : y = 0) {f : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} :
      Real.exp (-centreCharge M R * ‖y‖) • f = f := by
    rw [hy, norm_zero, mul_zero, Real.exp_zero, one_smul]
  have trace {p q : ℝ} (hp : |p| ≤ 5) (hq : |q| ≤ 5) :
      ∃ z : T.space.Carrier, ‖z‖ ≤ A * C ∧ T.space.evaluation z =
        symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) p q 0)
          (Γ.twoHoleSecondTrace hn c R (centreCharge M c) (centreCharge M R) s d a 0) := by
    obtain ⟨mode, source, form, J, -⟩ := T.modes 0 (by omega) p q hp hq d hd a
    refine ⟨mixedPointValue form 0 0, (value hC J 0 0).2, ?_⟩
    exact (J.evaluation_pointValue 0 0).trans ((at_zero rfl).symm.trans
      (T.mask_secondTrace hs hr (by omega) hd J (by rwa [norm_zero])).symm)
  have contract (z : T.space.Carrier) : ‖T.space.evaluation z‖ ≤ ‖z‖ :=
    (T.space.evaluation.le_of_opNorm_le T.space.contractive z).trans_eq (one_mul _)
  have pos : 0 ≤ A * C := by positivity
  refine ⟨(trace (by simp) (by simp)).imp fun z h => ⟨h.1.trans (by linarith), h.2⟩, ?_⟩
  rw [T.weights.count_add_field hη (4 * s) 0]
  obtain ⟨z₁, h₁, e₁⟩ := trace (p := 0) (q := 1) (by simp) (by norm_num)
  obtain ⟨z₂, h₂, e₂⟩ := trace (p := 1) (q := 0) (by norm_num) (by simp)
  rw [← e₁, ← e₂]
  exact (norm_add_le _ _).trans (by linarith [contract z₁, contract z₂])

/-- The coarsest mask of a mode behind the mask of depth `3`. -/
theorem mask_value (T : TagCell Γ hn g c R d₀ s last shift η hη r_obs r C P) (hs : 0 < s)
    (hr : 0 < r) {d : ℕ} (hd : d ≤ d₀) {a : Fin (2 * d + 1)} {C₁ : ℝ} {mode source form}
    (J : Γ.LiftedModeJets hn g c R T.space (symbolMult (Λ.supercell l hl)
      (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 3)) d a r C₁ mode source form) :
    symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 0)
        (mixedPointValue mode 0 0) =
      symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 0)
        (Γ.twoHoleSecondTrace hn c R (centreCharge M c) (centreCharge M R) s d a 0) := by
  have e := T.mask_secondTrace hs hr (by omega) hd J (y := 0) (by rwa [norm_zero])
  rw [norm_zero, mul_zero, Real.exp_zero, one_smul, GroundCell.tagWeightedMask_zero_eq] at e
  rw [← e]
  exact Γ.tagWeightedMask_absorb η hη c R r_obs (4 * s) (by positivity) 0 0 (by omega) _

end TagCell

/-- The norming test for a gradient sum, in terms of the images `N v_a` behind the coarsest mask. -/
theorem exists_gradient_test (Λ : Lattice) (k : ℕ) (b : Fin (2 * k + 1)) {δ P H ε B : ℝ}
    (hδ : 0 < δ) (hP : 0 ≤ P) (hH : 0 ≤ H) (hε : 0 < ε) (hB : 0 ≤ B) :
    ∃ K ≥ (1 : ℝ), ∃ V ≥ (0 : ℝ), ∀ {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) (hN : M.q * l ^ 3 = n + 2)
      (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) {X Y : Cell}
      {δ' shift : ℝ} (Q : E.NormingExteriorForm hN green X Y δ' shift) (s m : Rep n)
      (Ds : FirstDerivatives (Λ.supercell l hl) s) (Dm : FirstDerivatives (Λ.supercell l hl) m),
    (∀ q, 0 ≤ s q) → (∀ q, 0 ≤ m q) →
    (∀ (π : Equiv.Perm (Fin n)) k q,
      normingPair s m k (q ∘ π) = normingPair s m k q) →
    (∀ q, (∑ p : Fin n × Fin 3, ∑ k, ((normingPairDerivatives Ds Dm k).d p.1 p.2 q) ^ 2) ≤
      P * normingPair s m 0 q) →
    ∀ (h : Fin 3 → ℝ) (v u : Fin (2 * (k + 1) + 1) → ColumnSpace' (Λ.supercell l hl) n),
      (∀ j, |h j| ≤ H) → (∀ a, ‖u a‖ ≤ B) →
      (∀ a, twoHoleSmoothMask (Λ.supercell l hl) n X Y (32 * δ / l) (u a) =
        twoHoleSmoothMask (Λ.supercell l hl) n X Y (32 * δ / l) (v a)) →
      (∀ a, (∃ z : Q.Carrier, ‖z‖ ≤ B ∧ Q.evaluation z =
          twoHoleSmoothMask (Λ.supercell l hl) n X Y (32 * δ / l) (v a)) ∧
        ‖twoHoleColumnMult (Λ.supercell l hl) (s + m)
          (twoHoleSmoothMask (Λ.supercell l hl) n X Y (32 * δ / l) (v a))‖ ≤ B) →
      ε ≤ ‖twoHoleSmoothMask (Λ.supercell l hl) n X Y (32 * δ / l) (gradientSum k b h v)‖ →
      ∃ x y : Q.Carrier, ‖x‖ ≤ V ∧ ‖y‖ ≤ V ∧
        (∀ θ, inner ℂ x θ = inner ℂ (Q.evaluation y) (Q.evaluation θ)) ∧
        ε ^ 2 / 2 ≤ (inner ℂ (Q.evaluation x) (gradientSum k b h u)).re ∧
        ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n,
          Q.evaluation x p ≠ 0 ∨ Q.evaluation y p ≠ 0 →
          twoHoleSymbol X Y (16 * δ / l) n p = 1 ∧
            normingJointSquare (normingPair s m) p.2.2.2 < K ^ 2 := by
  obtain ⟨G, hG, grad⟩ := exists_gradientSum_bound k b H hH
  obtain ⟨K, hK, V, hV, test⟩ := exists_norming_test Λ (P := P) (H := G * B) hδ hP
    (by positivity) hε
  refine ⟨K, hK, V, hV, ?_⟩
  intro M l n hl E hN green X Y δ' shift Q s m Ds Dm hs hm sym cost h v u hh hu same images large
  set N := twoHoleSmoothMask (Λ.supercell l hl) n X Y (32 * δ / l)
  choose z hz ez using fun a => (images a).1
  have image : N (gradientSum k b h u) = gradientSum k b h fun a => N (v a) := by
    rw [map_gradientSum]
    exact congrArg _ (funext same)
  rw [map_gradientSum] at large
  refine test E hN green Q s m Ds Dm hs hm sym cost (gradientSum k b h u) (gradientSum k b h z)
    ?_ ?_ (grad h hh z hB hz) (grad h hh u hB hu) ?_
  · rw [map_gradientSum]
    exact (congrArg _ (funext ez)).trans image.symm
  · exact large.trans_eq (congrArg norm image.symm)
  · refine (congrArg norm (congrArg _ image)).trans_le ?_
    rw [map_gradientSum]
    exact grad h hh _ hB fun a => (images a).2

/-- **The norming test for all large cells.** -/
theorem exists_cell_test (Λ : Lattice) (k : ℕ) (b : Fin (2 * k + 1)) {s r C P H ε : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hC : 0 ≤ C) (hP : 0 ≤ P) (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∃ V ≥ (0 : ℝ), ∀ {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
      {hn : 2 ≤ M.q * l ^ 3} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
      {c R : Phys} {last : ℕ} {shift : ℝ} {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile}
      {r_obs : ℝ} (T : TagCell Γ hn g c R (k + 2) s last shift η hη r_obs r C P) (i : Fin 3),
      (∀ j, |Γ.twoHolePairHessian g c R i j| ≤ H) →
      ε ≤ ‖Γ.twoHoleSmoothMask c R (32 * s)
        (Γ.twoHoleNormingVector hn g c R (centreCharge M c) (centreCharge M R) s k b i)‖ →
      ∀ {mode source : (a : Fin (2 * (k + 1) + 1)) → List (Fin (2 * (k + 1) + 3)) →
          List (Fin 3) → MixedSobolev.PartialWaveSpace (k + 1) × Phys →
            ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
        {form : (a : Fin (2 * (k + 1) + 1)) → List (Fin (2 * (k + 1) + 3)) →
          List (Fin 3) → MixedSobolev.PartialWaveSpace (k + 1) × Phys → T.space.Carrier},
      (∀ a, Γ.LiftedModeJets hn g c R T.space (symbolMult (Λ.supercell l hl)
        (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 3)) (k + 1) a r C (mode a) (source a) (form a)) →
      ∃ x y : T.space.Carrier, ‖x‖ ≤ V ∧ ‖y‖ ≤ V ∧
        (∀ θ, inner ℂ x θ = inner ℂ (T.space.evaluation y) (T.space.evaluation θ)) ∧
        ε ^ 2 / 2 ≤ (inner ℂ (T.space.evaluation x)
          (gradientSum k b (Γ.twoHolePairHessian g c R i) fun a => mixedPointValue (mode a) 0 0)).re ∧
        ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) (M.q * l ^ 3 - 2),
          T.space.evaluation x p ≠ 0 ∨ T.space.evaluation y p ≠ 0 → p ∈ T.testSet K := by
  obtain ⟨A, hA, value⟩ := TagCell.exists_value_bound (k + 1)
  obtain ⟨B, hB, trace⟩ := TagCell.exists_trace_bound (d₀ := k + 2) (k + 1) hC hs hr
  have pos : 0 ≤ A * C := by positivity
  obtain ⟨K, hK, V, hV, test⟩ := exists_gradient_test Λ k b (B := A * C + B) hs hP hH hε
    (by positivity)
  refine ⟨K, hK, V, hV, ?_⟩
  intro M l hl Γ hn g c R last shift η ρ hη r_obs T i hess large mode source form J
  have mask (f) : twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2)
      (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R) (32 * s / l) f =
        symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 0) f := by
    rw [GroundCell.tagWeightedMask_zero Γ η hη c R r_obs (4 * s) 0 f, pow_zero, div_one,
      show 8 * (4 * s) = 32 * s by ring]
  refine test Γ (Nat.sub_add_cancel hn).symm g T.space
    T.weights.count T.weights.field T.weights.countD T.weights.fieldD
    (fun q => zero_le_one.trans (T.weights.one_le_count q))
    (fun q => zero_le_one.trans (T.weights.one_le_field q)) T.weights.symm T.weights.cost
    (Γ.twoHolePairHessian g c R i)
    (fun a => Γ.twoHoleSecondTrace hn c R (centreCharge M c) (centreCharge M R) s (k + 1) a 0)
    (fun a => mixedPointValue (mode a) 0 0) hess
    (fun a => ((value hC (J a) 0 0).1).trans (by linarith)) (fun a => ?_) (fun a => ?_) large
  · rw [mask, mask]
    exact T.mask_value hs hr (by omega) (J a)
  · rw [mask]
    obtain ⟨⟨z, hz, ez⟩, h⟩ := trace T (by omega) a
    exact ⟨⟨z, hz.trans (by linarith), ez⟩, h.trans (by linarith)⟩

end ThermalCrystals.Ground

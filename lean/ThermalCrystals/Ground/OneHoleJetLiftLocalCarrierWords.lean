import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierPair
import ThermalCrystals.Ground.OneHoleJetLiftLowerWord
import ThermalCrystals.Ground.OneHoleJetLiftProduct

/-! # From the scalar form jets to operator bounds

Differentiate on the open tag ball, before any radial localization.
The actual symbol is smooth for a fixed cell. Uniformity is obtained
only after taking the adjoint of the shifted form inclusion.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
open private signed_real_pair from ThermalCrystals.Ground.OneHoleJetLiftSignedSource
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode
open private multiplierOp multiplier_sym from ThermalCrystals.Ground.OneHoleJetLiftProduct
attribute [local instance] InnerProductSpace.complexToReal

private def pairPartial (P : Phys → ℂ) : List (Fin 3) → Phys → ℂ
  | [] => P
  | i::w => fun x => fderiv ℝ (pairPartial P w) x (EuclideanSpace.single i 1)

private theorem pair_smooth {P : Phys → ℂ} {x : Phys} (sm : ContDiffAt ℝ ∞ P x)
    (w : List (Fin 3)) : ContDiffAt ℝ ∞ (pairPartial P w) x := by
  induction w with
  | nil => exact sm
  | cons i w ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem pair_price {P : Phys → ℂ} {x : Phys} (sm : ContDiffAt ℝ ∞ P x)
    (w : List (Fin 3)) : ‖pairPartial P w x‖ ≤ ‖iteratedFDeriv ℝ w.length P x‖ := by
  have all (v : List (Fin 3)) (k : ℕ) : ‖iteratedFDeriv ℝ k (pairPartial P v) x‖ ≤
      ‖iteratedFDeriv ℝ (k+v.length) P x‖ := by
    induction v generalizing k with
    | nil => exact le_rfl
    | cons i v ih =>
      let e := EuclideanSpace.single i (1:ℝ)
      have s := (pair_smooth sm v).fderiv_right (m := ∞) (by simp)
      have h := norm_iteratedFDeriv_clm_apply_const (c := e) (n := k)
        s (x := x) (mod_cast le_top)
      rw [norm_iteratedFDeriv_fderiv,show ‖e‖ = 1 by simp [e,PiLp.norm_single],one_mul] at h
      rw [show k+(i::v).length = (k+1)+v.length by simp only [List.length_cons]; omega]
      exact h.trans (ih (k+1))
  have h₀ := all w 0
  rw [norm_iteratedFDeriv_zero, Nat.zero_add] at h₀
  exact h₀

private theorem pair_identify (f : List (Fin 3) → Phys → ℂ)
    (line : ∀ w i x, HasLineDerivAt ℝ (f w) (f (i::w) x) x (EuclideanSpace.single i (1:ℝ)))
    {P : Phys → ℂ} {s : ℝ}
    (same : ∀ x ∈ ball (0:Phys) s, ContDiffAt ℝ ∞ P x ∧ f [] x = P x - P 0)
    (w : List (Fin 3)) (x : Phys) (hx : x ∈ ball (0:Phys) s) :
    f w x = pairPartial P w x - (if w = [] then P 0 else 0) := by
  induction w generalizing x with
  | nil => simpa only [pairPartial,if_true] using (same x hx).2
  | cons i w ih =>
    let e := EuclideanSpace.single i (1:ℝ)
    let c := if w = [] then P 0 else 0
    have a : HasDerivAt (fun t : ℝ => f w (x+t • e)) (f (i::w) x) 0 := line w i x
    have b : HasDerivAt (fun t : ℝ => pairPartial P w (x+t • e)) (pairPartial P (i::w) x) 0 :=
      ((pair_smooth (same x hx).1 w).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt e
    have cont : Continuous (fun t : ℝ => x + t • e) := by fun_prop
    have move : Tendsto (fun t : ℝ => x+t • e) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using cont.tendsto 0
    have eq : (fun t : ℝ => f w (x+t • e)) =ᶠ[𝓝 0] (fun t => pairPartial P w (x+t • e) - c) := by
      filter_upwards [move (isOpen_ball.mem_nhds hx)] with t h using ih _ h
    simpa only [List.cons_ne_nil,if_false,sub_zero] using
      a.unique ((b.sub_const c).congr_of_eventuallyEq eq)

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S : Lattice} {n : ℕ}

/-- The coefficient is represented by a bounded real operator on the
form carrier. Its definition does not require mapping that domain into itself. -/
def oneHoleCarrierMult (I : F →L[ℝ] ColumnSpace S n) : Rep n →L[ℝ] F →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ F (ColumnSpace S n) F I.adjoint).comp
    (((ContinuousLinearMap.compL ℝ F (ColumnSpace S n) (ColumnSpace S n)).flip I).comp
      (multiplierOp S n))

theorem oneHole_carrier_mult_apply (I : F →L[ℝ] ColumnSpace S n) (b : Rep n) (v : F) :
    oneHoleCarrierMult I b v = I.adjoint (columnMult S b (I v)) := by
  change I.adjoint (gateCLM S n b (I v)) = _
  rw [gateCLM_apply]

theorem oneHole_carrier_mult_sym (I : F →L[ℝ] ColumnSpace S n) (b : Rep n) :
    (oneHoleCarrierMult I b).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (I.adjoint (multiplierOp S n b (I u))) v =
    inner ℝ u (I.adjoint (multiplierOp S n b (I v)))
  rw [I.adjoint_inner_left,I.adjoint_inner_right]
  exact multiplier_sym b _ _

theorem oneHole_carrier_mult_bound (I : F →L[ℝ] ColumnSpace S n) (b : Rep n) {D : ℝ}
    (hD : 0 ≤ D) (bd : ∀ u v : F, ‖inner ℂ (I u) (columnMult S b (I v))‖ ≤ D*(‖u‖*‖v‖))
    (v : F) : ‖oneHoleCarrierMult I b v‖ ≤ D*‖v‖ := by
  let y := oneHoleCarrierMult I b v
  have h : ‖y‖*‖y‖ ≤ ‖y‖*(D*‖v‖) := by
    have test : inner ℝ y y = (inner ℂ (I y) (columnMult S b (I v))).re := by
      calc
        _ = inner ℝ y (I.adjoint (columnMult S b (I v))) :=
          congrArg (inner ℝ y) (oneHole_carrier_mult_apply I b v)
        _ = _ := by
          rw [I.adjoint_inner_right, real_inner_comm]
          let hilbert : InnerProductSpace ℝ (ColumnSpace S n) := inferInstance
          let native : InnerProductSpace ℝ (ColumnSpace S n) := MeasureTheory.L2.innerProductSpace
          exact (same_real_inner hilbert native (columnMult S b (I v)) (I y)).trans
            (signed_real_pair _ _)
    rw [← sq,← real_inner_self_eq_norm_sq,test,mul_left_comm]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (bd y v))
  by_cases hz : y = 0
  · change ‖y‖ ≤ _
    rw [hz,norm_zero]
    exact mul_nonneg hD (norm_nonneg _)
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hz)

end

theorem oneHole_carrier_word_price {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (θ : NeutralSmear) {ρ : ℝ} (hθ : GreenSmear ρ θ.profile)
    (u v : ColumnSpace (Λ.supercell l hl) (spectators M l)) {s : ℝ} {P : Phys → ℂ}
    (same : ∀ x ∈ ball (0:Phys) s, ContDiffAt ℝ ∞ P x ∧
      inner ℂ u (columnMult (Λ.supercell l hl) (E.oneHoleIncrementRep θ hθ c x) v) = P x - P 0)
    (w : List (Fin 3)) (hw : w ≠ []) (x : Phys) (hx : x ∈ ball (0:Phys) s) :
    ‖inner ℂ u (columnMult (Λ.supercell l hl) (E.oneHoleLowerWord θ hθ c w x) v)‖ ≤
      ‖iteratedFDeriv ℝ w.length P x‖ := by
  let R := ((innerSL ℂ u).restrictScalars ℝ).comp (columnMultRepCLM (Λ.supercell l hl) v)
  let f := fun a y => R (E.oneHoleLowerWord θ hθ c a y)
  have line (a i y) : HasLineDerivAt ℝ (f a) (f (i::a) y) y (EuclideanSpace.single i (1:ℝ)) :=
    R.hasFDerivAt.comp_hasDerivAt 0 (E.oneHoleLowerWord_line θ hθ c a i y)
  have eq := pair_identify f line (P := P) (s := s) (fun y hy => by
    refine ⟨(same y hy).1,?_⟩
    have nil : E.oneHoleLowerWord θ hθ c [] y = E.oneHoleIncrementRep θ hθ c y := by
      apply ContinuousMap.ext
      intro q
      rfl
    unfold f
    rw [nil]
    exact (same y hy).2) w x hx
  change ‖f w x‖ ≤ _
  rw [eq,if_neg hw,sub_zero]
  exact pair_price (same x hx).1 w

end ThermalCrystals.Ground

module

public import ThermalCrystals.Ground.RetainedFirstTagExpansion
public import ThermalCrystals.Ground.RetainedLowerSource
public import ThermalCrystals.Ground.RetainedSmallError
public import ThermalCrystals.Ground.RowSplitCoupling

/-! # The limit of the first-tag source

Let `w` be a term of the expansion of the first-tag source, of order `j`, and let `e` be the degree
of a mode. The power of `r = ‖X‖` of the limit is `j + e - d`. If it is zero, then `e ≤ q` and the
limit is a smooth function of `y` times a lower mode. If `e = q + 1` and the power is two, then the
trace of the mode of degree `q + 1` gives the leading term, and for the norming component the sum of
these terms is the coupling `P.coupling`. All other parts are errors of order four with a small odd
part (`firstTagLimit`). -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.RetainedSequence
open Interacting Transport GroundCell AxisBootstrap FactorizedCorner

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}

theorem Word.limit_contDiffOn (w : U.Word) :
    ContDiffOn ℝ 1 w.limit (ball 0 ‖U.separation‖) := by
  obtain ⟨b, k, ι⟩ := w
  cases b
  · exact contDiffOn_const
  · exact U.pairLimit_contDiffOn (Nat.succ_ne_zero k) ι

/-- The limit of the coefficient of the mode `(e, i)` in the term `w`, without the power of `r`. -/
def Word.weight (w : U.Word) (d : ℕ) (a : Fin (2 * d + 1)) (e : ℕ) (i : Fin (2 * e + 1))
    (y : Phys) : ℝ :=
  (Nat.factorial w.order : ℝ)⁻¹ * w.limit y * harmonicMonomialCoupling d a w.directions e i

theorem Word.weight_contDiffOn (w : U.Word) (d : ℕ) (a : Fin (2 * d + 1)) (e : ℕ)
    (i : Fin (2 * e + 1)) : ContDiffOn ℝ 1 (w.weight d a e i) (ball 0 ‖U.separation‖) :=
  (contDiffOn_const.mul w.limit_contDiffOn).mul contDiffOn_const

theorem Word.order_pos (w : U.Word) : 0 < w.order := Nat.succ_pos _

/-- The coefficient of a lower mode in the limit. -/
def Word.smoothCoeff (w : U.Word) (d : ℕ) (a : Fin (2 * d + 1)) (e : ℕ) (i : Fin (2 * e + 1))
    (y : Phys) : ℂ :=
  if w.order + e = d then ((-w.weight d a e i y : ℝ) : ℂ) else 0

namespace RetainedChart

variable (P : U.RetainedChart)

theorem radialMode_eq (e : ℕ) (b : Fin (2 * e + 1)) (σ : TestIndex) {d : ℕ} (z : Chart d) :
    P.radialMode e b σ ‖z.1‖ z.2 =
      P.gauge e ‖z.1‖ z.2 • P.value e b σ (EuclideanSpace.single 0 ‖z.1‖, z.2) := by
  simp only [radialMode, lowerPart, gauge, PiLp.norm_single, norm_norm, Bool.false_eq_true,
    ite_false]

/-- The limit of a term of the expansion. -/
def limitTerm (d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (w : U.Word) (e : ℕ)
    (i : Fin (2 * e + 1)) (z : Chart d) : ℂ :=
  ((w.weight d a e i z.2 * ‖z.1‖ ^ (w.order + e - d) : ℝ) : ℂ) *
    P.radialMode e i (w.test τ) ‖z.1‖ z.2

/-- The part of the leading function `K` that comes from the term `w` and the mode `(e, i)`. -/
def leadingCoeff (d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (w : U.Word) (e : ℕ)
    (i : Fin (2 * e + 1)) (y : Phys) : ℂ :=
  if e = U.q + 1 ∧ w.order + e = d + 2 then (((2 * d + 3 : ℕ) * w.weight d a e i y : ℝ) : ℂ) *
    (Real.exp (-(centreCharge M U.nucleus * ‖y‖)) • P.value e i (w.test τ) (0, y)) else 0

theorem axis_continuous (d e : ℕ) : Continuous fun z : Chart d =>
    ((EuclideanSpace.single 0 ‖z.1‖ : MixedSobolev.PartialWaveSpace e), z.2) :=
  (((PiLp.continuous_toLp 2 fun _ => ℝ).comp
    (continuous_single (A := fun _ => ℝ) (0 : Fin (2 * e + 3)))).comp continuous_fst.norm).prodMk
      continuous_snd

theorem gauge_continuous (d e : ℕ) :
    Continuous fun z : Chart d => P.gauge e ‖z.1‖ z.2 :=
  Real.continuous_exp.comp (((continuous_const.mul continuous_fst.norm).add
    (continuous_const.mul continuous_snd.norm)).neg)

private theorem weight_continuousOn (w : U.Word) (d : ℕ) (a : Fin (2 * d + 1)) (e : ℕ)
    (i : Fin (2 * e + 1)) {T : ℝ} (hT : T < ‖U.separation‖) :
    ContinuousOn (fun z : Chart d => w.weight d a e i z.2) (closedBall 0 T) :=
  (w.weight_contDiffOn d a e i).continuousOn.comp continuous_snd.continuousOn fun z hz =>
    mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt ((mem_closedBall_zero_iff.mp hz).trans_lt hT))

/-- The limit of a term is a lower mode with a smooth coefficient, a part of the leading term and an
error of order four. -/
theorem limitTerm_split {d : ℕ} (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex) (w : U.Word)
    {e : ℕ} (he : e ≤ U.q + 2) (i : Fin (2 * e + 1)) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hTr : T ≤ P.r) (hTs : T < ‖U.separation‖) :
    SmallError T (fun z : Chart d => -P.limitTerm d a τ w e i z -
      w.smoothCoeff d a e i z.2 * P.radialMode e i (w.test τ) ‖z.1‖ z.2 -
        couplingSource d (twoHoleKappa (centreCharge M c) (U.q + 1))
          (P.leadingCoeff d a τ w e i) z) := by
  have order := w.order_pos
  by_cases vanish : w.order + e < d ∨ w.order + d < e ∨ Odd (w.order + d + e)
  · refine SmallError.zero.congr hT fun z _ => ?_
    have weight (y : Phys) : w.weight d a e i y = 0 := by
      rw [Word.weight, harmonicMonomialCoupling_eq_zero a w.directions i vanish, mul_zero]
    simp [limitTerm, Word.smoothCoeff, leadingCoeff, couplingSource, weight]
  rw [not_or, not_or, Nat.not_odd_iff_even, Nat.even_iff] at vanish
  by_cases smooth : w.order + e = d
  · refine SmallError.zero.congr hT fun z _ => ?_
    have high : ¬(e = U.q + 1 ∧ w.order + e = d + 2) := by omega
    have power : w.order + e - d = 0 := by omega
    simp only [limitTerm, Word.smoothCoeff, leadingCoeff, couplingSource, ite_eq_left smooth,
      ite_eq_right high, power, pow_zero, mul_one, smul_zero, neg_zero, sub_zero,
      Complex.ofReal_neg]
    ring
  let φ := fun z : Chart d => ((-(w.weight d a e i z.2 * P.gauge e ‖z.1‖ z.2) : ℝ) : ℂ)
  have cφ : ContinuousOn φ (closedBall 0 T) := Complex.continuous_ofReal.comp_continuousOn
    ((weight_continuousOn w d a e i hTs).mul (P.gauge_continuous d e).continuousOn).neg
  let D := fun z : Chart d => P.value e i (w.test τ) (EuclideanSpace.single 0 ‖z.1‖, z.2) -
    P.value e i (w.test τ) (0, z.2)
  obtain ⟨B, rate⟩ := P.value_rate e he i (w.test τ)
  have radial (z : Chart d) : ‖(EuclideanSpace.single 0 ‖z.1‖ : MixedSobolev.PartialWaveSpace e)‖ = ‖z.1‖ := by
    rw [PiLp.norm_single, norm_norm]
  have cont := P.value_continuous e he i (w.test τ)
  have quadratic (p : ℕ) (hp : 2 ≤ p) :
      SmallError T (fun z : Chart d => ((‖z.1‖ ^ p : ℝ) : ℂ) * (φ z * D z)) := by
    refine SmallError.of_product (s := 2) (B := |B|) hT hT1 (by omega) cφ ((cont.comp
      (axis_continuous d e)).sub (cont.comp (continuous_const.prodMk continuous_snd)))
      (abs_nonneg _) (fun z => ?_) fun z => ?_
    · have h := (rate (EuclideanSpace.single 0 ‖z.1‖) z.2 z.2).1
      rw [radial] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
    · have h := (rate (EuclideanSpace.single 0 ‖z.1‖) z.2 (-z.2)).2
      rw [radial] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B)
        (by positivity)) (by positivity))
  by_cases lead : e = U.q + 1 ∧ w.order + e = d + 2
  · refine (quadratic 2 le_rfl).congr hT fun z _ => ?_
    have power : w.order + e - d = 2 := by omega
    have split : P.gauge e ‖z.1‖ z.2 =
        Real.exp (-(twoHoleKappa (centreCharge M c) (U.q + 1) * ‖z.1‖)) *
          Real.exp (-(centreCharge M U.nucleus * ‖z.2‖)) := by
      rw [gauge, lead.1, ← Real.exp_add, neg_add]
    have cancel : degreeTwoCoeff (2 * d + 3) * ((2 * d + 3 : ℕ) : ℝ) = 1 :=
      inv_mul_cancel₀ (by positivity)
    have cancel' := congrArg (fun t : ℝ => (t : ℂ)) cancel
    simp only [limitTerm, Word.smoothCoeff, leadingCoeff, couplingSource, ite_eq_right smooth,
      ite_eq_left lead, power, φ, D, radialMode_eq, split, Complex.real_smul]
    push_cast at cancel' ⊢
    linear_combination ((‖z.1‖ : ℂ) ^ 2 *
      Complex.exp (-(twoHoleKappa (centreCharge M c) (U.q + 1) * ‖z.1‖)) *
        w.weight d a e i z.2 * Complex.exp (-(centreCharge M U.nucleus * ‖z.2‖)) *
          P.value e i (w.test τ) (0, z.2)) * cancel'
  by_cases low : e ≤ U.q
  · refine (quadratic (w.order + e - d) (by omega)).congr hT fun z hz => ?_
    have axis : P.value e i (w.test τ) (0, z.2) = 0 := P.value_axis e low i _ z.2
      (mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt ((mem_ball_zero_iff.mp hz).trans_le hTr)))
    simp only [limitTerm, Word.smoothCoeff, leadingCoeff, couplingSource, ite_eq_right smooth,
      ite_eq_right lead, φ, D, radialMode_eq, axis, Complex.real_smul, smul_zero]
    push_cast
    ring
  · have high : 4 ≤ w.order + e - d := by omega
    let ψ := fun z : Chart d => φ z * P.value e i (w.test τ) (EuclideanSpace.single 0 ‖z.1‖, z.2)
    have cψ : ContinuousOn ψ (closedBall 0 T) :=
      cφ.mul (cont.comp (axis_continuous d e)).continuousOn
    refine (SmallError.of_product (φ := ψ) (D := fun _ => 1) (s := 0)
      (p := w.order + e - d) (B := 1) hT hT1 high cψ
      continuous_const zero_le_one (fun z => ?_) fun z => ?_).congr hT fun z _ => ?_
    · simp
    · rw [sub_self, norm_zero]
      positivity
    · simp only [limitTerm, Word.smoothCoeff, leadingCoeff, couplingSource, ite_eq_right smooth,
        ite_eq_right lead, φ, ψ, radialMode_eq, Complex.real_smul, smul_zero]
      push_cast
      ring

/-- The function `K` of the leading term. -/
def firstTagLeading (d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (y : Phys) : ℂ :=
  ∑ w : U.Word, ∑ e ∈ Finset.range (U.q + 3), ∑ i : Fin (2 * e + 1), P.leadingCoeff d a τ w e i y

/-- For the norming component of degree `q` and the test `Ξ` the function of the leading term is the
coupling. -/
theorem firstTagLeading_component {y : Phys} (hy : ‖y‖ < ‖U.separation‖) :
    P.firstTagLeading U.q P.component ([], false) y = P.coupling y := by
  have degree (w : U.Word) : ∑ e ∈ Finset.range (U.q + 3), ∑ i : Fin (2 * e + 1),
      P.leadingCoeff U.q P.component ([], false) w e i y =
        ∑ i, P.leadingCoeff U.q P.component ([], false) w (U.q + 1) i y := by
    refine Finset.sum_eq_single (U.q + 1) (fun e _ ne => ?_) fun h => ?_
    · exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ne h.1
    · exact absurd (Finset.mem_range.mpr (by omega)) h
  let first : Fin (U.q + 4) := ⟨0, by omega⟩
  have single (b : Bool) : ∑ s : Σ k : Fin (U.q + 4), Fin (k + 1) → Fin 3,
      ∑ i, P.leadingCoeff U.q P.component ([], false) (b, s) (U.q + 1) i y =
        ∑ j : Fin 3, ∑ i, P.leadingCoeff U.q P.component ([], false)
          (b, ⟨first, fun _ => j⟩) (U.q + 1) i y := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single first]
    · exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun ι => by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ι = fun _ => ι 0 := funext fun t => congrArg ι (Subsingleton.elim _ _)
        exact congrArg (fun ι : Fin 1 → Fin 3 => P.leadingCoeff U.q P.component ([], false)
          (b, ⟨first, ι⟩) (U.q + 1) i y) this
    · intro k hk
      refine Finset.sum_eq_zero fun ι _ => Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ?_
      have : (k : ℕ) + 1 + (U.q + 1) = U.q + 2 := h.2
      exact hk (Fin.ext (show (k : ℕ) = 0 by omega))
  have term (b : Bool) (j : Fin 3) :
      ∑ i, P.leadingCoeff U.q P.component ([], false) (b, ⟨first, fun _ => j⟩) (U.q + 1) i y =
        ((Word.limit (U := U) (b, ⟨first, fun _ => j⟩) y : ℝ) : ℂ) *
          P.projectedTrace (Word.test (U := U) (b, ⟨first, fun _ => j⟩) ([], false)) j y := by
    rw [projectedTrace, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have order : Word.order (U := U) (b, ⟨first, fun _ => j⟩) + (U.q + 1) = U.q + 2 := by
      change 0 + 1 + (U.q + 1) = _
      omega
    have coupling : harmonicMonomialCoupling U.q P.component
        (Word.directions (U := U) (b, ⟨first, fun _ => j⟩)) (U.q + 1) i =
          (2 * (U.q : ℝ) + 3)⁻¹ * harmonicGradCoeff U.q i P.component j :=
      harmonicMonomialCoupling_one_eq_gradCoeff U.q P.component i j
    have factorial : (Nat.factorial (Word.order (U := U) (b, ⟨first, fun _ => j⟩)) : ℝ) = 1 := by
      exact_mod_cast Nat.factorial_one
    have cancel : (2 * (U.q : ℂ) + 3) * (2 * (U.q : ℂ) + 3)⁻¹ = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast (by positivity : (2 * (U.q : ℝ) + 3) ≠ 0))
    rw [leadingCoeff, ite_eq_left ⟨rfl, order⟩, Word.weight, coupling, factorial]
    simp only [Complex.real_smul, neg_mul]
    push_cast
    linear_combination ((Word.limit (U := U) (b, ⟨first, fun _ => j⟩) y : ℂ) *
      harmonicGradCoeff U.q i P.component j *
        (Complex.exp (-(centreCharge M U.nucleus * ‖y‖)) * P.value (U.q + 1) i
          (Word.test (U := U) (b, ⟨first, fun _ => j⟩) ([], false)) (0, y))) * cancel
  rw [firstTagLeading, Finset.sum_congr rfl fun w _ => degree w, Fintype.sum_prod_type,
    Fintype.sum_bool, single, single, ← Finset.sum_add_distrib, coupling]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term, term]
  refine congrArg₂ (· + ·) (congrArg (fun t : ℝ => (t : ℂ) * _) (U.pairLimit_one j hy)) ?_
  exact (congrArg (· * _) Complex.ofReal_one).trans (one_mul _)

end RetainedChart
end ThermalCrystals.Ground.RetainedSequence

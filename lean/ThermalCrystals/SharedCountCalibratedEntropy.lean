import ThermalCrystals.SharedCountCalibratedSelf
import ThermalCrystals.SharedCountEigenEntropy
import ThermalCrystals.SharedCountMeasuredEntropy
import ThermalCrystals.GibbsPreparedVariational

/-!
# The entropy loss of the calibrated trial

This file reduces `CalibratedEntropyLoss` to one named chart hypothesis on the
actual window objects and proves every entropy inequality of the reduction.

## Subadditivity without an external input

The upper bound on the postselected entropy needs subadditivity of the von
Neumann entropy across the inside/exterior split (Araki–Lieb). Its proof is
Klein's inequality against a product reference state, and in a fixed
orthonormal basis Klein's inequality is classical: it is the diagonal Gibbs
inequality `compressed_reference_entropy` (`log x ≤ x - 1`, termwise), applied
to the doubly substochastic overlap matrix `|⟨v_j, u_k⟩|²`. So no
`Prop`-structure for Araki–Lieb is introduced. The abstract statements are

* `fiber_tsum`: regrouping an extended sum along the fibres of a label map;
* `exterior_entropy_le_prepared_fiber`: the separable trial has at least the
  entropy of its exterior marginal (E1; with the sector-structured basis indexed by
  any type with an exterior label);
* `entropy_le_exterior_add_inside`: Klein with reference weights
  `g k · b (ext k)`, normalized on every exterior fibre (E2). The exterior
  label determines the inside particle number and spin, so the number and spin
  entropy of the inside region is already inside `S(b)`; the separate sector
  bound `physical_gate_sector_entropy` is not needed.

## The physical reduction

* `CalibratedProductChart w z`: the chart data on the actual window: a product
  Hilbert basis of `SpaceSpinL2` with exterior label, the common exterior
  marginal `b` of the trial and of the postselected state, the inside kinetic
  levels, the inside particle count, and the partition bound `z` per inside
  particle.
* `entropyAt_of_chart`: `EntropyAt` for the calibrated trial from a chart and
  the finiteness of the trial energy, with `cS = 2 A log z / β`.
* E3: `trial_entropy_le_energy`: the trial entropy is at most the trial energy
  (the canonical variational bound `GibbsCell.prepared_variational`). So the
  finiteness clause `spectralEntropy tr.q ≠ ⊤` follows from `tr.energy ≠ ⊤`,
  the first conjunct of the readout; `CalibratedEnergyReadout.energy_finite`.
* `calibrated_entropy_loss_of_chart` and
  `gibbs_count_exp_moment_of_calibrated_chart`.
-/

noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.PhysicalBoundary

/-! ### Abstract spectral entropy inequalities -/

/-- Regrouping an extended nonnegative sum along the fibres of a map. -/
theorem fiber_tsum {κ X : Type*} (π : κ → X) (f : κ → ℝ≥0∞) :
    (∑' x, ∑' k : {k // π k = x}, f k) = ∑' k, f k := by
  rw [← tsum_sigma' (fun p : Σ x, {k // π k = x} => f p.2.1)]
  exact (Equiv.sigmaFiberEquiv π).tsum_eq f

/-- Parseval for a unit vector in a Hilbert basis, as an extended sum. -/
theorem unit_parseval {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : HilbertBasis κ ℂ H) (v : H) (hv : ‖v‖ = 1) :
    (∑' k, ENNReal.ofReal (‖inner ℂ v (u k)‖^2)) = 1 := by
  have h := Complex.reCLM.hasSum (u.hasSum_inner_mul_inner v v)
  have h₁ : HasSum (fun k => ‖inner ℂ v (u k)‖^2) 1 := by
    convert h using 1
    · funext k
      simp only [Complex.reCLM_apply]
      rw [← inner_conj_symm (𝕜:=ℂ) (u k) v, Complex.mul_conj]
      simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    · simp [inner_self_eq_norm_sq_to_K, hv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h₁.summable, h₁.tsum_eq]
  simp

/-- **Separable trial versus its exterior marginal, fibred form.** A positive
operator with eigenvalues `m q_i` (`m > 0`), dominated by `m` times the
identity on the inside factor tensored with the diagonal exterior weights
`b ∘ ext` in some Hilbert basis, has at least the entropy of its exterior
marginal `b`, as soon as `b` is that marginal. -/
theorem exterior_entropy_le_prepared_fiber {H I κ X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : H →L[ℂ] H) (pos : Q.IsPositive) (e : HilbertBasis I ℂ H) {m : ℝ} (hm : 0 < m)
    (q : I → ℝ) (hq : ∀ i, 0≤q i ∧ q i≤1) (eigen : ∀ i, Q (e i) = ((m*q i:ℝ):ℂ) • e i)
    (u : HilbertBasis κ ℂ H) (ext : κ → X) (b : X → ℝ) (hb : ∀ j, 0≤b j ∧ b j≤1)
    (dom : ∀ (F : Finset κ) (c : κ → ℂ),
      (inner ℂ (∑ k ∈ F, c k • u k) (Q (∑ k ∈ F, c k • u k))).re ≤ m * ∑ k ∈ F, b (ext k) * ‖c k‖^2)
    (marginal : ∀ j, (∑' i, ∑' k : {k // ext k = j}, ENNReal.ofReal (q i*‖inner ℂ (e i) (u k)‖^2)) =
      ENNReal.ofReal (b j)) :
    ∑' j, ENNReal.ofReal (Real.negMulLog (b j)) ≤ ∑' i, ENNReal.ofReal (Real.negMulLog (q i)) := by
  let P := fun i k => ‖inner ℂ (e i) (u k)‖^2
  let L := fun j => -Real.log (b j)
  let W := fun i (k : κ) => ENNReal.ofReal (q i*P i k) * ENNReal.ofReal (L (ext k))
  have np i k : 0≤P i k := sq_nonneg _
  have nl j : 0≤L j := neg_nonneg.mpr (Real.log_nonpos (hb j).1 (hb j).2)
  have row (i) : (∑' k, W i k) ≤ ENNReal.ofReal (Real.negMulLog (q i)) := by
    by_cases zero : q i=0
    · simp [W,zero]
    have hp := (hq i).1.lt_of_ne' zero
    have test (F : Finset κ) (c : κ → ℂ) :
        q i*‖inner ℂ (e i) (∑ j ∈ F, c j • u j)‖^2 ≤ ∑ j ∈ F, b (ext j) * ‖c j‖^2 := by
      have h1 := positive_eigenvector_form_le Q pos (e i) (e.orthonormal.norm_eq_one i) (eigen i)
        (∑ j ∈ F, c j • u j)
      have h2 := h1.trans (dom F c)
      have h3 : m * (q i*‖inner ℂ (e i) (∑ j ∈ F, c j • u j)‖^2) ≤ m * ∑ j ∈ F, b (ext j) * ‖c j‖^2 := by
        linarith
      exact le_of_mul_le_mul_left h3 hm
    obtain ⟨summable,le⟩ := eigenvector_exterior_surprisal u (e i) (e.orthonormal.norm_eq_one i) hp
      (fun k => b (ext k)) (fun k => hb (ext k)) test
    have point (k) : W i k = ENNReal.ofReal (q i) * ENNReal.ofReal (P i k*L (ext k)) := by
      simp [W,ENNReal.ofReal_mul (hq i).1,ENNReal.ofReal_mul (np i k),mul_assoc]
    simp_rw [point]
    rw [ENNReal.tsum_mul_left,←ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (np i k) (nl (ext k))) summable,
      ←ENNReal.ofReal_mul (hq i).1]
    apply ENNReal.ofReal_le_ofReal
    simpa [P,L,Real.negMulLog_def,mul_neg] using (mul_le_mul_of_nonneg_left le (hq i).1)
  have balance j : ENNReal.ofReal (Real.negMulLog (b j)) = ∑' i, ∑' k : {k // ext k = j}, W i k := by
    have e1 : ∀ i, (∑' k : {k // ext k = j}, W i k) =
        (∑' k : {k // ext k = j}, ENNReal.ofReal (q i * P i k)) * ENNReal.ofReal (L j) := by
      intro i
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro k
      simp only [W, k.2]
    simp_rw [e1, ENNReal.tsum_mul_right]
    rw [show (∑' i, ∑' k : {k // ext k = j}, ENNReal.ofReal (q i * P i k)) = ENNReal.ofReal (b j) from marginal j,
      ←ENNReal.ofReal_mul (hb j).1]
    simp [L,Real.negMulLog_def]
  calc
    _ = ∑' j, ∑' i, ∑' k : {k // ext k = j}, W i k := tsum_congr balance
    _ = ∑' i, ∑' j, ∑' k : {k // ext k = j}, W i k := tsum_comm
    _ = ∑' i, ∑' k, W i k := tsum_congr fun i => fiber_tsum ext (W i)
    _ ≤ _ := tsum_le_tsum row

/-- **Klein's inequality against a product reference (classical subadditivity).**
Let `(v, s)` be a normalized spectrum and `u` any Hilbert basis with an
exterior label `ext`. Let `b` be the exterior marginal of `s` in `u` and `g`
positive inside weights of total at most one on every exterior fibre. Then
`S(s) ≤ S(b) + Σ_k ⟨u_k, ρ u_k⟩ (-log g_k)`. -/
theorem entropy_le_exterior_add_inside {H J κ X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : HilbertBasis J ℂ H) (s : J → ℝ) (hs : ∀ j, s j ∈ Icc (0:ℝ) 1)
    (mass : (∑' j, ENNReal.ofReal (s j)) = 1)
    (u : HilbertBasis κ ℂ H) (ext : κ → X) (b : X → ℝ) (hb : ∀ x, b x ∈ Icc (0:ℝ) 1)
    (g : κ → ℝ) (hg : ∀ k, 0 < g k ∧ g k ≤ 1)
    (fiber : ∀ x, (∑' k : {k // ext k = x}, ENNReal.ofReal (g k)) ≤ 1)
    (marginal : ∀ x, (∑' k : {k // ext k = x}, ∑' j, ENNReal.ofReal (s j * ‖inner ℂ (v j) (u k)‖^2)) =
      ENNReal.ofReal (b x)) :
    (∑' j, ENNReal.ofReal (Real.negMulLog (s j))) ≤
      (∑' x, ENNReal.ofReal (Real.negMulLog (b x))) +
        ∑' k, (∑' j, ENNReal.ofReal (s j * ‖inner ℂ (v j) (u k)‖^2)) * ENNReal.ofReal (-Real.log (g k)) := by
  let A := fun j k => ENNReal.ofReal (‖inner ℂ (v j) (u k)‖^2)
  let w := fun k => g k * b (ext k)
  let D := fun k => ∑' j, ENNReal.ofReal (s j * ‖inner ℂ (v j) (u k)‖^2)
  have hw k : w k ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hg k).1.le (hb _).1, (mul_le_mul (hg k).2 (hb _).2 (hb _).1 zero_le_one).trans_eq (one_mul 1)⟩
  have row j (_ : 0 < s j) : ∑' k, A j k = 1 := unit_parseval u (v j) (v.orthonormal.norm_eq_one j)
  have col k : ∑' j, A j k = 1 := by
    rw [← unit_parseval v (u k) (u.orthonormal.norm_eq_one k)]
    apply tsum_congr; intro j; simp only [A]; rw [norm_inner_symm]
  have split j k : ENNReal.ofReal (s j * ‖inner ℂ (v j) (u k)‖^2) = ENNReal.ofReal (s j) * A j k :=
    ENNReal.ofReal_mul (hs j).1
  have hD k : D k = ∑' j, ENNReal.ofReal (s j) * A j k := tsum_congr fun j => split j k
  -- the total diagonal mass is one
  have total : (∑' k, D k) = 1 := by
    simp_rw [hD]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    rw [← mass]
    apply tsum_congr
    intro j
    by_cases h : 0 < s j
    · rw [row j h, mul_one]
    · have z : s j = 0 := le_antisymm (not_lt.mp h) (hs j).1
      simp [z]
  have bsum : (∑' x, ENNReal.ofReal (b x)) = 1 := by
    rw [← total, ← fiber_tsum ext D]
    exact tsum_congr fun x => (marginal x).symm
  have capacity : (∑' k, (∑' j, A j k) * ENNReal.ofReal (w k)) ≤ 1 := by
    simp_rw [col, one_mul]
    have e1 : ∀ k, ENNReal.ofReal (w k) = ENNReal.ofReal (g k) * ENNReal.ofReal (b (ext k)) := fun k =>
      ENNReal.ofReal_mul (hg k).1.le
    simp_rw [e1]
    rw [← fiber_tsum ext, ← bsum]
    apply tsum_le_tsum
    intro x
    beta_reduce
    have e2 : (∑' k : {k // ext k = x}, ENNReal.ofReal (g k) * ENNReal.ofReal (b (ext k))) =
        (∑' k : {k // ext k = x}, ENNReal.ofReal (g k)) * ENNReal.ofReal (b x) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun k => by rw [k.2]
    rw [e2]
    calc _ ≤ 1 * ENNReal.ofReal (b x) := by gcongr; exact fiber x
      _ = _ := one_mul _
  have ker : ∀ j k, w k = 0 → s j = 0 ∨ A j k = 0 := by
    intro j k hk
    have hb0 : b (ext k) = 0 := by
      rcases mul_eq_zero.mp hk with h | h
      · exact absurd h (hg k).1.ne'
      · exact h
    have m0 := marginal (ext k)
    rw [hb0, ENNReal.ofReal_zero] at m0
    have hk0 : D k = 0 := (tsum_eq_zero_iff.mp m0) ⟨k, rfl⟩
    have hj := (tsum_eq_zero_iff.mp hk0) j
    rw [ENNReal.ofReal_eq_zero] at hj
    have hp : s j * ‖inner ℂ (v j) (u k)‖^2 = 0 :=
      le_antisymm hj (mul_nonneg (hs j).1 (sq_nonneg _))
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl h
    · right; simp only [A, h, ENNReal.ofReal_zero]
  have klein := compressed_reference_entropy s w A hs hw mass row capacity ker
  refine klein.trans ?_
  have cost k : ENNReal.ofReal (-Real.log (w k)) ≤
      ENNReal.ofReal (-Real.log (g k)) + ENNReal.ofReal (-Real.log (b (ext k))) := by
    have hg0 : 0 ≤ -Real.log (g k) := neg_nonneg.mpr (Real.log_nonpos (hg k).1.le (hg k).2)
    have hb0 : 0 ≤ -Real.log (b (ext k)) := neg_nonneg.mpr (Real.log_nonpos (hb _).1 (hb _).2)
    rw [← ENNReal.ofReal_add hg0 hb0]
    apply ENNReal.ofReal_le_ofReal
    by_cases hb : b (ext k) = 0
    · simp only [w, hb, mul_zero, Real.log_zero, neg_zero]; linarith
    · simp only [w]
      rw [Real.log_mul (hg k).1.ne' hb]; linarith
  have step : (∑' k, ∑' j, A j k * (ENNReal.ofReal (s j) * ENNReal.ofReal (-Real.log (w k)))) ≤
      ∑' k, (D k * ENNReal.ofReal (-Real.log (g k)) + D k * ENNReal.ofReal (-Real.log (b (ext k)))) := by
    apply tsum_le_tsum
    intro k
    beta_reduce
    rw [← mul_add, hD, ← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro j
    beta_reduce
    rw [mul_comm (ENNReal.ofReal (s j)) (A j k), mul_assoc]
    gcongr
    exact cost k
  refine step.trans ?_
  rw [ENNReal.tsum_add, add_comm]
  gcongr
  rw [← fiber_tsum ext]
  apply le_of_eq
  apply tsum_congr
  intro x
  have e3 : (∑' k : {k // ext k = x}, D k * ENNReal.ofReal (-Real.log (b (ext k)))) =
      (∑' k : {k // ext k = x}, D k) * ENNReal.ofReal (-Real.log (b x)) := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun k => by rw [k.2]
  rw [e3, marginal x, ← ENNReal.ofReal_mul (hb x).1]
  simp [Real.negMulLog_def]

/-- The diagonal of a positive operator in any vector, from a spectral
decomposition in a Hilbert basis. -/
theorem spectral_diag_hasSum {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (pos : T.IsPositive) (v : HilbertBasis J ℂ H) (s : J → ℝ)
    (eigen : ∀ j, T (v j) = (s j:ℂ) • v j) (x : H) :
    HasSum (fun j => s j * ‖inner ℂ (v j) x‖^2) (inner ℂ x (T x)).re := by
  have h := Complex.reCLM.hasSum (v.hasSum_inner_mul_inner x (T x))
  convert h using 1
  swap
  · rfl
  funext j
  have sym : inner ℂ (v j) (T x) = (s j:ℂ) * inner ℂ (v j) x := by
    have h1 : inner ℂ (T (v j)) x = inner ℂ (v j) (T x) := pos.isSymmetric (v j) x
    rw [← h1, eigen, inner_smul_left, Complex.conj_ofReal]
  simp only [Complex.reCLM_apply, sym]
  rw [← inner_conj_symm (𝕜:=ℂ) (v j) x, mul_left_comm, Complex.mul_conj, Complex.norm_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The diagonal of a normalized spectrum in any Hilbert basis has total mass one. -/
theorem spectral_diag_total {H J κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : HilbertBasis J ℂ H) (s : J → ℝ) (hs : ∀ j, 0 ≤ s j)
    (mass : (∑' j, ENNReal.ofReal (s j)) = 1) (u : HilbertBasis κ ℂ H) :
    (∑' k, ∑' j, ENNReal.ofReal (s j * ‖inner ℂ (v j) (u k)‖^2)) = 1 := by
  simp_rw [ENNReal.ofReal_mul (hs _)]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, unit_parseval u _ (v.orthonormal.norm_eq_one _), mul_one]
  exact mass

/-! ### The calibrated trial -/

variable {Λ : Lattice}

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)

theorem op_positive : w.op.IsPositive := w.trace.positive

/-- The eigenvalue equation of the trial spectrum. -/
theorem trial_eigen (i : w.trial.ι) :
    w.op (w.trial.e i) = ((((w.D.B.radialGateLaw w.D.gate) univ).toReal * w.trial.q i : ℝ):ℂ) • w.trial.e i :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))).2.2.1 i

/-- **E3: the trial entropy is at most the trial energy.** This is the
canonical variational bound in the actual Gibbs eigenbasis. So finite trial
energy, the first clause of the readout, gives finite trial entropy. -/
theorem trial_entropy_le_energy : spectralEntropy w.trial.q ≤ w.trial.energy :=
  w.D.B.prepared_variational w.trial.e w.trial.q w.trial.range w.trial.mass w.trial.sector

end CalibratedWindow

theorem CountWindow.insideKinetic_nonneg {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W) :
    0 ≤ D.insideKinetic :=
  tsum_nonneg fun n => mul_nonneg (canonicalGibbs_pos _ n).le (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun x =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)))

/-- **The product chart of a calibrated window.**

A Hilbert basis `u` of the labelled `N`-electron space, adapted to the split
of the electrons between the inside region `radialCoreBall S z t` and its
complement: each basis vector is an (antisymmetrized) product of an inside
state and an exterior state, `ext k` labels the exterior factor (it fixes the
exterior particle number and spin, hence the inside ones), `count k` is the
inside particle number and `level k` the inside kinetic level
`½ Σ |k_i|²` of the inside factor.

* E1 (`dom`, `trialMarginal`): the trial operator is dominated by `p` times
  the identity on the inside factor tensored with its exterior marginal `b`,
  which is diagonal in `u`. This holds because each prepared ket is a
  normalized inside determinant times the exterior column of the gated ket.
* E2 (`postMarginal`): the postselected state has the same exterior marginal.
  The trial keeps the exterior column of every gated level and the gate
  support lies in the accepted lists (`w.lists`).
* E2 (`partition`): on every exterior fibre the inside Gibbs weights
  `exp(-(β/2) level)` sum to at most `z^count`. For an inside basis of
  products of Neumann eigenfunctions of the inside ball (with spin) this is
  `Z_n ≤ z₁^n`, with `z₁` the one-particle Neumann heat trace at time `β/4`
  (times two for spin), which depends only on `β` and the ball radius.
* E2 (`kinetic`): the inside kinetic level of the postselected state is at
  most its inside kinetic energy per accepted mass (Parseval for the
  gradient; the gated ket vanishes on the collar shell).
* E2 (`cap`): the postselected state has no weight on more than `2AK` inside
  electrons (first clause of `w.lists`). -/
structure CalibratedProductChart {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (z : ℝ) where
  κ : Type
  X : Type
  u : HilbertBasis κ ℂ (SpaceSpinL2 w.D.S w.D.N)
  ext : κ → X
  b : X → ℝ
  b_range : ∀ x, b x ∈ Icc (0:ℝ) 1
  count : κ → ℕ
  level : κ → ℝ
  level_nonneg : ∀ k, 0 ≤ level k
  dom : ∀ (F : Finset κ) (c : κ → ℂ),
    (inner ℂ (∑ k ∈ F, c k • u k) (w.op (∑ k ∈ F, c k • u k))).re ≤
      w.D.p * ∑ k ∈ F, b (ext k) * ‖c k‖^2
  trialMarginal : ∀ x, (∑' i, ∑' k : {k // ext k = x},
    ENNReal.ofReal (w.trial.q i * ‖inner ℂ (w.trial.e i) (u k)‖^2)) = ENNReal.ofReal (b x)
  postMarginal : ∀ x, (∑' k : {k // ext k = x},
    ENNReal.ofReal (inner ℂ (u k) (w.D.T (u k))).re) = ENNReal.ofReal (b x)
  partition : ∀ x, (∑' k : {k // ext k = x},
    ENNReal.ofReal (Real.exp (-(β/2) * level k) / z^(count k))) ≤ 1
  kinetic : (∑' k, ENNReal.ofReal ((inner ℂ (u k) (w.D.T (u k))).re * level k)) ≤
    ENNReal.ofReal (w.D.insideKinetic / w.D.p)
  cap : ∀ k, (inner ℂ (u k) (w.D.T (u k))).re ≠ 0 → (count k : ℝ) < 2 * (w.D.A * w.D.K)

/-- **The entropy loss of the calibrated trial from a product chart.** With
finite trial energy, the chart gives `EntropyAt` with `cS = 2 A log z / β`:
`S(s) ≤ S(b) + β/(2p) insideKinetic + 2AK log z` (Klein against the product
reference, E2) and `S(b) ≤ S(q)` (E1). -/
theorem entropyAt_of_chart {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) {z : ℝ} (hz : 1 ≤ z) (c : CalibratedProductChart w z)
    (fin : (w.D.B.radialGateLaw w.D.gate) univ ≠ 0 → w.trial.energy ≠ ⊤) :
    EntropyAt w.D w.trial (2 * w.D.A * Real.log z / β) := by
  intro hp κ' v s hs one
  have hβ : 0 < β := w.D.B.temperature ▸ w.D.B.levels.beta_pos
  have pe : ((w.D.B.radialGateLaw w.D.gate) univ).toReal = w.D.p :=
    w.D.B.gateMass_eq _ w.D.gate.continuous.measurable
  have ppos : 0 < w.D.p := pe ▸ w.mass_pos
  -- E3
  have fQ : spectralEntropy w.trial.q ≠ ⊤ := ne_top_of_le_ne_top (fin hp) w.trial_entropy_le_energy
  -- E1
  have extB : (∑' x, ENNReal.ofReal (Real.negMulLog (c.b x))) ≤ spectralEntropy w.trial.q :=
    exterior_entropy_le_prepared_fiber w.op w.op_positive w.trial.e ppos w.trial.q
      (fun i => ⟨(w.trial.range i).1, (w.trial.range i).2⟩) (fun i => by rw [w.trial_eigen, pe])
      c.u c.ext c.b (fun j => c.b_range j) c.dom c.trialMarginal
  -- the diagonal of the postselected state
  have Tpos := (w.D.B.radialSelectedOperator_data w.D.gate w.D.gate.continuous.measurable w.D.gate_le hp).2.1
  let Tkk := fun k => (inner ℂ (c.u k) (w.D.T (c.u k))).re
  have diag k : HasSum (fun j => s j * ‖inner ℂ (v j) (c.u k)‖^2) (Tkk k) :=
    spectral_diag_hasSum w.D.T Tpos v s (fun j => (hs j).2) (c.u k)
  have nn k j : 0 ≤ s j * ‖inner ℂ (v j) (c.u k)‖^2 := mul_nonneg (hs j).1 (sq_nonneg _)
  have diagE k : (∑' j, ENNReal.ofReal (s j * ‖inner ℂ (v j) (c.u k)‖^2)) = ENNReal.ofReal (Tkk k) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (nn k) (diag k).summable, (diag k).tsum_eq]
  have Tkk0 k : 0 ≤ Tkk k := (diag k).nonneg (nn k)
  have Tsum : (∑' k, ENNReal.ofReal (Tkk k)) = 1 := by
    rw [← spectral_diag_total v s (fun j => (hs j).1) one c.u]
    exact tsum_congr fun k => (diagE k).symm
  have s1 j : s j ∈ Icc (0:ℝ) 1 := by
    refine ⟨(hs j).1, ?_⟩
    have h := le_tsum (f := fun j => ENNReal.ofReal (s j)) j
    rw [one] at h
    exact ENNReal.ofReal_le_one.mp h
  -- the inside reference weights
  let g := fun k => Real.exp (-(β/2) * c.level k) / z^(c.count k)
  have z0 : 0 < z := by linarith
  have hg k : 0 < g k ∧ g k ≤ 1 := by
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    calc Real.exp (-(β/2) * c.level k) ≤ 1 := Real.exp_le_one_iff.mpr (by
            have := c.level_nonneg k; nlinarith)
      _ ≤ z^(c.count k) := one_le_pow₀ hz
  have klein := entropy_le_exterior_add_inside v s s1 one c.u c.ext c.b c.b_range g hg c.partition
    (fun x => by simp_rw [diagE]; exact c.postMarginal x)
  simp_rw [diagE] at klein
  -- the inside surprisal
  have logz : 0 ≤ Real.log z := Real.log_nonneg hz
  have logg k : -Real.log (g k) = β/2 * c.level k + c.count k * Real.log z := by
    simp only [g]
    rw [Real.log_div (Real.exp_pos _).ne' (pow_pos z0 _).ne', Real.log_exp, Real.log_pow]
    ring
  set a1 := β/2 * (w.D.insideKinetic / w.D.p)
  set a2 := 2 * (w.D.A * w.D.K) * Real.log z
  have a10 : 0 ≤ a1 := by
    have := w.D.insideKinetic_nonneg; positivity
  have hA := w.D.hA
  have hK := w.D.hK
  have a20 : 0 ≤ a2 := by
    have : 0 ≤ w.D.A * w.D.K := by nlinarith
    positivity
  have term k : ENNReal.ofReal (Tkk k) * ENNReal.ofReal (-Real.log (g k)) ≤
      ENNReal.ofReal (β/2) * ENNReal.ofReal (Tkk k * c.level k) + ENNReal.ofReal (Tkk k) * ENNReal.ofReal a2 := by
    have l0 := c.level_nonneg k
    have b2 : 0 ≤ β/2 := by positivity
    rw [← ENNReal.ofReal_mul (Tkk0 k), ← ENNReal.ofReal_mul (p := β/2) (q := Tkk k * c.level k) b2,
      ← ENNReal.ofReal_mul (p := Tkk k) (q := a2) (Tkk0 k),
      ← ENNReal.ofReal_add (mul_nonneg b2 (mul_nonneg (Tkk0 k) l0)) (mul_nonneg (Tkk0 k) a20)]
    apply ENNReal.ofReal_le_ofReal
    rw [logg]
    have cnt : Tkk k * c.count k ≤ Tkk k * (2 * (w.D.A * w.D.K)) := by
      by_cases h0 : Tkk k = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (c.cap k h0).le (Tkk0 k)
    have := mul_le_mul_of_nonneg_right cnt logz
    simp only [a2]
    nlinarith
  have inside : (∑' k, ENNReal.ofReal (Tkk k) * ENNReal.ofReal (-Real.log (g k))) ≤
      ENNReal.ofReal a1 + ENNReal.ofReal a2 := by
    refine (tsum_le_tsum term).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, Tsum, one_mul]
    gcongr
    calc ENNReal.ofReal (β/2) * (∑' k, ENNReal.ofReal (Tkk k * c.level k))
        ≤ ENNReal.ofReal (β/2) * ENNReal.ofReal (w.D.insideKinetic / w.D.p) := by
          gcongr; exact c.kinetic
      _ = ENNReal.ofReal a1 := (ENNReal.ofReal_mul (by positivity)).symm
  have total : spectralEntropy s ≤ ENNReal.ofReal ((spectralEntropy w.trial.q).toReal + (a1 + a2)) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal fQ,
      ENNReal.ofReal_add a10 a20]
    calc spectralEntropy s ≤ _ := klein
      _ ≤ spectralEntropy w.trial.q + (ENNReal.ofReal a1 + ENNReal.ofReal a2) := add_le_add extB inside
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top total, fQ, ?_⟩
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) total).trans (le_of_eq ?_)
  simp only [a1, a2]
  field_simp

section Estimates
variable {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ)

/-- **Product chart of every calibrated window (open).** Every calibrated
window carries a `CalibratedProductChart` whose partition constant per inside
particle is `max 1 (Z A r)`, with `Z` fixed before the window. -/
def CalibratedEntropyChart (Z : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, Nonempty (CalibratedProductChart w (max 1 (Z w.D.A w.D.r)))

/-- Finite trial energy at every calibrated window of positive accepted mass:
the first clause of `EnergyReadoutAt`. -/
def CalibratedTrialEnergyFinite : Prop :=
  ∀ w : CalibratedWindow d M β, (w.D.B.radialGateLaw w.D.gate) univ ≠ 0 → w.trial.energy ≠ ⊤

variable {d M β}

theorem CalibratedEnergyReadout.energy_finite {CE : ℝ → ℝ → ℝ} (h : CalibratedEnergyReadout d M β CE) :
    CalibratedTrialEnergyFinite d M β :=
  fun w hp => (h w hp).1

variable (d M β)

/-- **`CalibratedEntropyLoss` from the product chart.** Given finite trial
energy (the readout's finiteness clause) and the product chart, the entropy
loss holds with `CS A r = 2 A log (max 1 (Z A r)) / β`. -/
theorem calibrated_entropy_loss_of_chart (Z : ℝ → ℝ → ℝ) (fin : CalibratedTrialEnergyFinite d M β)
    (chart : CalibratedEntropyChart d M β Z) :
    CalibratedEntropyLoss d M β (fun A r => 2 * A * Real.log (max 1 (Z A r)) / β) :=
  fun w => entropyAt_of_chart w (le_max_left _ _) (chart w).some (fin w)

end Estimates

/-- **Uniform exponential local count moment from the readout, Hardy and the
product chart.** The entropy loss is replaced by the product chart; its
finiteness clause is taken from the readout. -/
theorem gibbs_count_exp_moment_of_calibrated_chart (Λ : Lattice) :
    ∃ W ≥ (8:ℝ), ∃ d : CalibratedData W,
      ∀ (M : NeutralMotif Λ) (β : ℝ), 0 < β → ∀ (CE CH Z : ℝ → ℝ → ℝ),
      CalibratedEnergyReadout d M β CE → CalibratedHardyLoss d M β CH →
      CalibratedEntropyChart d M β Z →
      ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ),
        ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys),
          let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
          (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
          (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
            D / (1 - Real.exp (-c / 2)) := by
  obtain ⟨W, hW, d, main⟩ := gibbs_count_exp_moment_of_calibrated_three Λ
  exact ⟨W, hW, d, fun M β hβ CE CH Z readout hardy chart =>
    main M β hβ CE CH _ readout hardy
      (calibrated_entropy_loss_of_chart d M β Z readout.energy_finite chart)⟩

end ThermalCrystals.PhysicalBoundary

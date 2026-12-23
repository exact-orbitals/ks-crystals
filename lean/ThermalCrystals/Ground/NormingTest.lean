module

public import ThermalCrystals.Ground.AveragedResolvents
public import ThermalCrystals.Ground.NormingColumnExponential
public import ThermalCrystals.Ground.NormingLowerPairing
public import ThermalCrystals.Ground.NormingTestCutoff

/-! # The norming test

Let `w` be a column whose masked part `J_{32δ} w` has norm at least `ε` and is bounded in the form
space `Q` together with its product with the weights. `exists_norming_test` gives `x` and `y` in
`Q` with `A x = y`, with bounded form norms, with `Re ⟨x, w⟩ ≥ ε² / 2`, and supported where every
spectator is at distance at least `16δ` from both sites and the two weights are bounded. The
bounds are chosen before the cell.

The test starts from the seed `v = χ J_{32δ} w`, where `χ` cuts off large weights. It is averaged
with `exists_averaged_resolvent`; the exponential weight is built from a barrier `φ` which is zero
on the support of `v` and constant on the complement of the target set.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

/-! ## Restriction to a set of spectator configurations -/

section Restriction
variable {S : Lattice} {n : ℕ}

/-- Multiplication by the indicator of `B`. -/
def columnRestriction (B : Set (TwoColumnIndex n)) : ColumnSpace' S n →L[ℂ] ColumnSpace' S n :=
  spectatorMul' S n (B.indicator fun _ => (1 : ℝ))

theorem columnRestriction_ae {B : Set (TwoColumnIndex n)} (hB : MeasurableSet B)
    (v : ColumnSpace' S n) :
    columnRestriction B v =ᵐ[twoTagColumnMeasure S n] B.indicator fun p => v p := by
  classical
  have h := spectatorMul'_coe (S := S) (B := 1)
    (measurable_const.indicator hB : Measurable (B.indicator fun _ => (1 : ℝ)))
    (fun p => by by_cases hp : p ∈ B <;> simp [hp]) v
  filter_upwards [h] with p hp
  refine Eq.trans hp ?_
  by_cases hb : p ∈ B <;> simp [hb]

theorem ae_eq_zero_of_columnRestriction {B : Set (TwoColumnIndex n)} (hB : MeasurableSet B)
    {v : ColumnSpace' S n} (h : columnRestriction B v = 0) :
    ∀ᵐ p ∂twoTagColumnMeasure S n, p ∈ B → v p = 0 := by
  have he := columnRestriction_ae hB v
  rw [h] at he
  filter_upwards [he, Lp.coeFn_zero ℂ 2 (twoTagColumnMeasure S n)] with p hp hz hm
  simpa only [Set.indicator_of_mem hm, Pi.zero_apply] using hp.symm.trans hz

theorem norm_columnRestriction_le {B : Set (TwoColumnIndex n)} (hB : MeasurableSet B) (φ : Rep n)
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb : ∀ p ∈ B, b ≤ φ p.2.2.2) (v : ColumnSpace' S n) :
    ‖columnRestriction B v‖ ≤
      Real.exp (-(κ * b)) * ‖twoHoleColumnMult S (normingColumnExponential φ κ) v‖ := by
  classical
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [columnRestriction_ae hB v,
    twoHoleColumnMult_ae (normingColumnExponential φ κ) v] with p hp hw
  rw [hp, hw]
  by_cases hm : p ∈ B
  · rw [Set.indicator_of_mem hm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    change ‖v p‖ ≤ Real.exp (-(κ * b)) * (|Real.exp (κ * φ p.2.2.2)| * ‖v p‖)
    rw [abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    linarith only [mul_le_mul_of_nonneg_left (hb p hm) hκ]
  · rw [Set.indicator_of_notMem hm, norm_zero]
    positivity

end Restriction

namespace GroundCell

/-! ## The exponential weight in the form space -/

/-- The weight `exp (κ φ)` acts on the form space, with localization error at most `κ² / 2`. -/
theorem exists_exponential_weight {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (hN : M.q * l ^ 3 = n + 2)
    (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) {c R : Cell} {δ shift : ℝ}
    (Q : E.NormingExteriorForm hN green c R δ shift) (φ : Rep n)
    (D : FirstDerivatives (Λ.supercell l hl) φ)
    (sym : ∀ (π : Equiv.Perm (Fin n)) q, φ (q ∘ π) = φ q)
    (unit : ∀ q, ∑ i, ∑ j, (D.d i j q) ^ 2 ≤ 1) (κ : ℝ) :
    let W := twoHoleColumnMult (Λ.supercell l hl) (normingColumnExponential φ κ)
    ∃ B : Q.Carrier → Q.Carrier, (∀ z, Q.evaluation (B z) = W (Q.evaluation z)) ∧
      (∀ z y, inner ℂ z (W y) = inner ℂ (W z) y) ∧
      ∀ z, ‖B z‖ ^ 2 ≤ (inner ℂ z (B (B z))).re + κ ^ 2 / 2 * ‖W (Q.evaluation z)‖ ^ 2 := by
  intro W
  let G := normingColumnExponentialDerivatives D κ
  have gsym (π : Equiv.Perm (Fin n)) (q) :
      normingColumnExponential φ κ (q ∘ π) = normingColumnExponential φ κ q := by
    simp only [normingColumnExponential, ContinuousMap.coe_mk, sym]
  have dom (z : Q.Carrier) : TwoHoleFormDomain c R δ (Q.evaluation z) :=
    (Q.mem_domain_iff _).mpr ⟨z, rfl⟩
  choose B inter using fun z : Q.Carrier => (Q.mem_domain_iff _).mp ((dom z).mult G gsym)
  have Wsym : ∀ f h, inner ℂ f (W h) = inner ℂ (W f) h := by
    have h := isSelfAdjoint_spectatorMul' (S := Λ.supercell l hl)
      (g := fun p : TwoColumnIndex n => normingColumnExponential φ κ p.2.2.2)
      ((normingColumnExponential φ κ).continuous.measurable.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      fun p => (normingColumnExponential φ κ).norm_coe_le_norm p.2.2.2
    exact fun f h' => ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h) f h').symm
  refine ⟨B, inter, Wsym, fun z => ?_⟩
  have diag := congrArg Complex.re (Q.represents (B z) (B z))
  rw [show (inner ℂ (B z) (B z)).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) (B z),
    twoHoleShiftedFormPair_self, inter] at diag
  have pair := congrArg Complex.re (Q.represents z (B (B z)))
  simp only [twoHoleShiftedFormPair, Complex.add_re, Complex.re_ofReal_mul, inter] at pair
  rw [Wsym, show (inner ℂ (W (Q.evaluation z)) (W (Q.evaluation z))).re = _ from
    inner_self_eq_norm_sq (𝕜 := ℂ) _] at pair
  have weighted := E.twoHoleRegularForm_weighted hN green (twoHoleSiteCharge M l hl c)
    (twoHoleSiteCharge M l hl R) 0 0 (dom z) G gsym κ (normingColumnExponential_gradient D κ unit)
  change E.twoHoleRegularForm _ _ _ _ _ _ _ _ (W (Q.evaluation z)) ≤
    _ + κ ^ 2 / 2 * ‖W (Q.evaluation z)‖ ^ 2 at weighted
  linarith only [weighted, diag, pair]

/-- The averaged resolvents for a barrier `φ` that vanishes on the support of the seed `v` and is
at least `b` on `B`. -/
theorem exists_averaged_resolvent_of_barrier {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (hN : M.q * l ^ 3 = n + 2)
    (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) {c R : Cell} {δ shift : ℝ}
    (Q : E.NormingExteriorForm hN green c R δ shift) {B : Set (TwoColumnIndex n)}
    (hB : MeasurableSet B) (φ : Rep n) (D : FirstDerivatives (Λ.supercell l hl) φ)
    (sym : ∀ (π : Equiv.Perm (Fin n)) q, φ (q ∘ π) = φ q)
    (unit : ∀ q, ∑ i, ∑ j, (D.d i j q) ^ 2 ≤ 1) {b τ : ℝ} (hτ : 0 < τ)
    (hb : Real.log 6 + 1 ≤ b / τ) (high : ∀ p ∈ B, b ≤ φ p.2.2.2) (v : Q.Carrier)
    (low : ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, Q.evaluation v p ≠ 0 → φ p.2.2.2 = 0) :
    ∃ x y : Q.Carrier, ‖x‖ ≤ ‖v‖ ∧ ‖y‖ ≤ 16 * ‖v‖ / τ ^ 2 ∧
      (∀ θ, inner ℂ x θ = inner ℂ (Q.evaluation y) (Q.evaluation θ)) ∧
      ‖Q.evaluation x - Q.evaluation v‖ ≤ τ * ‖v‖ ∧
      (∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, p ∈ B → Q.evaluation x p = 0) ∧
      ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, p ∈ B → Q.evaluation y p = 0 := by
  obtain ⟨x, y, hx, hy, weak, near, Bx, By⟩ :=
    exists_averaged_resolvent Q.evaluation (columnRestriction B) hτ hb v fun κ hκ => by
      obtain ⟨N, inter, symm, ims⟩ := E.exists_exponential_weight hN green Q φ D sym unit κ
      refine ⟨_, N, inter, symm, ims, ?_, norm_columnRestriction_le hB φ hκ.le high⟩
      apply Lp.ext
      filter_upwards [twoHoleColumnMult_ae (normingColumnExponential φ κ) (Q.evaluation v), low]
        with p hp hs
      rw [hp]
      by_cases hv : Q.evaluation v p = 0
      · simp [hv]
      · simp [normingColumnExponential, hs hv]
  exact ⟨x, y, hx, hy, weak, near, ae_eq_zero_of_columnRestriction hB Bx,
    ae_eq_zero_of_columnRestriction hB By⟩

/-! ## The seed -/

/-- The seed: cutting off large weights in `J_r w` costs at most a quarter of `ε²`. -/
theorem exists_norming_seed {P H ε : ℝ} (hP : 0 ≤ P) (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∃ V ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) (hN : M.q * l ^ 3 = n + 2)
      (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) {c R : Cell}
      {δ shift r : ℝ} (Q : E.NormingExteriorForm hN green c R δ shift) (s m : Rep n)
      (Ds : FirstDerivatives (Λ.supercell l hl) s) (Dm : FirstDerivatives (Λ.supercell l hl) m),
    0 < r → (∀ q, 0 ≤ s q) → (∀ q, 0 ≤ m q) →
    let f := normingPair s m
    let F := normingPairDerivatives Ds Dm
    (∀ (π : Equiv.Perm (Fin n)) k q, f k (q ∘ π) = f k q) →
    (∀ q, (∑ p : Fin n × Fin 3, ∑ k, ((F k).d p.1 p.2 q) ^ 2) ≤ P * f 0 q) →
    ∀ (w : ColumnSpace' (Λ.supercell l hl) n) (z : Q.Carrier),
    let u := twoHoleSmoothMask (Λ.supercell l hl) n c R r w
    let v := twoHoleColumnMult (Λ.supercell l hl) (normingFieldCutoff f K) u
    Q.evaluation z = u → ε ≤ ‖u‖ → ‖z‖ ≤ H →
    ‖twoHoleColumnMult (Λ.supercell l hl) (s + m) u‖ ≤ H →
    ∃ vQ : Q.Carrier, Q.evaluation vQ = v ∧ ‖vQ‖ ≤ V ∧ 3 * ε ^ 2 / 4 ≤ (inner ℂ v w).re ∧
      ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n, v p ≠ 0 →
        twoHoleSymbol c R r n p = 1 ∧ normingJointSquare f p.2.2.2 ≤ 2 * K ^ 2 := by
  let K := max 1 (2 * H / ε)
  have hK : 1 ≤ K := le_max_left ..
  have hk : 0 < K := zero_lt_one.trans_le hK
  have loss : H ^ 2 / K ^ 2 ≤ ε ^ 2 / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hk)).mpr
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * H)
      ((div_le_iff₀ hε).mp (le_max_right 1 (2 * H / ε))) 2
    nlinarith only [hs]
  obtain ⟨A, hA, hcost⟩ := normingFieldCutoff_cost
  let L := A * P
  have hL : 0 ≤ L := mul_nonneg hA hP
  refine ⟨K, hK, Real.sqrt (4 + L) * H, mul_nonneg (Real.sqrt_nonneg _) hH, ?_⟩
  intro Λ M l n hl E hN green c R δ shift r Q s m Ds Dm hr hs hm f F symmetric source w z u v
    hz mass normZ moment
  let g := normingFieldCutoff f K
  have gsym (π : Equiv.Perm (Fin n)) (q : SectorConfig n) : g (q ∘ π) = g q := by
    change upperCountCutoff _ (∑ k, (f k (q ∘ π)) ^ 2) = upperCountCutoff _ (∑ k, (f k q) ^ 2)
    simp only [symmetric]
  have cost (q : SectorConfig n) :
      (∑ i, ∑ j, ((normingFieldDerivatives f F K).d i j q) ^ 2) ≤ L := by
    have h := hcost f F 0 hP hk q (source q)
    rw [Fintype.sum_prod_type] at h
    exact h.trans (div_le_self hL hK)
  obtain ⟨vQ, hvQ, energy⟩ := E.normingExteriorForm_multiplier Q (normingFieldDerivatives f F K)
    (fun q => by
      rw [abs_of_nonneg (normingFieldCutoff_range f K q).1]
      exact (normingFieldCutoff_range f K q).2) gsym cost z
  rw [hz] at hvQ
  have contract := (Q.evaluation.le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  have hnv : ‖vQ‖ ≤ Real.sqrt (4 + L) * ‖z‖ := by
    have hmass := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) contract 2) hL
    have sq : (Real.sqrt (4 + L) * ‖z‖) ^ 2 = (4 + L) * ‖z‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith only [energy, hmass, sq, norm_nonneg vQ,
      mul_nonneg (Real.sqrt_nonneg (4 + L)) (norm_nonneg z)]
  have hb := normingFieldCutoff_detection f hk (twoHoleSmoothRep n c R r)
    (fun q => ⟨twoHoleSmooth_nonneg c R r n (0, 0, 0, q),
      twoHoleSmooth_le_one c R r n (0, 0, 0, q)⟩) w
  dsimp only at hb
  rw [Fin.sum_univ_two] at hb
  change ‖u‖ ^ 2 - (‖twoHoleColumnMult (Λ.supercell l hl) s u‖ ^ 2 +
    ‖twoHoleColumnMult (Λ.supercell l hl) m u‖ ^ 2) / K ^ 2 ≤ (inner ℂ v w).re at hb
  have cap := (normingColumn_joint_moment s m u hs hm).trans
    (pow_le_pow_left₀ (norm_nonneg _) moment 2)
  have hc := (div_le_div_of_nonneg_right cap (sq_nonneg K)).trans loss
  have mass2 := pow_le_pow_left₀ hε.le mass 2
  refine ⟨vQ, hvQ, hnv.trans (mul_le_mul_of_nonneg_left normZ (Real.sqrt_nonneg _)), ?_, ?_⟩
  · linarith only [hb, hc, mass2]
  · filter_upwards [twoHoleColumnMult_ae g u,
      twoHoleSmoothMask_coe (Λ.supercell l hl) n c R r w] with p h1 h2
    change v p = _ at h1
    change u p = _ at h2
    intro nz
    refine ⟨(twoHoleSymbol_mem c R r n p).resolve_left fun hz => nz ?_,
      le_of_not_gt fun h => nz ?_⟩
    · rw [h1, h2, twoHoleSmooth_eq_zero hr hz]; simp
    · have off : g p.2.2.2 = 0 :=
        upperCountCutoff_zero (sq_pos_of_pos hk) (by nlinarith only [h])
      rw [h1, off]; simp

end GroundCell

/-! ## The barrier -/

/-- The barrier `φ = b (1 - J χ)`: zero outside the holes of width `2δ` where the weights are at
most `t`, equal to `b` inside the holes of width `δ` and where the weights are large. Its height
`b` is chosen before the cell. -/
theorem exists_norming_barrier (Λ : Lattice) {a P : ℝ} (ha : 0 < a) (hP : 0 ≤ P) :
    ∃ b > (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (n : ℕ) (X Y : Cell) (f : Fin 2 → Rep n)
      (F : ∀ k, FirstDerivatives (Λ.supercell l hl) (f k)) {t : ℝ}, 3 ≤ t →
    (∀ π : Equiv.Perm (Fin n), ∀ k q, f k (q ∘ π) = f k q) →
    (∀ q, (∑ p : Fin n × Fin 3, ∑ k, ((F k).d p.1 p.2 q) ^ 2) ≤ P * f 0 q) →
    ∃ (φ : Rep n) (D : FirstDerivatives (Λ.supercell l hl) φ),
      (∀ π : Equiv.Perm (Fin n), ∀ q, φ (q ∘ π) = φ q) ∧
      (∀ q, ∑ i, ∑ j, (D.d i j q) ^ 2 ≤ 1) ∧
      (∀ p : TwoColumnIndex n, twoHoleSymbol X Y (2 * (a / l)) n p = 1 →
        normingJointSquare f p.2.2.2 ≤ t ^ 2 → φ p.2.2.2 = 0) ∧
      ∀ p : TwoColumnIndex n, twoHoleSymbol X Y (a / l) n p = 0 ∨
        2 * t ^ 2 ≤ normingJointSquare f p.2.2.2 → φ p.2.2.2 = b := by
  obtain ⟨C, hC, cost⟩ := normingTestCutoff_cost Λ (a := 4 * a) (by positivity) hP
  let b := (1 + C)⁻¹
  have hb : 0 < b := inv_pos.mpr (by linarith)
  have small : b ^ 2 * C ≤ 1 := by
    rw [inv_pow, ← div_eq_inv_mul]
    apply (div_le_one (by positivity)).mpr
    nlinarith only [hC, sq_nonneg C]
  refine ⟨b, hb, ?_⟩
  intro l hl n X Y f F t ht hsym source
  have lp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have width : 4 * a / (l : ℝ) / 4 = a / l := by ring
  have height : 3 * (t / 3) = t := by ring
  have ha' : 0 < a / (l : ℝ) := by positivity
  have ht' : 0 < t := by linarith
  refine ⟨normingBarrier (normingTestCutoff X Y (4 * a / (l : ℝ)) (t / 3) f) b,
    normingBarrierDerivatives (normingTestCutoffFirst X Y (4 * a / (l : ℝ)) (t / 3) F) b,
    fun π q => ?_, fun q => ?_, fun p hp hw => ?_, fun p hp => ?_⟩
  · change b * (1 - normingTestCutoff X Y (4 * a / (l : ℝ)) (t / 3) f (q ∘ π)) = _
    rw [normingTestCutoff_symm X Y _ _ fun k π q => hsym π k q]
    rfl
  · rw [normingBarrier_cost]
    exact (mul_le_mul_of_nonneg_left (cost l hl n X Y f F (by linarith) source q)
      (sq_nonneg b)).trans small
  · change b * (1 - twoHoleSmooth X Y (4 * a / (l : ℝ) / 4) n p *
      upperCountCutoff ((3 * (t / 3)) ^ 2) (normingJointSquare f p.2.2.2)) = 0
    rw [width, height, twoHoleSmooth_eq_one ha' hp, upperCountCutoff_one (by positivity) hw]
    ring
  · change b * (1 - twoHoleSmooth X Y (4 * a / (l : ℝ) / 4) n p *
      upperCountCutoff ((3 * (t / 3)) ^ 2) (normingJointSquare f p.2.2.2)) = b
    rw [width, height]
    rcases hp with hp | hp
    · rw [twoHoleSmooth_eq_zero ha' hp]
      ring
    · rw [upperCountCutoff_zero (by positivity) hp]
      ring

/-! ## The test -/

/-- A form-domain vector with controlled support and positive pairing, whose form operator image has
the same support. -/
theorem exists_norming_test (Λ : Lattice) {δ P H ε : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (hε : 0 < ε) :
    ∃ K ≥ (1 : ℝ), ∃ V ≥ (0 : ℝ), ∀ {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) (hN : M.q * l ^ 3 = n + 2)
      (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) {X Y : Cell}
      {δ' shift : ℝ} (Q : E.NormingExteriorForm hN green X Y δ' shift) (s m : Rep n)
      (Ds : FirstDerivatives (Λ.supercell l hl) s) (Dm : FirstDerivatives (Λ.supercell l hl) m),
    (∀ q, 0 ≤ s q) → (∀ q, 0 ≤ m q) →
    let f := normingPair s m
    let F := normingPairDerivatives Ds Dm
    (∀ (π : Equiv.Perm (Fin n)) k q, f k (q ∘ π) = f k q) →
    (∀ q, (∑ p : Fin n × Fin 3, ∑ k, ((F k).d p.1 p.2 q) ^ 2) ≤ P * f 0 q) →
    ∀ (w : ColumnSpace' (Λ.supercell l hl) n) (z : Q.Carrier),
    let u := twoHoleSmoothMask (Λ.supercell l hl) n X Y (32 * δ / l) w
    Q.evaluation z = u → ε ≤ ‖u‖ → ‖z‖ ≤ H → ‖w‖ ≤ H →
    ‖twoHoleColumnMult (Λ.supercell l hl) (s + m) u‖ ≤ H →
    ∃ x y : Q.Carrier, ‖x‖ ≤ V ∧ ‖y‖ ≤ V ∧
      (∀ θ, inner ℂ x θ = inner ℂ (Q.evaluation y) (Q.evaluation θ)) ∧
      ε ^ 2 / 2 ≤ (inner ℂ (Q.evaluation x) w).re ∧
      ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) n,
        Q.evaluation x p ≠ 0 ∨ Q.evaluation y p ≠ 0 →
        twoHoleSymbol X Y (16 * δ / l) n p = 1 ∧ normingJointSquare f p.2.2.2 < K ^ 2 := by
  obtain ⟨K, hK, V, hV, seed⟩ := GroundCell.exists_norming_seed hP hH hε
  obtain ⟨b, hb, barrier⟩ := exists_norming_barrier Λ (a := 16 * δ) (by positivity) hP
  have hlog : 0 < Real.log 6 + 1 := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)]
  let τ := min (ε ^ 2 / 4 / (1 + V * H)) (b / (Real.log 6 + 1))
  have hτ : 0 < τ := lt_min (by positivity) (div_pos hb hlog)
  have reach : Real.log 6 + 1 ≤ b / τ := by
    rw [le_div_iff₀ hτ, mul_comm]
    exact (le_div_iff₀ hlog).mp (min_le_right _ _)
  have hPairingError : τ * V * H ≤ ε ^ 2 / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + V * H)).mp (min_le_left _ _ : τ ≤ _)
    nlinarith only [h, hτ.le]
  refine ⟨9 * K, by linarith, V + 16 * V / τ ^ 2, by positivity, ?_⟩
  intro M l n hl E hN green X Y δ' shift Q s m Ds Dm hs hm f F sym deriv w z u hz mass cap hw
    moment
  have lp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  obtain ⟨v, hv, vbound, initial, start⟩ := seed E hN green Q s m Ds Dm
    (by positivity) hs hm sym deriv w z hz mass cap moment
  obtain ⟨φ, D, sy, unit, low, high⟩ :=
    barrier l hl n X Y f F (t := 4 * K) (by linarith) sym deriv
  have width : 2 * (16 * δ / (l : ℝ)) = 32 * δ / l := by ring
  rw [width] at low
  let bad : Set (TwoColumnIndex n) := {p | twoHoleSymbol X Y (16 * δ / (l : ℝ)) n p = 0 ∨
    2 * (4 * K) ^ 2 ≤ normingJointSquare f p.2.2.2}
  have meas : MeasurableSet bad :=
    (measurableSet_eq_fun (measurable_twoHoleSymbol X Y (16 * δ / (l : ℝ)) n)
      measurable_const).union (measurableSet_le measurable_const
        ((normingJointSquare f).continuous.measurable.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  obtain ⟨x, y, nx, ny, law, near, sx, sy'⟩ :=
    E.exists_averaged_resolvent_of_barrier hN green Q meas φ D sy unit hτ reach
      (fun p hp => (high p hp).ge) v (by
        rw [hv]
        filter_upwards [start] with p hs nv
        exact low p (hs nv).1 ((hs nv).2.trans (by nlinarith only [hK])))
  refine ⟨x, y, nx.trans (vbound.trans (le_add_of_nonneg_right (by positivity))),
    ny.trans ?_, law, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left vbound (by norm_num))
      (sq_nonneg τ)).trans (le_add_of_nonneg_left hV)
  · have h : |(inner ℂ (Q.evaluation x - Q.evaluation v) w).re| ≤ τ * V * H :=
      ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)).trans
        (mul_le_mul (near.trans (mul_le_mul_of_nonneg_left vbound hτ.le)) hw (norm_nonneg _)
          (by positivity))
    rw [inner_sub_left, Complex.sub_re, hv] at h
    linarith only [(abs_le.mp h).1, initial, hPairingError]
  · filter_upwards [sx, sy'] with p hx hy hn
    have outside : p ∉ bad := fun hp => hn.elim (fun hz => hz (hx hp)) fun hz => hz (hy hp)
    refine ⟨(twoHoleSymbol_mem X Y (16 * δ / (l : ℝ)) n p).resolve_left fun h =>
      outside (Or.inl h), lt_of_not_ge fun h => outside (Or.inr ?_)⟩
    nlinarith only [h, hK]

end ThermalCrystals.Ground

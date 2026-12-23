module

public import ThermalCrystals.Ground.CellTest
public import ThermalCrystals.Ground.TestedChart
public import ThermalCrystals.Ground.TestFamily
public import ThermalCrystals.Ground.TestPotential

/-! # The chart of one cell

`CellChart U j` has the modes and the tests of `TestedChart U` for the cell `j`, with bounds that
are parameters. `exists_cellCharts` gives such a chart, with the same bounds, for every large cell
whose norming vector is not small. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff InnerProductSpace

namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier

namespace RetainedSequence

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (U : RetainedSequence M c)

/-- The bounds of the charts of all cells. -/
structure ChartBounds where
  r : ℝ
  C : ℝ
  width : ℝ
  shift : ℝ
  lowerBound : ℝ
  /-- The bound of the test `τ`. -/
  test : TestIndex → ℝ
  /-- The bound of the change of the potential against a test. -/
  potential : ℝ
  /-- The bound of the average with the weight `ψ` over the axis, at the degree `d`. -/
  average : ℕ → (Phys → ℝ) → ℝ

/-- The modes and the tests of the cell `j` at the scale `s`. -/
structure CellChart (j : ℕ)
    (green : GreenLocalRepresentative (U.cell j) (U.seq.ensemble j).cell.green) (s : ℝ)
    (b : Fin (2 * U.q + 1)) (i : Fin 3) (B : ChartBounds) where
  space : (U.seq.ensemble j).TagForm (U.two j) green c U.nucleus B.width B.shift
  mask : Rep (U.spectatorCount j)
  mode (d : ℕ) (a : Fin (2 * d + 1)) :
    List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → U.Column j
  source (d : ℕ) (a : Fin (2 * d + 1)) :
    List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → U.Column j
  form (d : ℕ) (a : Fin (2 * d + 1)) :
    List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → space.Carrier
  jets : ∀ d ≤ U.q + 2, ∀ a, (U.seq.ensemble j).LiftedModeJets (U.two j) green c U.nucleus space
    (symbolMult _ mask) d a B.r B.C (mode d a) (source d a) (form d a)
  axis_equation : ∀ d ≤ U.q + 2, ∀ a, (U.seq.ensemble j).AxisEquation (U.two j) green c U.nucleus
    space (symbolMult _ mask) d B.r B.C (mode d a) (source d a)
  chart_equation : ∀ d ≤ U.q + 2, ∀ a, (U.seq.ensemble j).ChartEquation (U.two j) green c U.nucleus
    space (symbolMult _ mask) d a B.r
  high_degree : (U.seq.ensemble j).HighDegreeBound (U.two j) c U.nucleus (symbolMult _ mask)
    (U.q + 3) B.r B.C
  chartSet : Set (TwoColumnIndex (U.spectatorCount j))
  chartSet_exterior : chartSet ⊆ twoHoleSupport (reducePosition (U.cell j) c) (reducePosition (U.cell j) U.nucleus)
    (B.width / (U.seq.size j : ℝ)) _
  potential_contDiff : ∀ p ∈ chartSet, ∀ e,
    ContDiffOn ℝ (U.q + 5) (U.tagPotential green e p) (ball 0 B.r)
  potential_le : ∀ p ∈ chartSet, ∀ e, ∀ k ≤ U.q + 5, ∀ x ∈ ball (0 : Phys) B.r,
    ‖iteratedFDeriv ℝ k (U.tagPotential green e p) x‖ ≤ B.C
  test (τ : TestIndex) : space.Carrier
  test_bound : ∀ τ, ‖test τ‖ ≤ B.test τ
  test_mem_chartSet : ∀ τ, ∀ᵐ p ∂twoTagColumnMeasure (U.cell j) _, space.evaluation (test τ) p ≠ 0 → p ∈ chartSet
  test_mask : ∀ τ, symbolMult _ mask (space.evaluation (test τ)) = space.evaluation (test τ)
  test_cons : ∀ (t : TagDerivative) w e, 1 ≤ t.2.1 → t.2.1 ≤ U.q + 4 →
    space.evaluation (test (t :: w, e)) =ᵐ[twoTagColumnMeasure (U.cell j) _]
      fun p => (U.tagCoefficient green t p : ℂ) * space.evaluation (test (w, e)) p
  test_image : ∀ θ, inner ℂ (test ([], false)) θ =
    inner ℂ (space.evaluation (test ([], true))) (space.evaluation θ)
  norming : B.lowerBound ≤ (inner ℂ (space.evaluation (test ([], false)))
    (gradientSum U.q b ((U.seq.ensemble j).twoHolePairHessian green c U.nucleus i) fun a =>
      mixedPointValue (mode (U.q + 1) a) 0 0)).re
  test_potential : ∀ τ, ∃ w : Phys → U.Column j,
    HalfHolderOn B.r (B.potential * ‖space.evaluation (test τ)‖) w ∧
    ∀ y ∈ ball (0 : Phys) B.r, ∀ v : space.Carrier,
      (U.seq.ensemble j).twoHoleRegularFormPair (Nat.sub_add_cancel (U.two j)).symm
          green (reducePosition (U.cell j) c) (reducePosition (U.cell j) U.nucleus)
          (centreCharge M c) (centreCharge M U.nucleus) 0 y (space.evaluation (test τ))
          (space.evaluation v) =
        inner ℂ (test τ) v + inner ℂ (w y) (space.evaluation v) -
          B.shift * inner ℂ (space.evaluation (test τ)) (space.evaluation v)
  trace_le : ∀ d ≤ U.q + 2, ∀ a, ∀ y ∈ ball (0 : Phys) B.r, ‖mixedPointValue (mode d a) 0 y‖ ≤
    Real.exp (|centreCharge M U.nucleus| * B.r) *
      ‖(U.seq.ensemble j).twoHoleSmoothMask c U.nucleus (2 * s)
        ((U.seq.ensemble j).twoHoleSecondTrace (U.two j) c U.nucleus (centreCharge M c)
          (centreCharge M U.nucleus) s d a y)‖
  average_le : ∀ d ≤ U.q + 2, ∀ a τ, ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ ball 0 B.r → ∀ ε : ℝ,
      (∀ y ∈ ball (0 : Phys) B.r, ‖mixedPointValue (mode d a) 0 y‖ ≤ ε) →
      ‖inner ℂ (test τ) (axisAverage (centreCharge M U.nucleus) ψ (form d a))‖ ^ 2 ≤
        B.test τ ^ 2 * (B.average d ψ * ε + B.average d ψ * ε ^ 2)

end RetainedSequence

namespace TagCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
  {hn : 2 ≤ M.q * l ^ 3} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {c R : Phys} {d₀ : ℕ} {s : ℝ} {last : ℕ} {shift : ℝ} {η : NeutralSmear} {ρ : ℝ}
  {hη : GreenSmear ρ η.profile} {r_obs r C P : ℝ}

theorem abs_mask_le (i : ℕ) (q) : |Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 i q| ≤ 1 := by
  rw [GroundCell.tagWeightedMask_zero_eq, abs_of_nonneg (GroundCell.twoHoleMaskRep_nonneg c R _ q)]
  exact GroundCell.twoHoleMaskRep_le_one c R _ q

/-- A form vector that lives on the test set is fixed by the mask of width `4 s`. -/
theorem mask_eq_self (T : TagCell Γ hn g c R d₀ s last shift η hη r_obs r C P) (hs : 0 < s) {K : ℝ}
    {θ : T.space.Carrier} (live : ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) (M.q * l ^ 3 - 2),
      T.space.evaluation θ p ≠ 0 → p ∈ T.testSet K) :
    symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 3)
      (T.space.evaluation θ) = T.space.evaluation θ := by
  have lp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  refine columnMult_eq_self ?_
  filter_upwards [live] with p hp nz
  rw [GroundCell.tagWeightedMask_zero_eq]
  refine twoHoleSmooth_eq_one (p := p) (by positivity) (twoHoleSymbol_eq_one_iff.mpr
    (twoHoleSupport_anti ?_ _ (twoHoleSymbol_eq_one_iff.mp (hp nz).1)))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) lp.le

/-- The potential against a form vector that lives on the test set. -/
theorem exists_potential (T : TagCell Γ hn g c R d₀ s last shift η hη r_obs r C P) (hs : 0 < s)
    (hC : 0 ≤ C) (deep : 5 ≤ last) {K : ℝ} {θ : T.space.Carrier}
    (live : ∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) (M.q * l ^ 3 - 2),
      T.space.evaluation θ p ≠ 0 → p ∈ T.testSet K) :
    ∃ w : Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2),
      HalfHolderOn r (C * K ^ 2 * (1 + √(2 * r)) * ‖T.space.evaluation θ‖) w ∧
      ∀ y ∈ ball (0 : Phys) r, ∀ v : T.space.Carrier,
        Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm g (reducePosition (Λ.supercell l hl) c)
            (reducePosition (Λ.supercell l hl) R) (centreCharge M c) (centreCharge M R) 0 y
            (T.space.evaluation θ) (T.space.evaluation v) =
          inner ℂ θ v + inner ℂ (w y) (T.space.evaluation v) -
            shift * inner ℂ (T.space.evaluation θ) (T.space.evaluation v) := by
  refine GroundCell.exists_testPotential T.space T.matrix T.increment_jets le_rfl hC le_rfl
    le_rfl (sq_nonneg K) (J := Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 3) ?_ ?_
    (T.mask_eq_self hs live) ?_
  · rw [GroundCell.tagWeightedMask_zero_eq]
    exact GroundCell.exteriorMask_eq_zero c R (4 * s) (by positivity) (by omega)
  · exact abs_mask_le _
  · filter_upwards [live] with p hp nz
    exact (T.weights.tagWeight_le_joint _).trans (hp nz).2.le

/-- The value of a mode on the axis is bounded by the mask of width `2 s` of the second trace. -/
theorem value_le (T : TagCell Γ hn g c R d₀ s last shift η hη r_obs r C P) (hs : 0 < s)
    (hr : 0 < r) {d : ℕ} (hd : d ≤ d₀) {a : Fin (2 * d + 1)} {C₁ : ℝ} {mode source form}
    (J : Γ.LiftedModeJets hn g c R T.space (symbolMult (Λ.supercell l hl)
      (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 3)) d a r C₁ mode source form) {y : Phys}
    (hy : y ∈ ball (0 : Phys) r) :
    ‖mixedPointValue mode 0 y‖ ≤ Real.exp (|centreCharge M R| * r) *
      ‖Γ.twoHoleSmoothMask c R (2 * s)
        (Γ.twoHoleSecondTrace hn c R (centreCharge M c) (centreCharge M R) s d a y)‖ := by
  have hy' := mem_ball_zero_iff.mp hy
  have e := T.mask_secondTrace hs hr (by omega) hd J hy'
  set v := Γ.twoHoleSecondTrace hn c R (centreCharge M c) (centreCharge M R) s d a y
  have mask : Γ.twoHoleSmoothMask c R (2 * s) v = symbolMult (Λ.supercell l hl)
      (GroundCell.twoHoleMaskRep (M := M) (hl := hl) c R ((8 * (4 * s)) / (2 : ℝ) ^ 4)) v := by
    rw [Γ.twoHoleSmoothMask_eq_columnMult, show 8 * (4 * s) / (2 : ℝ) ^ 4 = 2 * s by ring]
    rfl
  have contract (f : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) :
      ‖symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 3) f‖ ≤ ‖f‖ :=
    ((symbolMult _ _).le_of_opNorm_le (norm_symbolMult_le zero_le_one (abs_mask_le _)) f).trans_eq
      (one_mul _)
  have small : ‖Real.exp (-centreCharge M R * ‖y‖) • mixedPointValue mode 0 y‖ ≤
      ‖Γ.twoHoleSmoothMask c R (2 * s) v‖ := by
    rw [← e, mask, ← Γ.tagWeightedMask_absorb η hη c R r_obs (4 * s) (by positivity) 0 0
      (by omega : 3 + 1 ≤ 4) v]
    exact contract _
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at small
  have grow : Real.exp (centreCharge M R * ‖y‖) ≤ Real.exp (|centreCharge M R| * r) :=
    Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) hy'.le (norm_nonneg _) (abs_nonneg _))
  calc ‖mixedPointValue mode 0 y‖ = Real.exp (centreCharge M R * ‖y‖) *
        (Real.exp (-centreCharge M R * ‖y‖) * ‖mixedPointValue mode 0 y‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul grow small (by positivity) (Real.exp_pos _).le

/-- On the test set the potentials of the tags are controlled. -/
theorem testSet_mem_chartSet (T : TagCell Γ hn g c R d₀ s last shift η hη r_obs r C P) (hs : 0 < s) {K : ℝ}
    (hK : 0 ≤ K) {p : TwoColumnIndex (M.q * l ^ 3 - 2)} (hp : p ∈ T.testSet K) :
    twoHoleSymbol (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
      (8 * s / (l : ℝ)) (M.q * l ^ 3 - 2) p = 1 ∧ Γ.twoHoleCountSymbol c R p ≤ K ∧
      Γ.twoHoleFieldSymbol η c R (centreCharge M c) (centreCharge M R) r_obs p ≤ K := by
  have lp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  obtain ⟨symbol, joint⟩ := hp
  rw [T.weights.joint_eq] at joint
  have h₁ := sq_nonneg (T.weights.count p.2.2.2)
  have h₂ := sq_nonneg (T.weights.field p.2.2.2)
  refine ⟨twoHoleSymbol_eq_one_iff.mpr (twoHoleSupport_anti
    (div_le_div_of_nonneg_right (by linarith) lp.le) _ (twoHoleSymbol_eq_one_iff.mp symbol)), ?_, ?_⟩
  · refine (T.weights.count_eq p.2.2.2).symm.trans_le ?_
    exact (abs_le_of_sq_le_sq' (by linarith) hK).2
  · refine (T.weights.field_eq p.2.2.2).symm.trans_le ?_
    exact (abs_le_of_sq_le_sq' (by linarith) hK).2

/-- **The average along the axis, for all cells of one scale.** A small mode has a small average in
the form space, tested against vectors that live on the test set. -/
theorem exists_average_bound (M : NeutralMotif Λ) (c R : Phys) (d : ℕ) {s r C P K : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hC : 0 ≤ C) (hP : 0 ≤ P) (hK : 0 ≤ K) (shift : ℝ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (r_obs : ℝ) {last : ℕ} (deep : 5 ≤ last) (ψ : Phys → ℝ) :
    ∃ B : ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 r →
      0 ≤ B ∧ ∀ {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl} {hn : 2 ≤ M.q * l ^ 3}
        {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
        (T : TagCell Γ hn g c R d₀ s last shift η hη r_obs r C P) {e : Fin (2 * d + 1)}
        {mode source form},
        Γ.LiftedModeJets hn g c R T.space (symbolMult (Λ.supercell l hl)
          (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 3)) d e r C mode source form →
        Γ.AxisEquation hn g c R T.space (symbolMult (Λ.supercell l hl)
          (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 3)) d r C mode source →
        ∀ {ε : ℝ}, (∀ y ∈ ball (0 : Phys) r, ‖mixedPointValue mode 0 y‖ ≤ ε) →
        ∀ θ : T.space.Carrier, (∀ᵐ p ∂twoTagColumnMeasure (Λ.supercell l hl) (M.q * l ^ 3 - 2),
          T.space.evaluation θ p ≠ 0 → p ∈ T.testSet K) →
          ‖inner ℂ θ (axisAverage (centreCharge M R) ψ form)‖ ^ 2 ≤
            ‖θ‖ ^ 2 * (B * ε + B * ε ^ 2) := by
  by_cases h : ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball 0 r
  · obtain ⟨B, hB, bound⟩ := exists_axisAverage_test_le M c R d (δ := 4 * s) (C' := shift) (P := P)
      (t := max K 3) (by positivity) hC hC hr le_rfl le_rfl le_rfl hP (le_max_right _ _) le_rfl η hη
      r_obs (by omega : 3 ≤ last) h.1 h.2.1 h.2.2
    refine ⟨B, fun _ _ _ => ⟨hB, ?_⟩⟩
    intro l hl Γ hn g T e mode source form J axis ε small θ live
    refine bound Γ T.space T.matrix T.increment T.increment_jets _ _ T.weights.symm T.weights.cost
      T.weights.tagWeight_le_joint J axis small θ ?_
    filter_upwards [live] with p hp nz
    obtain ⟨symbol, joint⟩ := hp nz
    refine ⟨?_, joint.le.trans (pow_le_pow_left₀ hK (le_max_left _ _) 2)⟩
    rwa [show 4 * (8 * (4 * s) / (2 : ℝ) ^ 3) = 16 * s by ring]
  · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ h⟩

end TagCell

namespace RetainedSequence

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (U : RetainedSequence M c) {j : ℕ}
  {green : GreenLocalRepresentative (U.cell j) (U.seq.ensemble j).cell.green} {s : ℝ} {last : ℕ}
  {shift : ℝ} {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile} {r_obs r C P : ℝ}

/-- The products of two form vectors on the test set with the derivatives of the potentials. -/
theorem exists_tests (T : TagCell (U.seq.ensemble j) (U.two j) green c U.nucleus (U.q + 2) s last
      shift η hη r_obs r C P) (hs : 0 < s) {K B V : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (mult : (U.seq.ensemble j).TagMultipliers green c U.nucleus (U.q + 4) s η r_obs r K B)
    (z : Bool → T.space.Carrier) (size : ∀ e, ‖z e‖ ≤ V)
    (live : ∀ e, ∀ᵐ p ∂twoTagColumnMeasure (U.cell j) _,
      T.space.evaluation (z e) p ≠ 0 → p ∈ T.testSet K) :
    ∃ test : TestIndex → T.space.Carrier, (∀ e, test ([], e) = z e) ∧
      (∀ τ, ‖test τ‖ ≤ (B * (2 + B)) ^ τ.1.length * V) ∧
      (∀ τ, ∀ᵐ p ∂twoTagColumnMeasure (U.cell j) _,
        T.space.evaluation (test τ) p ≠ 0 → p ∈ T.testSet K) ∧
      ∀ (t : TagDerivative) w e, 1 ≤ t.2.1 → t.2.1 ≤ U.q + 4 →
        T.space.evaluation (test (t :: w, e)) =ᵐ[twoTagColumnMeasure (U.cell j) _]
          fun p => (U.tagCoefficient green t p : ℂ) * T.space.evaluation (test (w, e)) p := by
  obtain ⟨test, h₁, h₂, h₃, h₄⟩ := GroundCell.exists_test_family T.space
    (fun t : TagDerivative => 1 ≤ t.2.1 ∧ t.2.1 ≤ U.q + 4) (U.tagCoefficient green) hB
    (fun t ht => by
      obtain ⟨γ, G, range, sym, cost, eq⟩ := (mult (if t.1 then U.nucleus else c)
        (by cases t.1 <;> simp)).2 t.2.1 ht.1 ht.2 t.2.2
      exact ⟨γ, G, range, sym, cost, fun p hp => eq p (T.testSet_mem_chartSet hs hK hp)⟩) z size live
  exact ⟨test, h₁, h₂, h₃, fun t w e a b => h₄ t w e ⟨a, b⟩⟩

/-- The bounds of the charts that come from the cells of one scale. -/
def cellBounds (s r C : ℝ) (last : ℕ) (shift ε K B V : ℝ) (avg : ℕ → (Phys → ℝ) → ℝ) :
    ChartBounds where
  r := r
  C := max C B
  width := 8 * (4 * s) / (2 : ℝ) ^ last
  shift := shift
  lowerBound := ε ^ 2 / 2
  test τ := (B * (2 + B)) ^ τ.1.length * V
  potential := C * K ^ 2 * (1 + √(2 * r))
  average := avg

/-- **The chart of one cell.** -/
theorem exists_cellChart (T : TagCell (U.seq.ensemble j) (U.two j) green c U.nucleus (U.q + 2) s
      last shift η hη r_obs r C P) (hs : 0 < s) (hr : 0 < r) (hC : 0 ≤ C) (deep : 5 ≤ last)
    {K B V ε : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) {b : Fin (2 * U.q + 1)} {i : Fin 3}
    {avg : ℕ → (Phys → ℝ) → ℝ}
    (mult : (U.seq.ensemble j).TagMultipliers green c U.nucleus (U.q + 4) s η r_obs r K B)
    (cell_test : ∀ {mode source : (a : Fin (2 * (U.q + 1) + 1)) → List (Fin (2 * (U.q + 1) + 3)) →
          List (Fin 3) → MixedSobolev.PartialWaveSpace (U.q + 1) × Phys → U.Column j}
        {form : (a : Fin (2 * (U.q + 1) + 1)) → List (Fin (2 * (U.q + 1) + 3)) →
          List (Fin 3) → MixedSobolev.PartialWaveSpace (U.q + 1) × Phys → T.space.Carrier},
      (∀ a, (U.seq.ensemble j).LiftedModeJets (U.two j) green c U.nucleus T.space (symbolMult _
        ((U.seq.ensemble j).tagWeightedMask η hη c U.nucleus r_obs (4 * s) 0 0 3)) (U.q + 1) a r C (mode a)
          (source a) (form a)) →
      ∃ x y : T.space.Carrier, ‖x‖ ≤ V ∧ ‖y‖ ≤ V ∧
        (∀ θ, inner ℂ x θ = inner ℂ (T.space.evaluation y) (T.space.evaluation θ)) ∧
        ε ^ 2 / 2 ≤ (inner ℂ (T.space.evaluation x)
          (gradientSum U.q b ((U.seq.ensemble j).twoHolePairHessian green c U.nucleus i) fun a =>
            mixedPointValue (mode a) 0 0)).re ∧
        ∀ᵐ p ∂twoTagColumnMeasure (U.cell j) (U.spectatorCount j),
          T.space.evaluation x p ≠ 0 ∨ T.space.evaluation y p ≠ 0 → p ∈ T.testSet K)
    (average : ∀ d, ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 r →
      0 ≤ avg d ψ ∧ ∀ {e : Fin (2 * d + 1)} {mode source form},
        (U.seq.ensemble j).LiftedModeJets (U.two j) green c U.nucleus T.space (symbolMult _
          ((U.seq.ensemble j).tagWeightedMask η hη c U.nucleus r_obs (4 * s) 0 0 3)) d e r C mode source
            form →
        (U.seq.ensemble j).AxisEquation (U.two j) green c U.nucleus T.space (symbolMult _
          ((U.seq.ensemble j).tagWeightedMask η hη c U.nucleus r_obs (4 * s) 0 0 3)) d r C mode source →
        ∀ {ε : ℝ}, (∀ y ∈ ball (0 : Phys) r, ‖mixedPointValue mode 0 y‖ ≤ ε) →
        ∀ θ : T.space.Carrier, (∀ᵐ p ∂twoTagColumnMeasure (U.cell j) (U.spectatorCount j),
          T.space.evaluation θ p ≠ 0 → p ∈ T.testSet K) →
          ‖inner ℂ θ (axisAverage (centreCharge M U.nucleus) ψ form)‖ ^ 2 ≤
            ‖θ‖ ^ 2 * (avg d ψ * ε + avg d ψ * ε ^ 2)) :
    Nonempty (U.CellChart j green s b i (cellBounds s r C last shift ε K B V avg)) := by
  have lp : (0 : ℝ) < U.seq.size j := by exact_mod_cast U.seq.size_pos j
  have modes (d : ℕ) (a : Fin (2 * d + 1)) : ∃ mode source form, d ≤ U.q + 2 →
      (U.seq.ensemble j).LiftedModeJets (U.two j) green c U.nucleus T.space (symbolMult _
        ((U.seq.ensemble j).tagWeightedMask η hη c U.nucleus r_obs (4 * s) 0 0 3)) d a r C mode source
          form ∧
      (U.seq.ensemble j).AxisEquation (U.two j) green c U.nucleus T.space (symbolMult _
        ((U.seq.ensemble j).tagWeightedMask η hη c U.nucleus r_obs (4 * s) 0 0 3)) d r C mode source := by
    by_cases hd : d ≤ U.q + 2
    · obtain ⟨mode, source, form, J, eq⟩ := T.modes 3 (by omega) 0 0 (by simp) (by simp) d hd a
      exact ⟨mode, source, form, fun _ => ⟨J, eq rfl rfl⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hd⟩
  choose mode source form jets using modes
  obtain ⟨x, y, hx, hy, image, low, live⟩ := cell_test fun a => (jets (U.q + 1) a (by omega)).1
  obtain ⟨test, base, size, inside, cons⟩ := U.exists_tests T hs hK hB mult
    (fun e => if e then y else x) (by intro e; cases e <;> assumption) (by
      intro e
      filter_upwards [live] with p hp nz
      cases e
      · exact hp (.inl nz)
      · exact hp (.inr nz))
  have first : test ([], false) = x := base false
  have second : test ([], true) = y := base true
  have good (e : Bool) := mult (if e then U.nucleus else c) (by cases e <;> simp)
  have deep' : 8 * (4 * s) / (2 : ℝ) ^ last ≤ 8 * s := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ one_le_two deep)).trans ?_
    linarith [show 8 * (4 * s) / (2 : ℝ) ^ 5 = s by ring]
  exact ⟨{
    space := T.space
    mask := (U.seq.ensemble j).tagWeightedMask η hη c U.nucleus r_obs (4 * s) 0 0 3
    mode := mode
    source := source
    form := form
    jets := fun d hd a => (jets d a hd).1.mono le_rfl hC (le_max_left _ _)
    axis_equation := fun d hd a => (jets d a hd).2.mono _ le_rfl hC (le_max_left _ _)
    chart_equation := fun d hd a => T.chart_equation 3 (by omega) d hd a
    high_degree := (T.high_degree 3 (by omega)).mono le_rfl hC (le_max_left _ _)
    chartSet := {p | twoHoleSymbol (reducePosition (U.cell j) c) (reducePosition (U.cell j) U.nucleus)
        (8 * s / (U.seq.size j : ℝ)) _ p = 1 ∧ (U.seq.ensemble j).twoHoleCountSymbol c U.nucleus p ≤ K ∧
      (U.seq.ensemble j).twoHoleFieldSymbol η c U.nucleus (centreCharge M c)
        (centreCharge M U.nucleus) r_obs p ≤ K}
    chartSet_exterior := fun p hp => twoHoleSupport_anti (div_le_div_of_nonneg_right deep' lp.le) _
      (twoHoleSymbol_eq_one_iff.mp hp.1)
    potential_contDiff := fun p hp e => ((good e).1 p hp).1
    potential_le := fun p hp e k hk x hx =>
      (((good e).1 p hp).2 k hk x hx).trans (le_max_right _ _)
    test := test
    test_bound := size
    test_mem_chartSet := fun τ => (inside τ).mono fun p hp nz => T.testSet_mem_chartSet hs hK (hp nz)
    test_mask := fun τ => T.mask_eq_self hs (inside τ)
    test_cons := cons
    test_image := fun θ => by
      rw [first, second]
      exact image θ
    norming := by
      rw [first]
      exact low
    test_potential := fun τ => T.exists_potential hs hC deep (inside τ)
    trace_le := fun d hd a y hy => T.value_le hs hr hd (jets d a hd).1 hy
    average_le := fun d hd a τ ψ hψ cψ supp ε small => by
      obtain ⟨avg0, bound⟩ := average d ψ hψ cψ supp
      have ε0 : 0 ≤ ε := (norm_nonneg _).trans (small 0 (mem_ball_self hr))
      refine (bound (jets d a hd).1 (jets d a hd).2 small (test τ) (inside τ)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (size τ) 2)
        (add_nonneg (mul_nonneg avg0 ε0) (mul_nonneg avg0 (sq_nonneg _))) }⟩

end RetainedSequence

end ThermalCrystals.Ground

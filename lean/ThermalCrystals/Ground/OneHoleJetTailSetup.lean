import ThermalCrystals.Ground.OneHoleJetWordCharts
import ThermalCrystals.Ground.PhysicalConormalFlexibleCut

/-! # The one-hole conormal tower (J3a)

The one-hole column is cut by a finite list of nested interior steps. Their gates are
one-hole masks at doubling widths and their radial cutoffs have shrinking plateaus. The
cut column then has conormal words through the list's length, and it satisfies the
homogeneous row of every narrower energy step.

* `ConormalInteriorStep.row_foldl_crop`: a row survives every cut of a list of steps
  that are nested outside it.
* `OneTagPhysicalRow.cropStep`: the interior step of a row at radius `β`, recut to a
  plateau of radius `β - 5h`.
* `OneTagPhysicalRow.energyStep`: the interior step of a row on `ball 0 (5h)`.
* `oneHole_conormal_tower_gates` allows any energy gates fixed by the mask at width
  `2 ^ (N + 1) * width`.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground

local notation "μ" => (volume : Measure Phys)

namespace ColumnEngine.ConormalInteriorStep

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {n : ℕ} {G : AngularChartDomain F Q H n}

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace Q]
  [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
/-- A row survives every cut of a list of steps nested outside it. -/
theorem row_foldl_crop {t : ConormalInteriorStep G} (steps : List (ConormalInteriorStep G))
    (h : ∀ s ∈ steps, s.Nested t) (u : Lp F 2 μ) (row : t.Row u) :
    t.Row (steps.foldl (fun w s => s.crop w) u) := by
  induction steps generalizing u with
  | nil => exact row
  | cons s rest ih =>
    exact ih (fun s' hs' => h s' (.tail _ hs')) (s.crop u) (row_crop (h s (.head _)) u row)

end ColumnEngine.ConormalInteriorStep

namespace OneTagPhysicalRow

open ColumnEngine

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {G : AngularChartDomain Q Q H 0} {k : ℕ} {ρ Z κ σ C₁ C₂ : ℝ} {u : Lp Q 2 μ}

private theorem zero_cut_smooth : ContDiff ℝ ∞ (fun x : Phys => (fun _ : ℝ => (0 : ℝ)) ‖x‖) :=
  contDiff_const

private theorem zero_cut_compact : HasCompactSupport (fun x : Phys => (fun _ : ℝ => (0 : ℝ)) ‖x‖) :=
  HasCompactSupport.zero

/-- **The crop step of a row.** On `ball 0 β` with chart set `ball 0 (β - 2h)`, recut to
the plateau `[0, β - 5h]` and support `[0, β - 3h]`. -/
def cropStep (Rw : OneTagPhysicalRow G k (isOpen_ball (x := (0 : Phys)) (ε := ρ)) Z κ σ C₁ C₂ u)
    (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    {β h : ℝ} (hβ : β ≤ ρ) (hh : 0 < h) (hβh : 0 < β - 5 * h) : ConormalInteriorStep G :=
  (Rw.toInteriorStepOn hZ hκ hσ h₁ h₂ hβ le_rfl (show (0 : ℝ) < β - 2 * h by linarith)
      (show β - 2 * h < β - h by linarith) (show β - h < β by linarith) (fun _ => 0)
      zero_cut_smooth zero_cut_compact (fun _ _ => rfl) (fun _ _ => differentiableAt_const _)).recut
    hβh (show β - 5 * h < β - 3 * h by linarith)
    (closedBall_subset_ball (show β - 3 * h < β - 2 * h by linarith))

/-- **The energy step of a row** on `ball 0 (5h)` with chart set `ball 0 (3h)`. -/
def energyStep (Rw : OneTagPhysicalRow G k (isOpen_ball (x := (0 : Phys)) (ε := ρ)) Z κ σ C₁ C₂ u)
    (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    {h : ℝ} (hh : 0 < h) (hρ : 5 * h ≤ ρ) : ConormalInteriorStep G :=
  Rw.toInteriorStepOn hZ hκ hσ h₁ h₂ hρ le_rfl (show (0 : ℝ) < 3 * h by linarith)
    (show 3 * h < 4 * h by linarith) (show 4 * h < 5 * h by linarith) (fun _ => 0)
    zero_cut_smooth zero_cut_compact (fun _ _ => rfl) (fun _ _ => differentiableAt_const _)

variable (Rw : OneTagPhysicalRow G k (isOpen_ball (x := (0 : Phys)) (ε := ρ)) Z κ σ C₁ C₂ u)
  (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)

omit [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
theorem cropStep_fields {β h : ℝ} (hβ : β ≤ ρ) (hh : 0 < h) (hβh : 0 < β - 5 * h) :
    let s := Rw.cropStep hZ hκ hσ h₁ h₂ hβ hh hβh
    s.J = Rw.J ∧ s.U = ball 0 β ∧ s.χ = ConormalInteriorStep.variableRadialCut (β - 5 * h) (β - 3 * h) ∧
      s.F₀.val = Rw.F₀.val ∧ s.vel = Rw.vel ∧ s.Z = Z ∧ s.ζ = 0 ∧ s.κ = κ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
theorem cropStep_row {β h : ℝ} (hβ : β ≤ ρ) (hh : 0 < h) (hβh : 0 < β - 5 * h) :
    (Rw.cropStep hZ hκ hσ h₁ h₂ hβ hh hβh).Row u :=
  fun φ hs hc hsupp f => Rw.row φ hs hc (hsupp.trans (ball_subset_ball hβ)) f

omit [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
theorem energyStep_row {h : ℝ} (hh : 0 < h) (hρ : 5 * h ≤ ρ) :
    (Rw.energyStep hZ hκ hσ h₁ h₂ hh hρ).Row u :=
  fun φ hs hc hsupp f => Rw.row φ hs hc (hsupp.trans (ball_subset_ball hρ)) f

end OneTagPhysicalRow

/-- The smooth one-hole gate takes values in `[-1, 1]`. -/
theorem abs_oneHoleSmoothRep_le (c : Cell) (w : ℝ) (n : ℕ) (q : SectorConfig n) :
    |oneHoleSmoothRep c w n q| ≤ 1 :=
  abs_oneHoleSmoothSymbol_le c w n (0, 0, q)

/-- The flexible radial cutoff takes values in `[-1, 1]`. -/
theorem abs_variableRadialCut_le (a b r : ℝ) :
    |ColumnEngine.ConormalInteriorStep.variableRadialCut a b r| ≤ 1 := by
  unfold ColumnEngine.ConormalInteriorStep.variableRadialCut
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- A gate bounded by one in absolute value is a contraction on columns. -/
theorem norm_columnMult_le_of_abs_le {S : Lattice} {n : ℕ} {a : GateKinetic.Rep n}
    (ha : ∀ q, |a q| ≤ 1) (v : ColumnSpace S n) : ‖columnMult S a v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [columnMult_ae a v] with p hp
  rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha _)

/-- Plateaus compose: if `a b = b` and `b c = c` then `a c = c`. -/
theorem plateau_trans {ι : Type*} {a b c : ι → ℝ} (hab : ∀ q, a q * b q = b q)
    (hbc : ∀ q, b q * c q = c q) (q : ι) : a q * c q = c q :=
  calc a q * c q = a q * (b q * c q) := by rw [hbc q]
    _ = (a q * b q) * c q := (mul_assoc _ _ _).symm
    _ = c q := by rw [hab q, hbc q]

/-- Column multipliers commute. -/
theorem columnMult_comm {S : Lattice} {n : ℕ} (a b : GateKinetic.Rep n) (v : ColumnSpace S n) :
    columnMult S a (columnMult S b v) = columnMult S b (columnMult S a v) := by
  apply Lp.ext
  filter_upwards [columnMult_ae a (columnMult S b v), columnMult_ae b v,
    columnMult_ae b (columnMult S a v), columnMult_ae a v] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- A gate bounded by one does not increase any weighted column norm. -/
theorem norm_columnMult_weight_le {S : Lattice} {n : ℕ} {a : GateKinetic.Rep n}
    (ha : ∀ q, |a q| ≤ 1) (W : GateKinetic.Rep n) (v : ColumnSpace S n) :
    ‖columnMult S W (columnMult S a v)‖ ≤ ‖columnMult S W v‖ := by
  rw [columnMult_comm]
  exact norm_columnMult_le_of_abs_le ha _

open ColumnEngine GateKinetic in
/-- A one-tag crop with a gate and a radial cutoff bounded by one does not increase any
weighted pointwise column norm. -/
theorem crop_weighted_evaluation_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X : Cell} {width shift : ℝ} {Q : E.OneHoleShiftedExteriorForm g X width shift}
    {inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)}
    (s : ConormalInteriorStep (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj))
    {gate : Rep (spectators M l)} (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q)
    (hJ : s.J = gateMask Q inj d sym) (hg : ∀ q, |gate q| ≤ 1) (hχ : ∀ r, |s.χ r| ≤ 1)
    (W : Rep (spectators M l)) (w : Lp Q.Carrier 2 μ) :
    ∀ᵐ x ∂μ, ‖columnMult (Λ.supercell l hl) W (Q.evaluation (s.crop w x))‖ ≤
      ‖columnMult (Λ.supercell l hl) W (Q.evaluation (w x))‖ := by
  filter_upwards [s.crop_ae w] with x hx
  have e : Q.evaluation ((gateMask Q inj d sym).full (w x)) =
      columnMult (Λ.supercell l hl) gate (Q.evaluation (w x)) := gateMask_form Q inj d sym _
  rw [hx, Q.evaluation.map_smul_of_tower, hJ, e, ← gateCLM_apply W, ContinuousLinearMap.map_smul_of_tower,
    gateCLM_apply, norm_smul, Real.norm_eq_abs]
  calc |s.χ ‖x‖| * ‖columnMult (Λ.supercell l hl) W
        (columnMult (Λ.supercell l hl) gate (Q.evaluation (w x)))‖
      ≤ 1 * ‖columnMult (Λ.supercell l hl) W (Q.evaluation (w x))‖ :=
        mul_le_mul (hχ _) (norm_columnMult_weight_le hg W _) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

open ColumnEngine in
/-- Successive crops that do not increase a pointwise functional `N` do not increase it
together. -/
theorem foldl_crop_le {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    {G : AngularChartDomain F Q H n} (N : F → ℝ)
    (steps : List (ConormalInteriorStep G))
    (contract : ∀ s ∈ steps, ∀ w : Lp F 2 μ, ∀ᵐ x ∂μ, N (s.crop w x) ≤ N (w x))
    (u : Lp F 2 μ) :
    ∀ᵐ x ∂μ, N (steps.foldl (fun w s => s.crop w) u x) ≤ N (u x) := by
  induction steps generalizing u with
  | nil => exact .of_forall fun _ => le_rfl
  | cons s rest ih =>
    filter_upwards [ih (fun s' hs' => contract s' (.tail _ hs')) (s.crop u),
      contract s (.head _) u] with x h1 h2
    exact h1.trans h2

open ColumnEngine GateKinetic in
/-- Where its radial cutoff is one, a one-tag crop with a gate does not change the evaluation
under any multiplier in the plateau of the gate. -/
theorem crop_gate_evaluation_eq {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X : Cell} {width shift : ℝ} {Q : E.OneHoleShiftedExteriorForm g X width shift}
    {inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)}
    (s : ConormalInteriorStep (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj))
    {gate : Rep (spectators M l)} (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q)
    (hJ : s.J = gateMask Q inj d sym) {W : Rep (spectators M l)} (hplat : ∀ q, gate q * W q = W q)
    (w : Lp Q.Carrier 2 μ) :
    ∀ᵐ x ∂μ, s.χ ‖x‖ = 1 → columnMult (Λ.supercell l hl) W (Q.evaluation (s.crop w x)) =
      columnMult (Λ.supercell l hl) W (Q.evaluation (w x)) := by
  filter_upwards [s.crop_ae w] with x hx h1
  have e : Q.evaluation ((gateMask Q inj d sym).full (w x)) =
      columnMult (Λ.supercell l hl) gate (Q.evaluation (w x)) := gateMask_form Q inj d sym _
  rw [hx, h1, one_smul, hJ, e, columnMult_comm, GroundCell.columnMult_plateau hplat]

open ColumnEngine GateKinetic in
/-- Successive crops that preserve a pointwise functional `N` on a set preserve it together. -/
theorem foldl_crop_eq_on {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    {G : AngularChartDomain F Q H n} {Y : Type*} (P : Phys → Prop) (N : F → Y)
    (steps : List (ConormalInteriorStep G))
    (contract : ∀ s ∈ steps, ∀ w : Lp F 2 μ, ∀ᵐ x ∂μ, P x → N (s.crop w x) = N (w x))
    (u : Lp F 2 μ) :
    ∀ᵐ x ∂μ, P x → N (steps.foldl (fun w s => s.crop w) u x) = N (u x) := by
  induction steps generalizing u with
  | nil => exact .of_forall fun _ _ => rfl
  | cons s rest ih =>
    filter_upwards [ih (fun s' hs' => contract s' (.tail _ hs')) (s.crop u),
      contract s (.head _) u] with x h1 h2 hP
    exact (h1 hP).trans (h2 hP)

/-- Doubling scales: `2 * (2 ^ a * w) ≤ 2 ^ b * w` when `a < b`. -/
theorem two_mul_pow_scale_le {w : ℝ} (hw : 0 ≤ w) {a b : ℕ} (hab : a + 1 ≤ b) :
    2 * (2 ^ a * w) ≤ 2 ^ b * w := by
  have e : 2 * (2 ^ a * w) = 2 ^ (a + 1) * w := by rw [pow_succ]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) hw

open ColumnEngine GateKinetic in
/-- The construction needs rows only for the crop masks and the chosen energy gates.
Each crop mask must fix each energy gate. This also covers a final energy gate equal to
the mask at width `2 ^ (N + 1) * width`, which need not fix itself. -/
private theorem oneHole_conormal_tower_of_rows {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X : Cell} {width shift : ℝ} {Q : E.OneHoleShiftedExteriorForm g X width shift}
    {inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)} (hw : 0 < width)
    {r_row Z κ C₁ : ℝ} (hr : 0 < r_row) (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hC₁ : 0 ≤ C₁) {kTop : ℕ}
    (Zc : ℝ) (u : Lp Q.Carrier 2 μ)
    (du : Fin 3 → Lp (ColumnSpace (Λ.supercell l hl) (spectators M l)) 2 μ)
    (weak : HasHilbertWeakGradient
      ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp u)
      (fun j => du j))
    (R₀ : ℝ) (support : ∀ᵐ x ∂μ, x ∉ closedBall (0 : Phys) R₀ → u x = 0)
    (rows : ∀ w : ℝ, 2 * width ≤ w →
      ∃ R : OneTagPhysicalRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj)
          kTop (isOpen_ball (x := (0 : Phys)) (ε := r_row)) Z κ 0 C₁ 0 u,
        R.J = gateMask Q inj (oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l) X w)
          (oneHoleSmoothRep_perm X w (spectators M l)) ∧
        (∀ f, ∑ i, ‖R.A.derivative i f‖ ^ 2 = 2 * ∑ i, ∑ j,
          ‖columnMult (Λ.supercell l hl)
            ((oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l) X w).d i j)
            (Q.evaluation f)‖ ^ 2) ∧
        ∀ x ∈ ball (0 : Phys) r_row, ∀ p q, R.F₀.val x p q =
          2 * (E.oneHoleRegularFormPair g X Zc x (Q.evaluation p) (Q.evaluation q) +
            (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ))
    (N : ℕ) (egate : ℕ → Rep (spectators M l))
    (ed : ∀ j, FirstDerivatives (Λ.supercell l hl) (egate j))
    (esym : ∀ j (π : Equiv.Perm (Fin (spectators M l))) q, egate j (q ∘ π) = egate j q)
    (eplat : ∀ (i : Fin N) j q,
      oneHoleSmoothRep X (2 ^ ((i : ℕ) + 1) * width) (spectators M l) q * egate j q = egate j q)
    (erows : ∀ j,
      ∃ R : OneTagPhysicalRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj)
          kTop (isOpen_ball (x := (0 : Phys)) (ε := r_row)) Z κ 0 C₁ 0 u,
        R.J = gateMask Q inj (ed j) (esym j) ∧
        (∀ f, ∑ i, ‖R.A.derivative i f‖ ^ 2 = 2 * ∑ i, ∑ k,
          ‖columnMult (Λ.supercell l hl) ((ed j).d i k) (Q.evaluation f)‖ ^ 2) ∧
        ∀ x ∈ ball (0 : Phys) r_row, ∀ p q, R.F₀.val x p q =
          2 * (E.oneHoleRegularFormPair g X Zc x (Q.evaluation p) (Q.evaluation q) +
            (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ)) :
    ∃ (ρE : ℝ) (C : ConormalGraphFamily
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic N)
      (R : ℕ → OneTagPhysicalRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj)
          kTop (isOpen_ball (x := (0 : Phys)) (ε := r_row)) Z κ 0 C₁ 0 u),
      0 < ρE ∧ ρE ≤ r_row ∧ ρE * ((N : ℝ) + 1) = r_row ∧
      (∀ W : Rep (spectators M l), ∀ᵐ x ∂μ,
        ‖columnMult (Λ.supercell l hl) W (Q.evaluation ((C.level []).val.fst x))‖ ≤
          ‖columnMult (Λ.supercell l hl) W (Q.evaluation (u x))‖) ∧
      (∀ j, ∀ᵐ x ∂μ, ‖x‖ < ρE → (R j).J.value (Q.evaluation ((C.level []).val.fst x)) =
        (R j).J.value (Q.evaluation (u x))) ∧
      (∀ j, (R j).J = gateMask Q inj (ed j) (esym j)) ∧
      (∀ j f, ∑ i, ‖(R j).A.derivative i f‖ ^ 2 = 2 * ∑ i, ∑ k,
          ‖columnMult (Λ.supercell l hl) ((ed j).d i k) (Q.evaluation f)‖ ^ 2) ∧
      (∀ j, ∀ x ∈ ball (0 : Phys) r_row, ∀ p q, (R j).F₀.val x p q =
          2 * (E.oneHoleRegularFormPair g X Zc x (Q.evaluation p) (Q.evaluation q) +
            (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ)) ∧
      ∀ j, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (0 : Phys) ρE →
        ∀ f, tagFormRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic Z
          (fun x => (R j).F₀.val x + angularTransverseForm
            (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic
            (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).dy
            (R j).vel.derivative 0 κ)
          (C.level []).val.fst φ ((R j).J.full ((R j).J.full f)) = 0 := by
  have hN : (0 : ℝ) < 5 * ((N : ℝ) + 1) := by positivity
  refine (⟨_, rfl⟩ : ∃ h : ℝ, h = r_row / (5 * ((N : ℝ) + 1))).elim fun h hh_def => ?_
  have hh : 0 < h := by rw [hh_def]; exact div_pos hr hN
  have h5 : 5 * h * ((N : ℝ) + 1) = r_row := by
    rw [hh_def]; field_simp
  -- The last radius is the energy radius. Each earlier plateau contains every later ball.
  let β : ℕ → ℝ := fun i => r_row - 5 * h * i
  have hβ (i : ℕ) : β i ≤ r_row := sub_le_self _ (by positivity)
  have hβN : β N = 5 * h := by
    dsimp only [β]
    rw [← h5, mul_add, mul_one, add_sub_cancel_left]
  have gap {i j : ℕ} (hij : i < j) : β j ≤ β i - 5 * h := by
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    dsimp only [β]
    rw [sub_sub]
    apply sub_le_sub_left
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hij' (by positivity : 0 ≤ 5 * h)
  have h5r : 5 * h ≤ r_row := hβN.ge.trans (hβ N)
  have hβE (i : Fin N) : 5 * h ≤ β i - 5 * h := hβN.ge.trans (gap i.isLt)
  have hβpos (i : Fin N) : 0 < β i - 5 * h := lt_of_lt_of_le (by positivity : 0 < 5 * h) (hβE i)
  let wc : Fin N → ℝ := fun i => 2 ^ ((i : ℕ) + 1) * width
  have hwc (i : Fin N) : 2 * width ≤ wc i := by
    have := two_mul_pow_scale_le hw.le (a := 0) (b := (i : ℕ) + 1) (by omega)
    simpa using this
  choose Rc hRc using fun i : Fin N => rows (wc i) (hwc i)
  choose Re hRe using erows
  let steps := fun i : Fin N => (Rc i).cropStep hZ hκ le_rfl hC₁ le_rfl (hβ i) hh (hβpos i)
  have fields (i : Fin N) := (Rc i).cropStep_fields hZ hκ le_rfl hC₁ le_rfl (hβ i) hh (hβpos i)
  let gate (i : Fin N) := oneHoleSmoothRep X (wc i) (spectators M l)
  let d (i : Fin N) := oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l) X (wc i)
  have sym (i : Fin N) := oneHoleSmoothRep_perm X (wc i) (spectators M l)
  have hJs (i : Fin N) : (steps i).J = gateMask Q inj (d i) (sym i) :=
    (fields i).1.trans (hRc i).1
  have hUs (i : Fin N) : (steps i).U = ball 0 (β i) := (fields i).2.1
  have hχs (i : Fin N) : (steps i).χ =
      ConormalInteriorStep.variableRadialCut (β i - 5 * h) (β i - 3 * h) := (fields i).2.2.1
  have hFs (i : Fin N) : (steps i).F₀.val = (Rc i).F₀.val := (fields i).2.2.2.1
  have hrows (i : Fin N) : (steps i).Row u :=
    (Rc i).cropStep_row hZ hκ le_rfl hC₁ le_rfl (hβ i) hh (hβpos i)
  have plateau (i : Fin N) (x : Phys) (hx : ‖x‖ ≤ β i - 5 * h) : (steps i).χ ‖x‖ = 1 := by
    rw [hχs]
    exact ConormalInteriorStep.variableRadialCut_core (by linarith only [hh]) hx
  have core (i : Fin N) (x : Phys) (hx : ‖x‖ < 5 * h) : (steps i).χ ‖x‖ = 1 :=
    plateau i x (hx.le.trans (hβE i))
  have fixc (i j : Fin N) (hij : i < j) (q : SectorConfig (spectators M l)) :
      gate i q * gate j q = gate j q :=
    oneHoleSmoothRep_mul_of_scale X (w := wc i) (w' := wc j) (mul_pos (pow_pos two_pos _) hw)
      (two_mul_pow_scale_le hw.le (Nat.succ_le_succ (show (i : ℕ) < j from hij))) _ q
  have scalarc (i j : Fin N) (hij : i < j) : ∀ x ∈ (steps j).U, (steps i).χ ‖x‖ = 1 := by
    intro x hx
    rw [hUs] at hx
    exact plateau i x ((mem_ball_zero_iff.mp hx).le.trans (gap (show (i : ℕ) < j from hij)))
  have formulac (i : Fin N) : ∀ x ∈ (steps i).U, ∀ p q, (steps i).F₀.val x p q =
      2 * (E.oneHoleRegularFormPair g X Zc x (Q.evaluation p) (Q.evaluation q) +
        (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ) :=
    fun x hx p q => by
      rw [hUs] at hx
      rw [hFs]
      exact (hRc i).2.2 x (ball_subset_ball (hβ i) hx) p q
  -- `Exists.elim` rather than `obtain`: `cases` on this goal in this context times out.
  refine (oneHole_word_family steps gate d sym hJs fixc scalarc Zc κ formulac
    u du weak R₀ support hrows).elim fun C root => ?_
  refine ⟨5 * h, C, Re, by positivity, h5r, h5, ?_, ?_, fun j => (hRe j).1,
    fun j => (hRe j).2.1, fun j => (hRe j).2.2, ?_⟩
  · intro W
    rw [root]
    refine foldl_crop_le (fun v => ‖columnMult (Λ.supercell l hl) W (Q.evaluation v)‖)
      (List.ofFn steps) ?_ u
    intro s hs w
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    refine crop_weighted_evaluation_le (steps i) (d i) (sym i) (hJs i)
      (abs_oneHoleSmoothRep_le X (wc i) (spectators M l)) ?_ W w
    intro r
    rw [hχs]
    exact abs_variableRadialCut_le _ _ r
  · intro j
    rw [root]
    refine foldl_crop_eq_on (fun x : Phys => ‖x‖ < 5 * h)
      (fun v => (Re j).J.value (Q.evaluation v)) (List.ofFn steps) ?_ u
    intro s hs w
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    filter_upwards [crop_gate_evaluation_eq (steps i) (d i) (sym i) (hJs i) (eplat i j) w]
      with x hx hlt
    simp only [(hRe j).1, gateMask_value]
    exact hx (core i x hlt)
  intro j
  let t := (Re j).energyStep hZ hκ le_rfl hC₁ le_rfl hh h5r
  have nest : ∀ s ∈ List.ofFn steps, s.Nested t := by
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    refine oneHole_steps_nested (steps i) t (d i) (sym i) (ed j) (esym j)
      (hJs i) (hRe j).1 (eplat i j) ?_ Zc κ ?_
    · exact fun x hx => core i x (mem_ball_zero_iff.mp hx)
    · exact fun x hx p q => (hRe j).2.2 x (ball_subset_ball h5r hx) p q
  rw [root]
  exact ConormalInteriorStep.row_foldl_crop (List.ofFn steps) nest u
    ((Re j).energyStep_row hZ hκ le_rfl hC₁ le_rfl hh h5r)

open ColumnEngine GateKinetic in
/-- **The one-hole conormal tower with arbitrary energy gates.** Let `u` be a column with a
weak chart gradient, vanishing outside a ball, that has a physical row of order `kTop` on
`ball 0 r_row` for every symmetric gate in the plateau of the one-hole mask of width `width`,
with the regular chart form. Let `egate j` be symmetric gates in the plateau of the one-hole
mask of width `2 ^ (N + 1) * width`. Then for the word length `N`:
* the column cut by `N` nested crop steps (one-hole gates at widths `2 ^ (i + 1) * width`) has
  conormal graph families through order `N`, and for every spectator weight its weighted
  evaluation is pointwise at most that of `u`;
* on a ball `ball 0 ρE` inside `ball 0 r_row`, every energy pad mask sees the cut column as
  `u`, since the crop cutoffs are one there and the energy gates lie in the plateau of the
  crop gates;
* on that ball, the cut column satisfies the homogeneous row of the physical row with gate
  `egate j`, at its twice-masked tests, for every `j`. -/
theorem oneHole_conormal_tower_gates {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X : Cell} {width shift : ℝ} {Q : E.OneHoleShiftedExteriorForm g X width shift}
    {inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)} (hw : 0 < width)
    {r_row Z κ C₁ : ℝ} (hr : 0 < r_row) (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hC₁ : 0 ≤ C₁) {kTop : ℕ}
    (Zc : ℝ) (u : Lp Q.Carrier 2 μ)
    (du : Fin 3 → Lp (ColumnSpace (Λ.supercell l hl) (spectators M l)) 2 μ)
    (weak : HasHilbertWeakGradient
      ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp u)
      (fun j => du j))
    (R₀ : ℝ) (support : ∀ᵐ x ∂μ, x ∉ closedBall (0 : Phys) R₀ → u x = 0)
    (rows : ∀ (gate : Rep (spectators M l)) (d : FirstDerivatives (Λ.supercell l hl) gate)
      (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q),
      (∀ q, oneHoleSmoothRep X width (spectators M l) q * gate q = gate q) →
      ∃ R : OneTagPhysicalRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj)
          kTop (isOpen_ball (x := (0 : Phys)) (ε := r_row)) Z κ 0 C₁ 0 u,
        R.J = gateMask Q inj d sym ∧
        (∀ f, ∑ i, ‖R.A.derivative i f‖ ^ 2 = 2 * ∑ i, ∑ j,
          ‖columnMult (Λ.supercell l hl) (d.d i j) (Q.evaluation f)‖ ^ 2) ∧
        ∀ x ∈ ball (0 : Phys) r_row, ∀ p q, R.F₀.val x p q =
          2 * (E.oneHoleRegularFormPair g X Zc x (Q.evaluation p) (Q.evaluation q) +
            (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ))
    (N : ℕ) (egate : ℕ → Rep (spectators M l))
    (ed : ∀ j, FirstDerivatives (Λ.supercell l hl) (egate j))
    (esym : ∀ j (π : Equiv.Perm (Fin (spectators M l))) q, egate j (q ∘ π) = egate j q)
    (eplat : ∀ j q, oneHoleSmoothRep X (2 ^ (N + 1) * width) (spectators M l) q * egate j q =
      egate j q) :
    ∃ (ρE : ℝ) (C : ConormalGraphFamily
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic N)
      (R : ℕ → OneTagPhysicalRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj)
          kTop (isOpen_ball (x := (0 : Phys)) (ε := r_row)) Z κ 0 C₁ 0 u),
      0 < ρE ∧ ρE ≤ r_row ∧ ρE * ((N : ℝ) + 1) = r_row ∧
      (∀ W : Rep (spectators M l), ∀ᵐ x ∂μ,
        ‖columnMult (Λ.supercell l hl) W (Q.evaluation ((C.level []).val.fst x))‖ ≤
          ‖columnMult (Λ.supercell l hl) W (Q.evaluation (u x))‖) ∧
      (∀ j, ∀ᵐ x ∂μ, ‖x‖ < ρE → (R j).J.value (Q.evaluation ((C.level []).val.fst x)) =
        (R j).J.value (Q.evaluation (u x))) ∧
      (∀ j, (R j).J = gateMask Q inj (ed j) (esym j)) ∧
      (∀ j f, ∑ i, ‖(R j).A.derivative i f‖ ^ 2 = 2 * ∑ i, ∑ k,
          ‖columnMult (Λ.supercell l hl) ((ed j).d i k) (Q.evaluation f)‖ ^ 2) ∧
      (∀ j, ∀ x ∈ ball (0 : Phys) r_row, ∀ p q, (R j).F₀.val x p q =
          2 * (E.oneHoleRegularFormPair g X Zc x (Q.evaluation p) (Q.evaluation q) +
            (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ)) ∧
      ∀ j, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (0 : Phys) ρE →
        ∀ f, tagFormRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic Z
          (fun x => (R j).F₀.val x + angularTransverseForm
            (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic
            (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).dy
            (R j).vel.derivative 0 κ)
          (C.level []).val.fst φ ((R j).J.full ((R j).J.full f)) = 0 := by
  have hwtop0 : 2 * width ≤ 2 ^ (N + 1) * width := by
    have := two_mul_pow_scale_le hw.le (a := 0) (b := N + 1) (by omega)
    simpa using this
  refine oneHole_conormal_tower_of_rows hw hr hZ hκ hC₁ Zc u du weak R₀ support ?_ N
    egate ed esym ?_ ?_
  · intro w hww
    exact rows _ (oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l) X w)
      (oneHoleSmoothRep_perm X w (spectators M l)) (oneHoleSmoothRep_mul_of_scale X hw hww _)
  · intro i j
    have htop : 2 * (2 ^ ((i : ℕ) + 1) * width) ≤ 2 ^ (N + 1) * width :=
      two_mul_pow_scale_le hw.le (by have := i.isLt; omega)
    exact plateau_trans (oneHoleSmoothRep_mul_of_scale X (w := 2 ^ ((i : ℕ) + 1) * width)
      (mul_pos (pow_pos two_pos _) hw) htop _) (eplat j)
  · intro j
    exact rows (egate j) (ed j) (esym j)
      (plateau_trans (oneHoleSmoothRep_mul_of_scale X hw hwtop0 _) (eplat j))

end ThermalCrystals.Ground

import ThermalCrystals.Ground.TwoHoleTailYWordStep
import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftSplit

/-!
# The drift constant as a paid extra source (TL 2B physical)

At twice-masked tests the physical y-form is the y-quotient form of the frozen chart form plus the
constant `(c ζ) • driftForm` (`physical_yQuotient_agree_twice`). `ySource_constant_graph` splits
that constant off the y-sources as one graph source `Lc`, whose value at a chart-supported graph
point is the sum over the order-0 y-sources of `∫ B (p.1 x) (u_s x)`. This file bounds `Lc` at the
squared localized test in the form required by the extra source of `ConormalChartColumns.angular_energy_word_step`:

  `‖Lc t‖ ≤ Mc * (target mass)^{1/2} * Yc^{1/2}`.

* `constant_form_tail_bound` (generic): one order-0 pairing of a constant form `Bf` whose value at a
  twice-masked test obeys `‖Bf (J (J v)) q‖ ≤ M₁ ‖J v‖ ‖J₂ q‖ + M₂ ‖J v‖ ‖Wk q‖`. The test is fixed
  by the angular tail, so the column may be replaced by its tail; Cauchy–Schwarz gives the target
  mass times `driftMass` (the `J₂`-masked tail mass plus the `Wk` tail mass of the column).
* `constant_source_paid` (generic): the sum over `ySources word`, with
  `Mc = Σ_{ySources word} (M₁ + M₂)` and `Yc = driftYc` (the `driftMass` of the order-0 columns).
* `drift_constant_pointwise` (physical): for `Bf a w = (c ζ) driftCommutator a w`, with `|c| |h| ≤ 1`,
  the mask move `driftCommutator (J (J v)) q = driftCommutator (J v) (J₂ q) - driftCorr` and the
  bounds `drift_source_bound`, `driftCorr_bound` give the pointwise hypothesis with
  `M₁ = ζmax 4 Cη √3`, `M₂ = ζmax 12 Cη B`, `Wk = W ∘ kinetic`. Both are independent of `h`.
* `physical_drift_source_paid`: the two combined.

The correction enters the row with a minus sign; only its norm is bounded here, so the sign does
not matter. The factor `ζ` is part of `Bf`.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

namespace ConormalChartColumns

/-- Cauchy–Schwarz for an integrand bounded by two products of nonnegative `L²` functions. -/
theorem integral_two_pair_bound {φ : Phys → ℂ} {f₁ f₂ f₃ : Phys → ℝ} {M₁ M₂ : ℝ}
    (hM₁ : 0≤M₁) (hM₂ : 0≤M₂) (m₁ : MemLp f₁ 2 μ) (m₂ : MemLp f₂ 2 μ) (m₃ : MemLp f₃ 2 μ)
    (n₁ : ∀ x, 0≤f₁ x) (n₂ : ∀ x, 0≤f₂ x) (n₃ : ∀ x, 0≤f₃ x)
    (point : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M₁*(f₁ x*f₂ x) + M₂*(f₁ x*f₃ x)) :
    ‖∫ x : Phys, φ x‖ ≤ (M₁+M₂)*Real.sqrt (∫ x : Phys, (f₁ x)^2)*
      Real.sqrt ((∫ x : Phys, (f₂ x)^2) + ∫ x : Phys, (f₃ x)^2) := by
  have i₂ : Integrable (fun x => f₁ x*f₂ x) μ := m₁.integrable_mul m₂
  have i₃ : Integrable (fun x => f₁ x*f₃ x) μ := m₁.integrable_mul m₃
  have int : Integrable (fun x => M₁*(f₁ x*f₂ x) + M₂*(f₁ x*f₃ x)) μ :=
    (i₂.const_mul M₁).add (i₃.const_mul M₂)
  have c₂ := angular_integral_cauchy m₁ m₂ (.of_forall n₁) (.of_forall n₂)
  have c₃ := angular_integral_cauchy m₁ m₃ (.of_forall n₁) (.of_forall n₃)
  have p₂ : 0 ≤ ∫ x : Phys, (f₂ x)^2 := integral_nonneg fun x => sq_nonneg (f₂ x)
  have p₃ : 0 ≤ ∫ x : Phys, (f₃ x)^2 := integral_nonneg fun x => sq_nonneg (f₃ x)
  have s₂ : Real.sqrt (∫ x : Phys, (f₂ x)^2) ≤
      Real.sqrt ((∫ x : Phys, (f₂ x)^2) + ∫ x : Phys, (f₃ x)^2) := Real.sqrt_le_sqrt (by linarith)
  have s₃ : Real.sqrt (∫ x : Phys, (f₃ x)^2) ≤
      Real.sqrt ((∫ x : Phys, (f₂ x)^2) + ∫ x : Phys, (f₃ x)^2) := Real.sqrt_le_sqrt (by linarith)
  calc ‖∫ x : Phys, φ x‖ ≤ ∫ x : Phys, (M₁*(f₁ x*f₂ x) + M₂*(f₁ x*f₃ x)) :=
        norm_integral_le_of_norm_le int point
    _ = M₁*(∫ x : Phys, f₁ x*f₂ x) + M₂*∫ x : Phys, f₁ x*f₃ x := by
        rw [integral_add (i₂.const_mul M₁) (i₃.const_mul M₂), integral_const_mul, integral_const_mul]
    _ ≤ M₁*(Real.sqrt (∫ x : Phys, (f₁ x)^2)*Real.sqrt (∫ x : Phys, (f₂ x)^2)) +
          M₂*(Real.sqrt (∫ x : Phys, (f₁ x)^2)*Real.sqrt (∫ x : Phys, (f₃ x)^2)) :=
        add_le_add (mul_le_mul_of_nonneg_left c₂ hM₁) (mul_le_mul_of_nonneg_left c₃ hM₂)
    _ = M₁*Real.sqrt (∫ x : Phys, (f₁ x)^2)*Real.sqrt (∫ x : Phys, (f₂ x)^2) +
          M₂*Real.sqrt (∫ x : Phys, (f₁ x)^2)*Real.sqrt (∫ x : Phys, (f₃ x)^2) := by ring
    _ ≤ _ := two_term_le hM₁ hM₂ (Real.sqrt_nonneg _) s₂ s₃ le_rfl (Real.sqrt_nonneg _)

/-- The scalar algebra of the physical drift bound: with `|c| |h| ≤ 1` the factor `|h|` of the two
drift bounds is absorbed, and `ζ ≤ ζmax`. -/
theorem drift_pointwise_real {nc ζ ζmax t Cη B X Yd Nv Nq Wq D1 D2 : ℝ} (hct : nc*t ≤ 1)
    (hnc : 0≤nc) (ht : 0≤t) (hζ : 0≤ζ) (hζm : ζ≤ζmax) (hCη : 0≤Cη) (hB : 0≤B)
    (hX : 0≤X) (hXN : X≤Nv) (hY : 0≤Yd) (hYN : Yd≤Nq) (hW : 0≤Wq)
    (d1 : D1 ≤ 4*Cη*t*X*Real.sqrt 3*Yd)
    (d2 : D2 ≤ 4*Cη*t*X*Real.sqrt 3*(Real.sqrt 3*(B*Wq))) :
    nc*ζ*(D1+D2) ≤ ζmax*(4*Cη*Real.sqrt 3)*Nv*Nq + ζmax*(12*Cη*B)*Nv*Wq := by
  have s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have q0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hN : 0 ≤ Nv := hX.trans hXN
  have hNq : 0 ≤ Nq := hY.trans hYN
  have b1 : 4*Cη*t*X*Real.sqrt 3*Yd ≤ t*(4*Cη*Real.sqrt 3*(Nv*Nq)) := by
    have xy : X*Yd ≤ Nv*Nq := mul_le_mul hXN hYN hY hN
    have c0 : 0 ≤ t*(4*Cη*Real.sqrt 3) := mul_nonneg ht (mul_nonneg (mul_nonneg (by norm_num) hCη) q0)
    calc 4*Cη*t*X*Real.sqrt 3*Yd = t*(4*Cη*Real.sqrt 3)*(X*Yd) := by ring
      _ ≤ t*(4*Cη*Real.sqrt 3)*(Nv*Nq) := mul_le_mul_of_nonneg_left xy c0
      _ = t*(4*Cη*Real.sqrt 3*(Nv*Nq)) := by ring
  have b2 : 4*Cη*t*X*Real.sqrt 3*(Real.sqrt 3*(B*Wq)) ≤ t*(12*Cη*B*(Nv*Wq)) := by
    have xw : X*Wq ≤ Nv*Wq := mul_le_mul_of_nonneg_right hXN hW
    have c0 : 0 ≤ t*(12*Cη*B) := mul_nonneg ht (mul_nonneg (mul_nonneg (by norm_num) hCη) hB)
    calc 4*Cη*t*X*Real.sqrt 3*(Real.sqrt 3*(B*Wq))
        = 4*Cη*t*X*(Real.sqrt 3*Real.sqrt 3)*(B*Wq) := by ring
      _ = t*(12*Cη*B)*(X*Wq) := by rw [s3]; ring
      _ ≤ t*(12*Cη*B)*(Nv*Wq) := mul_le_mul_of_nonneg_left xw c0
      _ = t*(12*Cη*B*(Nv*Wq)) := by ring
  have P : 0 ≤ 4*Cη*Real.sqrt 3*(Nv*Nq) + 12*Cη*B*(Nv*Wq) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCη) q0) (mul_nonneg hN hNq))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCη) hB) (mul_nonneg hN hW))
  have hD : D1 + D2 ≤ t*(4*Cη*Real.sqrt 3*(Nv*Nq) + 12*Cη*B*(Nv*Wq)) :=
    calc D1 + D2 ≤ t*(4*Cη*Real.sqrt 3*(Nv*Nq)) + t*(12*Cη*B*(Nv*Wq)) :=
          add_le_add (d1.trans b1) (d2.trans b2)
      _ = t*(4*Cη*Real.sqrt 3*(Nv*Nq) + 12*Cη*B*(Nv*Wq)) := by ring
  have tn : nc*t*(4*Cη*Real.sqrt 3*(Nv*Nq) + 12*Cη*B*(Nv*Wq)) ≤
      1*(4*Cη*Real.sqrt 3*(Nv*Nq) + 12*Cη*B*(Nv*Wq)) := mul_le_mul_of_nonneg_right hct P
  calc nc*ζ*(D1+D2) ≤ nc*ζ*(t*(4*Cη*Real.sqrt 3*(Nv*Nq) + 12*Cη*B*(Nv*Wq))) :=
        mul_le_mul_of_nonneg_left hD (mul_nonneg hnc hζ)
    _ = ζ*(nc*t*(4*Cη*Real.sqrt 3*(Nv*Nq) + 12*Cη*B*(Nv*Wq))) := by ring
    _ ≤ ζ*(1*(4*Cη*Real.sqrt 3*(Nv*Nq) + 12*Cη*B*(Nv*Wq))) := mul_le_mul_of_nonneg_left tn hζ
    _ ≤ ζmax*(1*(4*Cη*Real.sqrt 3*(Nv*Nq) + 12*Cη*B*(Nv*Wq))) :=
        mul_le_mul_of_nonneg_right hζm (by rw [one_mul]; exact P)
    _ = ζmax*(4*Cη*Real.sqrt 3)*Nv*Nq + ζmax*(12*Cη*B)*Nv*Wq := by ring

section generic

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

omit [CompleteSpace F] in
/-- A sesquilinear form is real-homogeneous in its first slot. -/
theorem form_realSmul_left (L : F →L⋆[ℂ] F →L[ℂ] ℂ) (r : ℝ) (a b : F) : L (r • a) b = r • L a b := by
  simp [← Complex.coe_smul]

omit [CompleteSpace F] in
/-- **The pointwise bound at the squared test.** If the constant form satisfies
`‖Bf (J (J v)) q‖ ≤ M₁ ‖J v‖ ‖J₂ q‖ + M₂ ‖J v‖ ‖Wk q‖`, then at the test `r² J (J v)` the pairing
is bounded by the products of the singly weighted masks. -/
theorem smul_sq_pair_bound (Bf : F →L⋆[ℂ] F →L[ℂ] ℂ) (J J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] G) {M₁ M₂ : ℝ}
    (pt : ∀ v q, ‖Bf (J (J v)) q‖ ≤ M₁*‖J v‖*‖J₂ q‖ + M₂*‖J v‖*‖Wk q‖) (r : ℝ) (v q : F) :
    ‖Bf (r^2 • J (J v)) q‖ ≤ M₁*(‖r • J v‖*‖r • J₂ q‖) + M₂*(‖r • J v‖*‖r • Wk q‖) := by
  rw [form_realSmul_left Bf (r^2) (J (J v)) q]
  simp only [norm_smul, Real.norm_eq_abs]
  have e : |r^2| = |r| * |r| := by rw [abs_pow, sq]
  rw [e]
  have h0 : 0 ≤ |r| * |r| := mul_nonneg (abs_nonneg r) (abs_nonneg r)
  calc |r| * |r| * ‖Bf (J (J v)) q‖ ≤ |r| * |r| * (M₁*‖J v‖*‖J₂ q‖ + M₂*‖J v‖*‖Wk q‖) :=
        mul_le_mul_of_nonneg_left (pt v q) h0
    _ = M₁*(|r| * ‖J v‖*(|r| * ‖J₂ q‖)) + M₂*(|r| * ‖J v‖*(|r| * ‖Wk q‖)) := by ring

/-- The mass paid by one order-0 pairing with the column `p`: its `J₂`-masked tail mass and its
`Wk` tail mass, both with the weight of the target. -/
def driftMass (J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] G) (χ : ℝ → ℝ) (a δ : ℝ) (k : ℕ) (p : Lp F 2 μ) : ℝ :=
  (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J₂ (angularTail k p x)‖^2) +
    ∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • Wk (angularTail k p x)‖^2

theorem driftMass_nonneg (J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] G) (χ : ℝ → ℝ) (a δ : ℝ) (k : ℕ)
    (p : Lp F 2 μ) : 0 ≤ driftMass J₂ Wk χ a δ k p :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

/-- **One order-0 pairing of a constant form at the squared test.** The test `w` is
`(w_a χ)² J (J (E_k t))`, so it is fixed by the angular tail and the constant form pairs it only
with the tail of the column `p`. The pointwise bound and Cauchy–Schwarz give the target mass times
`driftMass` of the column. -/
theorem constant_form_tail_bound (k : ℕ) {a δ M₁ M₂ : ℝ} (ha : 0≤a) (hδ : 0<δ) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂)
    (Bf : F →L⋆[ℂ] F →L[ℂ] ℂ) (J J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] G)
    (pt : ∀ v q, ‖Bf (J (J v)) q‖ ≤ M₁*‖J v‖*‖J₂ q‖ + M₂*‖J v‖*‖Wk q‖)
    (χ : ℝ → ℝ) (hχ : MemLp (fun x : Phys => χ ‖x‖) ⊤ μ) (w t p : Lp F 2 μ)
    (test : ⇑w =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖)^2 • J (J (angularTail k t x))) :
    ‖∫ x : Phys, Bf (w x) (p x)‖ ≤ (M₁+M₂)*
      Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k t x)‖^2)*
      Real.sqrt (driftMass J₂ Wk χ a δ k p) := by
  have m : MemLp (fun x : Phys => angularWeight a δ ‖x‖*χ ‖x‖) ⊤ μ :=
    (memLp_top_physicalAngularWeight ha hδ).mul hχ
  have h₁ : MemLp (fun x : Phys => (angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k t x)) 2 μ :=
    m.smul (r:=2) (J.comp_memLp (angularTail k t))
  have h₂ : MemLp (fun x : Phys => (angularWeight a δ ‖x‖*χ ‖x‖) • J₂ (angularTail k p x)) 2 μ :=
    m.smul (r:=2) (J₂.comp_memLp (angularTail k p))
  have h₃ : MemLp (fun x : Phys => (angularWeight a δ ‖x‖*χ ‖x‖) • Wk (angularTail k p x)) 2 μ :=
    m.smul (r:=2) (Wk.comp_memLp (angularTail k p))
  have fixed : angularTail k w = w :=
    angularTail_fixed_of_radial k t w (J.comp J) (fun r => (angularWeight a δ r*χ r)^2) test
  have ca : ∀ v : Lp F 2 μ, (∫ x : Phys, Bf (w x) (v x)) = inner ℂ w ((chartFormOperator Bf).compLp v) := by
    intro v
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(chartFormOperator Bf).coeFn_compLp v] with x hx
    rw [hx, chartFormOperator_pair]
  have frozen : (∫ x : Phys, Bf (w x) (p x)) = ∫ x : Phys, Bf (w x) (angularTail k p x) := by
    rw [ca, ca]
    calc _ = inner ℂ (angularTail k w) ((chartFormOperator Bf).compLp p) := by rw [fixed]
         _ = _ := by rw [inner_angularTail_left, angularTail_compLp_between]
  have point : ∀ᵐ x ∂μ, ‖Bf (w x) (angularTail k p x)‖ ≤
      M₁*(‖(angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k t x)‖*
        ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J₂ (angularTail k p x)‖) +
      M₂*(‖(angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k t x)‖*
        ‖(angularWeight a δ ‖x‖*χ ‖x‖) • Wk (angularTail k p x)‖) := by
    filter_upwards [test] with x ew
    rw [ew]
    exact smul_sq_pair_bound Bf J J₂ Wk pt _ _ _
  rw [frozen]
  exact integral_two_pair_bound (φ := fun x => Bf (w x) (angularTail k p x)) hM₁ hM₂
    h₁.norm h₂.norm h₃.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) point

/-- The paid mass of the constant source: `driftMass` of the columns of the order-0 y-sources. -/
def driftYc (J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] G) (χ : ℝ → ℝ) (a δ : ℝ) (k : ℕ)
    (word : List ConormalGenerator) (col : List ConormalGenerator → Lp F 2 μ) : ℝ :=
  ((ySources word).map (fun s => if sourceFormWord s = [] then
    driftMass J₂ Wk χ a δ k (col s.column) else 0)).sum

/-- Probe: for the empty word the only y-source is the order-0 pairing with the root column, so
`driftYc` is the `driftMass` of that column. -/
theorem driftYc_nil (J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] G) (χ : ℝ → ℝ) (a δ : ℝ) (k : ℕ)
    (col : List ConormalGenerator → Lp F 2 μ) :
    driftYc J₂ Wk χ a δ k [] col = driftMass J₂ Wk χ a δ k (col []) := by
  show (([⟨1, .coefficient [], []⟩] : List ConormalWordSource).map (fun s => if sourceFormWord s = [] then
    driftMass J₂ Wk χ a δ k (col s.column) else 0)).sum = _
  rw [List.map_singleton, List.sum_singleton]
  exact if_pos rfl

/-- **The constant y-source is paid.** Let `Lc` be the graph source of a constant form `Bf` split
off the y-sources (`ySource_constant_graph`: on chart-supported graph points it is the sum of the
order-0 pairings `∫ Bf (p.1 x) (u_s x)`). If `Bf` obeys the pointwise twice-masked bound, then at
the squared localized test of the target column `u`

  `‖Lc t‖ ≤ Mc * (target mass)^{1/2} * (driftYc)^{1/2}`,  `Mc = Σ_{ySources word} (M₁ + M₂)`.

This is the extra-source hypothesis of `ConormalChartColumns.angular_energy_word_step` (with `J := J.full`). -/
theorem constant_source_paid {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (word : List ConormalGenerator) (col : List ConormalGenerator → Lp F 2 μ) {U : Set Phys}
    (Bf : F →L⋆[ℂ] F →L[ℂ] ℂ) (Lc : ProductChartGraph 3 F H →L⋆[ℂ] ℂ)
    (hLc : ∀ p : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x∉U → p.1 x=0) →
      Lc p = ((ySources word).map (fun s => s.factor • (if sourceFormWord s = [] then
        ∫ x : Phys, Bf (p.1 x) (col s.column x) else 0))).sum)
    (J J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] G) {M₁ M₂ : ℝ} (hM₁ : 0≤M₁) (hM₂ : 0≤M₂)
    (pt : ∀ v q, ‖Bf (J (J v)) q‖ ≤ M₁*‖J v‖*‖J₂ q‖ + M₂*‖J v‖*‖Wk q‖)
    (k : ℕ) {a δ : ℝ} (ha : 0≤a) (hδ : 0<δ)
    (χ : ℝ → ℝ) (hχ : MemLp (fun x : Phys => χ ‖x‖) ⊤ μ) {radius : ℝ} (vanish : ∀ r>radius, χ r=0)
    (inside : closedBall (0:Phys) radius ⊆ U) (u : Lp F 2 μ) (t : ProductChartGraph 3 F H)
    (test : ⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖)^2 • J (J (angularTail k u x))) :
    ‖Lc t‖ ≤ ((ySources word).map (fun _ => M₁+M₂)).sum*
      Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k u x)‖^2)*
      Real.sqrt (driftYc J₂ Wk χ a δ k word col) := by
  have off : ∀ᵐ x ∂μ, x∉U → t.1 x=0 := by
    filter_upwards [test] with x hx out
    have hrx : radius<‖x‖ := lt_of_not_ge fun h => out (inside (mem_closedBall_zero_iff.mpr h))
    rw [hx,vanish _ hrx]
    simp
  have per : ∀ s ∈ ySources word,
      ‖s.factor • (if sourceFormWord s = [] then ∫ x : Phys, Bf (t.1 x) (col s.column x) else 0)‖ ≤
        (M₁+M₂)*Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k u x)‖^2)*
          Real.sqrt (if sourceFormWord s = [] then driftMass J₂ Wk χ a δ k (col s.column) else 0) := by
    intro s hs
    obtain ⟨hf, _⟩ := ySources_shape word s hs
    rw [hf, one_smul]
    by_cases h0 : sourceFormWord s = []
    · simp only [if_pos h0]
      exact constant_form_tail_bound k ha hδ hM₁ hM₂ Bf J J₂ Wk pt χ hχ t.1 u (col s.column) test
    · simp only [if_neg h0, norm_zero, Real.sqrt_zero, mul_zero, le_refl]
  have hY : ∀ s ∈ ySources word,
      0 ≤ (if sourceFormWord s = [] then driftMass J₂ Wk χ a δ k (col s.column) else 0) := by
    intro s _
    split_ifs
    · exact driftMass_nonneg J₂ Wk χ a δ k _
    · exact le_rfl
  rw [hLc t off]
  exact (list_sum_norm_le _ _ _ per).trans (list_sum_sqrt_le _ (fun _ => M₁+M₂)
    (fun s => if sourceFormWord s = [] then driftMass J₂ Wk χ a δ k (col s.column) else 0) _
    (fun _ _ => add_nonneg hM₁ hM₂) hY)

end generic

end ConormalChartColumns

namespace TransverseDomain

section typed

variable {F V : Type*} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Keep Lp and graph-test elaboration at the abstract Hilbert-space boundary. -/
def DriftPointwise (Bf : F →L⋆[ℂ] F →L[ℂ] ℂ) (J J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] V)
    (ζmax Cη B : ℝ) : Prop :=
  ∀ v q, ‖Bf (J (J v)) q‖ ≤ (ζmax*(4*Cη*Real.sqrt 3))*‖J v‖*‖J₂ q‖ +
    (ζmax*(12*Cη*B))*‖J v‖*‖Wk q‖

private theorem drift_complex_le {c ζ ζmax t Cη B X Yd Nv Nq Wq : ℝ} {z z₁ z₂ : ℂ}
    (hct : |c| * t ≤ 1) (ht : 0 ≤ t) (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax)
    (hCη : 0 ≤ Cη) (hB : 0 ≤ B) (hX : 0 ≤ X) (hXN : X ≤ Nv)
    (hY : 0 ≤ Yd) (hYN : Yd ≤ Nq) (hW : 0 ≤ Wq)
    (e : z = ((c:ℂ)*ζ) * (z₁ - z₂))
    (d1 : ‖z₁‖ ≤ 4*Cη*t*X*Real.sqrt 3*Yd)
    (d2 : ‖z₂‖ ≤ 4*Cη*t*X*Real.sqrt 3*(Real.sqrt 3*(B*Wq))) :
    ‖z‖ ≤ ζmax*(4*Cη*Real.sqrt 3)*Nv*Nq + ζmax*(12*Cη*B)*Nv*Wq := by
  have nz : ‖((c:ℂ)*ζ)‖ = |c| * ζ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hζ]
  have key := ConormalChartColumns.drift_pointwise_real hct (abs_nonneg c) ht hζ hζm
    hCη hB hX hXN hY hYN hW d1 d2
  rw [e, norm_mul, nz]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (mul_nonneg (abs_nonneg c) hζ)).trans key

variable [CompleteSpace F]

def DriftPayment (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Bf : F →L⋆[ℂ] F →L[ℂ] ℂ) (J J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] V)
    (ζmax Cη B : ℝ) : Prop :=
  ∀ (word : List ConormalGenerator) (col : List ConormalGenerator → Lp F 2 μ)
    {U : Set Phys} (Lc : ProductChartGraph 3 F H →L⋆[ℂ] ℂ),
    (∀ p : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x∉U → p.1 x=0) →
      Lc p = ((ySources word).map (fun s => s.factor •
        (if ConormalChartColumns.sourceFormWord s = [] then
          ∫ x : Phys, Bf (p.1 x) (col s.column x) else 0))).sum) →
    ∀ (k : ℕ) {a δ : ℝ}, 0 ≤ a → 0 < δ → ∀ (χ : ℝ → ℝ),
      MemLp (fun x : Phys => χ ‖x‖) ⊤ μ → ∀ {radius : ℝ}, (∀ r > radius, χ r = 0) →
      closedBall (0:Phys) radius ⊆ U → ∀ (u : Lp F 2 μ) (t : ProductChartGraph 3 F H),
      (⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖)^2 • J (J (angularTail k u x))) →
      ‖Lc t‖ ≤ ((ySources word).map (fun _ => ζmax*(4*Cη*Real.sqrt 3) + ζmax*(12*Cη*B))).sum*
        Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k u x)‖^2)*
        Real.sqrt (ConormalChartColumns.driftYc J₂ Wk χ a δ k word col)

private theorem drift_payment_of_pointwise {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Bf : F →L⋆[ℂ] F →L[ℂ] ℂ)
    (J J₂ : F →L[ℂ] F) (Wk : F →L[ℂ] V) {ζmax Cη B : ℝ}
    (hζmax : 0 ≤ ζmax) (hCη : 0 ≤ Cη) (hB : 0 ≤ B)
    (pt : DriftPointwise Bf J J₂ Wk ζmax Cη B) :
    DriftPayment H Bf J J₂ Wk ζmax Cη B := by
  have hM₁ : 0 ≤ ζmax*(4*Cη*Real.sqrt 3) :=
    mul_nonneg hζmax (mul_nonneg (mul_nonneg (by norm_num) hCη) (Real.sqrt_nonneg 3))
  have hM₂ : 0 ≤ ζmax*(12*Cη*B) := mul_nonneg hζmax (mul_nonneg (mul_nonneg (by norm_num) hCη) hB)
  intro word col U Lc hLc k a δ ha hδ χ hχ radius vanish inside u t test
  exact ConormalChartColumns.constant_source_paid word col Bf Lc hLc J J₂ Wk
    hM₁ hM₂ pt k ha hδ χ hχ vanish inside u t test

end typed

universe v

variable {Q : Type*} {K : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "volY" => (volume : Measure Phys)

section drift

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
  (η : Phys → ℝ) (h : Phys)
  (sη' : ContDiff ℝ ∞ (fun y => η (y-h))) (cη' : HasCompactSupport (fun y => η (y-h)))

variable [TopologicalSpace.SeparableSpace K]

local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- **The physical pointwise bound.** For the constant form `Bf a w = (c ζ) driftCommutator a w`
with `|c| |h| ≤ 1`, `0 ≤ ζ ≤ ζmax`, `|η| ≤ Cη`, masks `J`, `J₂` moved by the drift commutators
(`driftComm_mask_value` for physical masks) and the transverse derivatives of `J₂` dominated by a
wider kinetic operator `W`:

  `‖Bf (J (J v)) q‖ ≤ ζmax 4 Cη √3 ‖J v‖ ‖J₂ q‖ + ζmax 12 Cη B ‖J v‖ ‖W (kinetic q)‖`.

The mask move `driftCommutator_twiceMasked` writes the twice-masked commutator as
`driftCommutator (J v) (J₂ q) - driftCorr`; the graph norm (`dyle`, from `chart_norming`) bounds
`(Σ_j ‖∂_j (J v)‖²)^{1/2}` and `(Σ_i ‖∂_i (J₂ q)‖²)^{1/2}` by `‖J v‖` and `‖J₂ q‖`. -/
theorem drift_constant_pointwise {c ζ ζmax Cη B : ℝ} (hch : |c| * ‖h‖ ≤ 1) (hζ : 0≤ζ) (hζm : ζ≤ζmax)
    (hη : ∀ y, |η y| ≤ Cη) (hB : 0≤B)
    (dyle : ∀ f : graph (embed E mY), ∑ i, ‖(supportedChart E inj mY).dy i f‖^2 ≤ ‖f‖^2)
    (J J₂ : (supportedChart E inj mY).Mask) (W : Lp K 2 volY →L[ℂ] Lp K 2 volY)
    (move : ∀ i u, driftComm _ (cutMul _ sη' cη') (-h) i (J.value u) =
      J₂.value (driftComm _ (cutMul _ sη' cη') (-h) i u))
    (pad : ∀ i v, ‖J₂.derivative i v‖ ≤ B * ‖W v‖)
    (Bf : graph (embed E mY) →L⋆[ℂ] graph (embed E mY) →L[ℂ] ℂ)
    (hBf : ∀ a w, Bf a w = ((c:ℂ)*ζ) * driftCommutator E inj mY η h sη' cη' a w)
    : DriftPointwise (F := ↥(graph (embed E mY))) (V := Lp K 2 volY)
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q mY)) (K := K) (embed E mY))
      Bf J.full J₂.full (W.comp (supportedChart E inj mY).kinetic) ζmax Cη B := by
  intro v q
  have hCη : 0 ≤ Cη := (abs_nonneg _).trans (hη 0)
  have e : Bf (J.full (J.full v)) q = ((c:ℂ)*ζ) *
      (driftCommutator E inj mY η h sη' cη' (J.full v) (J₂.full q) -
        driftCorr E inj mY η h sη' cη' J J₂ v q) :=
    (hBf _ _).trans (congrArg (fun z => ((c:ℂ)*ζ) * z)
      (driftCommutator_twiceMasked E inj mY η h sη' cη' J J₂ move v q))
  have d1 := drift_source_bound E inj mY η h sη' cη' hη (J.full v) (J₂.full q)
  have d2 := driftCorr_bound E inj mY η h sη' cη' hη hB J J₂ W pad v q
  have r1 : Real.sqrt (∑ j, ‖(supportedChart E inj mY).dy j (J.full v)‖^2) ≤ ‖J.full v‖ :=
    (Real.sqrt_le_sqrt (dyle (J.full v))).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have r2 : Real.sqrt (∑ i, ‖(supportedChart E inj mY).dy i (J₂.full q)‖^2) ≤ ‖J₂.full q‖ :=
    (Real.sqrt_le_sqrt (dyle (J₂.full q))).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact drift_complex_le hch (norm_nonneg h) hζ hζm hCη hB (Real.sqrt_nonneg _) r1
    (Real.sqrt_nonneg _) r2 (norm_nonneg (W ((supportedChart E inj mY).kinetic q))) e d1 d2

/-- **The physical drift constant is paid.** `constant_source_paid` for the physical constant
form `Bf = (c ζ) driftCommutator` on the energy graph, with the pointwise bound
`drift_constant_pointwise`. Constants:

  `Mc = Σ_{ySources word} (ζmax 4 Cη √3 + ζmax 12 Cη B)`,
  `Yc = driftYc J₂.full (W ∘ kinetic) χ a δ k word col`,

both independent of the shift `h` once `B` (the domination of the shifted mask derivatives by
`W`) is. -/
theorem physical_drift_source_paid {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {c ζ ζmax Cη B : ℝ} (hch : |c| * ‖h‖ ≤ 1) (hζ : 0≤ζ) (hζm : ζ≤ζmax)
    (hη : ∀ y, |η y| ≤ Cη) (hB : 0≤B)
    (dyle : ∀ f : graph (embed E mY), ∑ i, ‖(supportedChart E inj mY).dy i f‖^2 ≤ ‖f‖^2)
    (J J₂ : (supportedChart E inj mY).Mask) (W : Lp K 2 volY →L[ℂ] Lp K 2 volY)
    (move : ∀ i u, driftComm _ (cutMul _ sη' cη') (-h) i (J.value u) =
      J₂.value (driftComm _ (cutMul _ sη' cη') (-h) i u))
    (pad : ∀ i v, ‖J₂.derivative i v‖ ≤ B * ‖W v‖)
    (Bf : graph (embed E mY) →L⋆[ℂ] graph (embed E mY) →L[ℂ] ℂ)
    (hBf : ∀ a w, Bf a w = ((c:ℂ)*ζ) * driftCommutator E inj mY η h sη' cη' a w)
    : DriftPayment (F := ↥(graph (embed E mY))) (V := Lp K 2 volY)
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q mY)) (K := K) (embed E mY))
      H Bf J.full J₂.full (W.comp (supportedChart E inj mY).kinetic) ζmax Cη B :=
  drift_payment_of_pointwise (F := ↥(graph (embed E mY))) (V := Lp K 2 volY)
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q mY)) (K := K) (embed E mY))
    Bf J.full J₂.full (W.comp (supportedChart E inj mY).kinetic)
    (hζ.trans hζm) ((abs_nonneg _).trans (hη 0)) hB
    (drift_constant_pointwise E inj mY η h sη' cη' hch hζ hζm hη hB dyle J J₂ W move pad Bf hBf)

end drift

end TransverseDomain

end ThermalCrystals.Ground.ColumnEngine

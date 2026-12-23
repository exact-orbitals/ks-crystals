module

public import ThermalCrystals.Ground.JetBound
public import ThermalCrystals.Ground.TailHardy
public import ThermalCrystals.Ground.LiftDifferenceRecovery
public import ThermalCrystals.Ground.AngularDirichlet

/-! # The angular tails are bounded on Sobolev spaces

The high angular part `angularTail d` commutes with the Laplacian. A square-integrable column with
a square-integrable Laplacian has square-integrable second derivatives
(`HasWeakLaplacian.second`). By induction on the order, `angularTail d` is bounded on the columns
with derivatives up to any order (`DerivativesBounded.tail`), and the tails of a two-tag
column are bounded on local Sobolev spaces (`exists_regionTail_bound`).
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section Real

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {i j : Fin n} {f g u v w : Column n H}

/-- The derivative is closed. -/
theorem HasCoordinateDerivative.closed {ι : Type*} {l : Filter ι} [l.NeBot] {a b : ι → Column n H}
    (h : ∀ t, HasCoordinateDerivative i (a t) (b t)) (ha : Tendsto a l (𝓝 f))
    (hb : Tendsto b l (𝓝 g)) : HasCoordinateDerivative i f g := by
  refine .of_inner fun θ θ' hθ => ?_
  have left : Tendsto (fun t => inner ℝ (b t) θ) l (𝓝 (inner ℝ g θ)) :=
    Filter.Tendsto.inner (𝕜 := ℝ) hb tendsto_const_nhds
  have right : Tendsto (fun t => -inner ℝ (a t) θ') l (𝓝 (-inner ℝ f θ')) :=
    (Filter.Tendsto.inner (𝕜 := ℝ) ha tendsto_const_nhds).neg
  exact tendsto_nhds_unique (left.congr fun t => (h t).inner_eq_neg hθ) right

private theorem tendsto_neg_punctured : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using ((continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds), ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := ({0}ᶜ : Set ℝ))] with t ht
  exact neg_ne_zero.mpr ht

private theorem inner_difference (i : Fin n) (t : ℝ) (u v : Column n H) :
    inner ℝ (coordinateDifference i t u) v = -inner ℝ u (coordinateDifference i (-t) v) :=
  difference_adjoint _ t u v

/-- A column with bounded difference quotients has a derivative. -/
theorem exists_derivative_of_bounded {C : ℝ} (bound : ∀ t, ‖coordinateDifference i t f‖ ≤ C) :
    ∃ g, HasCoordinateDerivative i f g ∧ ‖g‖ ≤ C := by
  obtain ⟨g, hg, test⟩ := bounded_tested_limit (F := 𝓝[≠] (0:ℝ))
    (fun t => coordinateDifference i t f) C (.of_forall bound)
  refine ⟨g, .of_inner fun θ θ' hθ => ?_, hg⟩
  rw [real_inner_comm]
  refine test (innerSL ℝ θ) _ ?_
  have lim : Tendsto (fun t => -inner ℝ f (coordinateDifference i (-t) θ)) (𝓝[≠] 0)
      (𝓝 (-inner ℝ f θ')) :=
    (Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds (hθ.comp tendsto_neg_punctured)).neg
  refine lim.congr fun t => ?_
  rw [← inner_difference, real_inner_comm]
  rfl

/-! ## Columns with a square-integrable Laplacian -/

/-- `W` is the gradient of `w`, and `g` is its weak Laplacian. -/
structure HasWeakLaplacian (w : Column n H) (W : Fin n → Column n H) (g : Column n H) : Prop where
  gradient : ∀ i, HasCoordinateDerivative i w (W i)
  pair : ∀ (v : Column n H) (V : Fin n → Column n H), (∀ i, HasCoordinateDerivative i v (V i)) →
    ∑ i, inner ℝ (W i) (V i) = -inner ℝ g v

variable {W : Fin n → Column n H}

/-- The second derivatives are bounded by the Laplacian. -/
theorem HasWeakLaplacian.second (h : HasWeakLaplacian w W g) (i j : Fin n) :
    ∃ g', HasCoordinateDerivative j (W i) g' ∧ ‖g'‖ ≤ ‖g‖ := by
  refine exists_derivative_of_bounded fun t => ?_
  set D := coordinateDifference (H := H) j t with hD
  set S := ∑ k, ‖D (W k)‖ ^ 2 with hS
  have single (k) : ‖D (W k)‖ ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun k => ‖D (W k)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have test := h.pair (coordinateDifference j (-t) (D w))
    (fun k => coordinateDifference j (-t) (D (W k)))
    fun k => ((h.gradient k).difference j t).difference j (-t)
  have energy : S = inner ℝ g (coordinateDifference j (-t) (D w)) := by
    rw [← neg_neg (inner ℝ g _), ← test, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← inner_difference, real_inner_self_eq_norm_sq]
  have le : S ≤ ‖g‖ * ‖D (W j)‖ := by
    rw [energy]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((h.gradient j).difference j t).norm_difference_le (-t)
  have rootS : Real.sqrt S ≤ ‖g‖ := by
    have hj : ‖D (W j)‖ ≤ Real.sqrt S := Real.le_sqrt_of_sq_le (single j)
    have sq : Real.sqrt S * Real.sqrt S ≤ ‖g‖ * Real.sqrt S := by
      rw [Real.mul_self_sqrt hS₀]
      exact le.trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
    rcases (Real.sqrt_nonneg S).eq_or_lt with zero | pos
    · rw [← zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right sq pos
  exact (Real.le_sqrt_of_sq_le (single i)).trans rootS

/-- The derivatives of a column with a differentiable Laplacian. -/
theorem HasWeakLaplacian.derivative (h : HasWeakLaplacian w W g) {W' : Fin n → Column n H}
    {g' : Column n H} (hW : ∀ i, HasCoordinateDerivative j (W i) (W' i))
    (hg : HasCoordinateDerivative j g g') : HasWeakLaplacian (W j) W' g' := by
  refine ⟨fun i => .closed (l := 𝓝[≠] (0:ℝ)) (fun t => (h.gradient i).difference j t)
    (h.gradient j) (hW i), fun v V hV => ?_⟩
  have left : Tendsto (fun t => ∑ i, inner ℝ (coordinateDifference j t (W i)) (V i)) (𝓝[≠] 0)
      (𝓝 (∑ i, inner ℝ (W' i) (V i))) :=
    tendsto_finsetSum _ fun i _ => Filter.Tendsto.inner (𝕜 := ℝ) (hW i) tendsto_const_nhds
  have right : Tendsto (fun t => -inner ℝ (coordinateDifference j t g) v) (𝓝[≠] 0)
      (𝓝 (-inner ℝ g' v)) := (Filter.Tendsto.inner (𝕜 := ℝ) hg tendsto_const_nhds).neg
  refine tendsto_nhds_unique (left.congr fun t => ?_) right
  rw [inner_difference, neg_neg]
  have := h.pair _ _ fun i => (hV i).difference j (-t)
  rw [← neg_neg (inner ℝ g _), ← this, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => inner_difference _ _ _ _

private theorem sum_inner_eq_neg {U S V : Fin n → Column n H}
    (hU : ∀ i, HasCoordinateDerivative i (U i) (S i))
    (hv : ∀ i, HasCoordinateDerivative i v (V i)) :
    ∑ i, inner ℝ (U i) (V i) = -inner ℝ (∑ i, S i) v := by
  rw [sum_inner, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(hU i).inner_eq_neg (hv i), neg_neg]

/-- The column has derivatives up to the order `p` with norms at most `B`. -/
def DerivativesBounded : ℕ → ℝ → Column n H → Prop
  | 0, B, u => ‖u‖ ≤ B
  | p + 1, B, u => ‖u‖ ≤ B ∧ ∀ i, ∃ g, HasCoordinateDerivative i u g ∧ DerivativesBounded p B g

namespace DerivativesBounded

theorem norm_le {p : ℕ} {B : ℝ} (h : DerivativesBounded p B u) : ‖u‖ ≤ B := by
  cases p with
  | zero => exact h
  | succ p => exact h.1

theorem mono {p : ℕ} {B B' : ℝ} (h : DerivativesBounded p B u) (le : B ≤ B') :
    DerivativesBounded p B' u := by
  induction p generalizing u with
  | zero => exact h.trans le
  | succ p ih =>
    refine ⟨h.1.trans le, fun i => ?_⟩
    obtain ⟨g, hg, bound⟩ := h.2 i
    exact ⟨g, hg, ih bound⟩

theorem add {p : ℕ} {B B' : ℝ} (h : DerivativesBounded p B u) (h' : DerivativesBounded p B' v) :
    DerivativesBounded p (B + B') (u + v) := by
  induction p generalizing u v with
  | zero => exact (norm_add_le _ _).trans (add_le_add h h')
  | succ p ih =>
    refine ⟨(norm_add_le _ _).trans (add_le_add h.1 h'.1), fun i => ?_⟩
    obtain ⟨g, hg, bound⟩ := h.2 i
    obtain ⟨g', hg', bound'⟩ := h'.2 i
    exact ⟨g + g', hg.add hg', ih bound bound'⟩

/-- Two more derivatives than the Laplacian. -/
theorem of_laplacian {p : ℕ} {B : ℝ} (h : HasWeakLaplacian w W g) (hw : ‖w‖ ≤ B)
    (hW : ∀ i, ‖W i‖ ≤ B) (hg : DerivativesBounded p B g) : DerivativesBounded (p + 2) B w := by
  induction p generalizing w W g with
  | zero =>
    refine ⟨hw, fun i => ⟨W i, h.gradient i, hW i, fun j => ?_⟩⟩
    obtain ⟨g', hg', bound⟩ := h.second i j
    exact ⟨g', hg', bound.trans hg⟩
  | succ p ih =>
    refine ⟨hw, fun j => ⟨W j, h.gradient j, ?_⟩⟩
    obtain ⟨g', hg', bound⟩ := hg.2 j
    choose W' hW' le using fun i => h.second i j
    exact ih (h.derivative hW' hg') (hW j) (fun i => (le i).trans hg.1) bound

end DerivativesBounded

end Real

/-! ## The angular tail -/

section Complex

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

private theorem inner_real_eq_re {n : ℕ} (u v : Column n H) :
    inner ℝ u v = (inner ℂ u v).re :=
  inner_of_norm (W := Column n H) (L2.innerProductSpace (𝕜 := ℝ)) InnerProductSpace.complexToReal
    u v

private theorem exists_gradient_angularTail (d : ℕ) {u : Column 3 H} {U : Fin 3 → Column 3 H}
    (h : ∀ i, HasCoordinateDerivative i u (U i)) : ∃ V : Fin 3 → Column 3 H,
      (∀ i, HasCoordinateDerivative i (angularTail d u) (V i)) ∧
        ∑ i, ‖V i‖ ^ 2 ≤ ∑ i, ‖U i‖ ^ 2 := by
  obtain ⟨V, weak, le⟩ := angularTail_H1_contraction d u U
    (hasHilbertWeakGradientN_of_coordinateDerivative h)
  exact ⟨V, .of_weakGradient weak, le⟩

/-- The angular tail commutes with the Laplacian. -/
theorem hasWeakLaplacian_angularTail (d : ℕ) {u : Column 3 H} {U : Fin 3 → Column 3 H}
    {S : Fin 3 → Column 3 H} (first : ∀ i, HasCoordinateDerivative i u (U i))
    (second : ∀ i, HasCoordinateDerivative i (U i) (S i)) {V : Fin 3 → Column 3 H}
    (tail : ∀ i, HasCoordinateDerivative i (angularTail d u) (V i)) :
    HasWeakLaplacian (angularTail d u) V (angularTail d (∑ i, S i)) := by
  refine ⟨tail, fun v Y hY => ?_⟩
  obtain ⟨Z, hZ, -⟩ := exists_gradient_angularTail d hY
  have key := angularTail_dirichlet d u v U Y V Z
    (hasHilbertWeakGradientN_of_coordinateDerivative first)
    (hasHilbertWeakGradientN_of_coordinateDerivative hY)
    (hasHilbertWeakGradientN_of_coordinateDerivative tail)
    (hasHilbertWeakGradientN_of_coordinateDerivative hZ)
  have real := congrArg Complex.re key
  simp only [Complex.re_sum, ← inner_real_eq_re] at real
  rw [real, inner_angularTail]
  exact sum_inner_eq_neg second hZ

/-- **The angular tail is bounded on the Sobolev spaces of every order.** -/
theorem DerivativesBounded.tail (d p : ℕ) {B : ℝ} {u : Column 3 H}
    (h : DerivativesBounded p B u) : DerivativesBounded p (3 ^ p * B) (angularTail d u) := by
  have hB : 0 ≤ B := (norm_nonneg u).trans h.norm_le
  have tail_le {B : ℝ} {u : Column 3 H} (h : ‖u‖ ≤ B) : ‖angularTail d u‖ ≤ B :=
    (norm_angularTail_le d u).trans h
  have gradient {B : ℝ} (hB : 0 ≤ B) {U V : Fin 3 → Column 3 H} (hU : ∀ i, ‖U i‖ ≤ B)
      (le : ∑ i, ‖V i‖ ^ 2 ≤ ∑ i, ‖U i‖ ^ 2) (i : Fin 3) : ‖V i‖ ≤ 3 * B := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have one := Finset.single_le_sum (f := fun i => ‖V i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
    have two : ∑ i, ‖U i‖ ^ 2 ≤ ∑ _i : Fin 3, B ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hU i) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at two
    push_cast at two
    nlinarith [sq_nonneg B]
  induction p using Nat.twoStepInduction generalizing B u with
  | zero =>
    rw [pow_zero, one_mul]
    exact tail_le h
  | one =>
    choose U hU bU using h.2
    obtain ⟨V, hV, le⟩ := exists_gradient_angularTail d hU
    rw [pow_one]
    exact ⟨tail_le (h.1.trans (by linarith)), fun i => ⟨V i, hV i, gradient hB bU le i⟩⟩
  | more p ih _ =>
    choose U hU bU using h.2
    obtain ⟨V, hV, le⟩ := exists_gradient_angularTail d hU
    choose S hS bS using fun i => (bU i).2 i
    have sum : DerivativesBounded p (3 * B) (∑ i, S i) := by
      rw [Fin.sum_univ_three]
      exact (((bS 0).add (bS 1)).add (bS 2)).mono (by linarith)
    have large : 3 * B ≤ 3 ^ (p + 2) * B := by
      have : (1:ℝ) ≤ 3 ^ p := one_le_pow₀ (by norm_num)
      rw [pow_add]
      nlinarith
    refine .of_laplacian (hasWeakLaplacian_angularTail d hU hS hV)
      (tail_le (h.1.trans (by linarith)))
      (fun i => (gradient hB (fun i => (bU i).norm_le) le i).trans large) ?_
    exact (ih sum (by positivity)).mono (by
      rw [pow_add]; nlinarith [pow_pos (three_pos (α := ℝ)) p])

/-! ## Columns in two tags -/

/-- The derivatives in the first tag of a two-tag column, as derivatives of a column with values in
the columns of the second tag. -/
theorem derivativesBounded_tagCurry {p : ℕ} {B : ℝ} {J : Multiset (Fin 6) → Column 6 H}
    (step : ∀ i c, i ::ₘ c ∈ tagOrder p 0 → HasCoordinateDerivative i (J c) (J (i ::ₘ c)))
    (bound : ∀ c ∈ tagOrder p 0, ‖J c‖ ≤ B) : DerivativesBounded p B (tagCurry H (J 0)) := by
  have norm {c} (hc : c ∈ tagOrder p 0) : ‖tagCurry H (J c)‖ ≤ B :=
    ((tagCurry H).norm_map _).trans_le (bound c hc)
  induction p generalizing J with
  | zero => exact norm (zero_mem_tagOrder _ _)
  | succ p ih =>
    have up {i : Fin 3} {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p 0) :
        letterX i ::ₘ c ∈ tagOrder (p + 1) 0 :=
      ⟨by rw [orderX_cons_letterX]; exact Nat.succ_le_succ hc.1,
        by rw [orderY_cons_letterX]; exact hc.2⟩
    refine ⟨norm (zero_mem_tagOrder _ _), fun i => ⟨tagCurry H (J (letterX i ::ₘ 0)), ?_, ?_⟩⟩
    · have := step (letterX i) 0 (up (zero_mem_tagOrder _ _))
      refine (((tagCurry H).continuous.tendsto _).comp this).congr fun t => ?_
      exact tagCurry_coordinateDifference_letterX i t _
    · refine ih (J := fun c => J (letterX i ::ₘ c)) (fun j c hc => ?_) (fun c hc => bound _ (up hc))
        fun {c} hc => norm (up hc)
      rw [Multiset.cons_swap]
      refine step _ _ ?_
      rw [Multiset.cons_swap]
      exact up hc

theorem cutDerivs_add {n : ℕ} (a b : Multiset (Fin n)) (φ : Cutoff n) :
    cutDerivs (a + b) φ = cutDerivs b (cutDerivs a φ) := by
  induction a using Multiset.induction_on generalizing φ with
  | empty => rw [zero_add, cutDerivs_zero]
  | cons i a ih => rw [Multiset.cons_add, cutDerivs_cons', ih, cutDerivs_cons']

/-- Composition of weak derivatives. -/
theorem HasWeakDerivative.trans {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {U : Set (Euclid n)} {a b : Multiset (Fin n)} {f g k : Euclid n → V}
    (h : HasWeakDerivative U b f g) (h' : HasWeakDerivative U a g k) :
    HasWeakDerivative U (a + b) f k := fun φ hφ => by
  rw [cutDerivs_add, h _ ((tsupport_cutDerivs a φ).trans hφ), h' φ hφ, smul_smul, ← pow_add,
    Multiset.card_add, add_comm]

private theorem hasCoordinateDerivative_of_tagCurry {k : Fin 3} {w g : Column 6 H}
    (h : HasCoordinateDerivative k (tagCurry H w) (tagCurry H g)) :
    HasCoordinateDerivative (letterX k) w g := by
  refine ((tagCurry H).isometry.tendsto_nhds_iff).mpr (Tendsto.congr (fun t => ?_) h)
  exact (tagCurry_coordinateDifference_letterX k t w).symm

/-- The converse of `derivativesBounded_tagCurry`. -/
theorem DerivativesBounded.exists_weak {p : ℕ} {B : ℝ} {w : Column 6 H}
    (h : DerivativesBounded p B (tagCurry H w)) {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p 0) :
    ∃ g : Column 6 H, HasWeakDerivative univ c w g ∧ ‖g‖ ≤ B := by
  induction c using Multiset.induction_on generalizing p w with
  | empty => exact ⟨w, .refl _, ((tagCurry H).norm_map w).symm.trans_le h.norm_le⟩
  | cons i c ih =>
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases i
    · obtain ⟨h₁, h₂⟩ := hc
      rw [orderX_cons_letterX] at h₁
      rw [orderY_cons_letterX] at h₂
      obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      obtain ⟨g, hg, bound⟩ := h.2 k
      obtain ⟨g, rfl⟩ := (tagCurry H).surjective g
      obtain ⟨g', weak, le⟩ := ih bound ⟨by omega, h₂⟩
      have first := hasCoordinateDerivative_of_tagCurry hg
      refine ⟨g', ?_, le⟩
      rw [← Multiset.singleton_add, add_comm]
      exact HasWeakDerivative.trans (hasWeakDerivative_single.mpr fun φ _ => first.weak φ) weak
    · have := hc.2
      rw [orderY_cons_letterY] at this
      omega

/-- The tail of a jet along the letters of the second tag. -/
theorem LocalJet.regionTail_second {U : Set (Euclid 6)} (exh : TagExhausted U) (openU : IsOpen U)
    {p s : ℕ} {J : Multiset (Fin 6) → Euclid 6 → H} (jet : LocalJet U (tagOrder p s) J) {B : ℝ}
    (bound : ∀ c ∈ tagOrder p s, SquareBound U B (J c)) (d : ℕ) {b : Multiset (Fin 6)}
    (hb : b ∈ tagOrder 0 s) :
    HasWeakDerivative U b (regionTail U d (J 0)) (regionTail U d (J b)) := by
  have up {c : Multiset (Fin 6)} (hc : c ∈ tagOrder 0 s) : c ∈ tagOrder p s :=
    tagOrder_mono p.zero_le le_rfl hc
  induction b using Multiset.induction_on with
  | empty => exact .refl _
  | cons i b ih =>
    have hb' := isLowerSet_tagOrder 0 s (Multiset.le_cons_self b i) hb
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases i
    · have := hb.1
      rw [orderX_cons_letterX] at this
      omega
    · exact (ih hb').cons ((jet.step (up hb)).tail_second exh openU (bound _ (up hb'))
        (bound _ (up hb)))

/-- **The tails are bounded on local Sobolev spaces.** -/
theorem exists_regionTail_bound.{u} (d p s : ℕ) {ρ₀ ρ₁ σ₀ σ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀)
    (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {B : ℝ} {f : Euclid 6 → H},
      JetBound (tagBall ρ₁ σ₁) (tagOrder p s) B f →
        JetBound (tagBall ρ₀ σ₀) (tagOrder p s) (C * B) (regionTail (tagBall ρ₁ σ₁) d f) := by
  obtain ⟨χ, -, -, -, -, -, -, one, supp⟩ := exists_product_cutoff hρ₀ hσ₀ hρ hσ
  obtain ⟨M, hM, small⟩ := χ.exists_bound p
  refine ⟨3 ^ p * (2 ^ p * M), by positivity, ?_⟩
  intro H _ _ _ _ B f ⟨J, jet, start, bound⟩
  subst start
  have openU := isOpen_tagBall ρ₁ σ₁
  have mU := openU.measurableSet
  have hB := (bound 0 (zero_mem_tagOrder _ _)).1
  have sub : tagBall ρ₀ σ₀ ⊆ tagBall ρ₁ σ₁ := tagBall_mono hρ.le hσ.le
  refine .of_each (isOpen_tagBall ρ₀ σ₀) (isLowerSet_tagOrder p s) (Lp.locallyL2 _) fun c hc => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split hc
  have hJb := bound b (tagOrder_mono p.zero_le le_rfl hb)
  have shifted := jet.add_second hb
  have card {c : Multiset (Fin 6)} (h : c ∈ tagOrder p 0) : c.card ≤ p := by
    rw [← orderX_add_orderY]
    exact add_le_add h.1 h.2
  have start : LocalJet.cutFamily χ (fun c => J (c + b)) 0 = cutFunction χ (J b) := by
    rw [(shifted.hasDerivativesBelow_cutFamily supp (zero_mem_tagOrder p 0)).zero, zero_add]
  -- the localized derivative in the second tag
  have order : DerivativesBounded p (2 ^ p * (M * B)) (tagCurry H (cutFunction χ (J b))) := by
    rw [← start]
    refine derivativesBounded_tagCurry
      (fun i c hc => (shifted.hasDerivativesBelow_cutFamily supp hc).step _ _ le_rfl) fun c hc => ?_
    refine (norm_cutFamily_le supp hM (fun e he => small e ((Multiset.card_le_card he).trans
      (card hc))) fun e he =>
        bound _ (add_mem_tagOrder (isLowerSet_tagOrder p 0 he hc) hb)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card hc))
      (mul_nonneg hM hB)
  have tail := order.tail d p
  rw [← tagCurry_twoTagTail] at tail
  obtain ⟨g, weak, le⟩ := tail.exists_weak ha
  have same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₀ σ₀ →
      regionTail (tagBall ρ₁ σ₁) d (J b) z = twoTagTail d (cutFunction χ (J b)) z := by
    refine twoTagTail_local (tagProduct_tagBall ρ₀ σ₀) ?_
    filter_upwards [columnOn_eq hJb mU, cutFunction_ae (hJb.locallyL2 mU) supp] with z h₁ h₂ hz
    rw [h₁ (sub hz), h₂, one z hz, one_smul]
  refine ⟨g, ((jet.regionTail_second (tagExhausted_tagBall ρ₁ σ₁) openU bound d hb).mono sub).trans
    ((weak.mono (subset_univ _)).congr_left same), (Lp.squareBound g).mono subset_rfl ?_⟩
  exact le.trans_eq (by ring)

end Complex

end ThermalCrystals.Ground.LiftRegularity

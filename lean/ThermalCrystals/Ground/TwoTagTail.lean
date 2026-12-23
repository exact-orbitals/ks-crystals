module

public import ThermalCrystals.Ground.TwoTagTailDerivative

/-! # Hardy's inequality and the energy graph for the angular tails of a two-tag column

A tail of degree at least `d` vanishes at the origin of the first tag, and the tails act on the
columns of finite energy as symmetric operators.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-! ## Hardy's inequality -/

private theorem highPoleCost_mul {B : ℝ} (B0 : 0 ≤ B) (p : ℕ) :
    oneHoleHighPoleBound B p = B * oneHoleHighPoleBound 1 p := by
  have hardy (b : ℝ) (b0 : 0 ≤ b) : oneHoleHardyBound 1 b = b * oneHoleHardyBound 1 1 := by
    have square : (1:ℝ) ^ 2 * (4 * (3 * b ^ 2)) = b ^ 2 * ((1:ℝ) ^ 2 * (4 * (3 * 1 ^ 2))) := by
      ring
    rw [oneHoleHardyBound, oneHoleHardyBound, square, Real.sqrt_mul (sq_nonneg b),
      Real.sqrt_sq b0]
  induction p with
  | zero => simp only [oneHoleHighPoleBound.eq_1, mul_one]
  | succ p ih =>
    have square : 3 * (B * oneHoleHighPoleBound 1 p) ^ 2 =
        B ^ 2 * (3 * oneHoleHighPoleBound 1 p ^ 2) := by ring
    rw [oneHoleHighPoleBound.eq_2, oneHoleHighPoleBound.eq_2, ih, hardy B B0, square,
      Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq B0, mul_max_of_nonneg _ _ B0,
      mul_max_of_nonneg _ _ B0]

private theorem highPoleCost_one_nonneg (p : ℕ) : 0 ≤ oneHoleHighPoleBound 1 p := by
  induction p with
  | zero => simp only [oneHoleHighPoleBound.eq_1, zero_le_one]
  | succ p ih =>
    rw [oneHoleHighPoleBound.eq_2]
    exact ih.trans (le_max_left _ _)

/-- Hardy's inequality for the tail of a column in one tag, with derivatives listed by words. -/
private theorem column_tail_hardy {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [TopologicalSpace.SeparableSpace G] (d s : ℕ) (hs : s ≤ d + 1)
    {K : List (Fin 3) → Column 3 G} (high : angularTail d (K []) = K [])
    (der : ∀ w : List (Fin 3), w.length < s → ∀ j, HasCoordinateDerivative j (K w) (K (j :: w)))
    {B : ℝ} (bd : ∀ w : List (Fin 3), w.length ≤ s → ‖K w‖ ≤ B) (w : List (Fin 3))
    (len : w.length ≤ s) :
    ∃ y : Column 3 G, ‖y‖ ≤ oneHoleHighPoleBound 1 s * B ∧
      ∀ᵐ x ∂(volume : Measure Phys), K w x = ‖x‖ ^ (s - w.length) • y x := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (bd [] (Nat.zero_le s))
  have column (v : List (Fin 3)) : jetColumn (⇑(K v)) = K v :=
    Lp.ext (jetColumn_ae (Lp.memLp (K v)))
  have jet : IsHilbertSobolevJet (n := 3) (H := G) s (fun v => ⇑(K v)) :=
    ⟨fun v _ => Lp.memLp (K v), fun v hv => hasHilbertWeakGradientN_of_coordinateDerivative
        (der v hv)⟩
  obtain ⟨y, bound, read⟩ := oneHole_tail_inverse_radius_bounds (k := d) hs jet
    (by rw [column]; exact high) (B := B) (fun v hv => by rw [column]; exact bd v hv)
    (s - w.length) w (by omega)
  refine ⟨y, ?_, ?_⟩
  · rw [mul_comm, ← highPoleCost_mul B0]
    exact bound
  rw [column] at read
  filter_upwards [read, Measure.ae_ne (volume : Measure Phys) 0] with x hx x0
  rw [hx, smul_smul, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x0), one_pow, one_smul]

private theorem tagCurry_derivative (i : Fin 3) {u g : Column 6 H}
    (h : HasCoordinateDerivative (letterX i) u g) :
    HasCoordinateDerivative i (tagCurry H u) (tagCurry H g) :=
  (((tagCurry H).continuous.tendsto g).comp h).congr fun t => tagCurry_coordinateDifference_letterX
      i t u

/-- The derivatives in the first tag are indexed by words. -/
private theorem exists_word (c : Multiset (Fin 6)) (h : orderY c = 0) :
    ∃ w : List (Fin 3), ((w.map letterX : List (Fin 6)) : Multiset (Fin 6)) = c := by
  induction c using Multiset.induction_on with
  | empty => exact ⟨[], rfl⟩
  | cons a c ih =>
    have split := h
    rw [orderY, Multiset.countP_eq_zero] at split
    have small : a.val < 3 := Nat.lt_of_not_le (split a (Multiset.mem_cons_self _ _))
    have rest : orderY c = 0 := by
      rw [orderY, Multiset.countP_eq_zero]
      exact fun b hb => split b (Multiset.mem_cons_of_mem hb)
    obtain ⟨w, hw⟩ := ih rest
    refine ⟨⟨a.val, small⟩ :: w, ?_⟩
    rw [List.map_cons, ← Multiset.cons_coe, hw]
    congr 1

theorem order_letterX (w : List (Fin 3)) :
    orderX ((w.map letterX : List (Fin 6)) : Multiset (Fin 6)) = w.length ∧
      orderY ((w.map letterX : List (Fin 6)) : Multiset (Fin 6)) = 0 := by
  have small (i : Fin 6) (hi : i ∈ ((w.map letterX : List (Fin 6)) : Multiset (Fin 6))) :
      i.val < 3 := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hi)
    exact j.isLt
  constructor
  · rw [orderX, Multiset.countP_eq_card.mpr small, Multiset.coe_card, List.length_map]
  · rw [orderY, Multiset.countP_eq_zero]
    exact fun i hi => Nat.not_le.mpr (small i hi)

private theorem word_mem {s : ℕ} {w : List (Fin 3)} (len : w.length ≤ s) :
    ((w.map letterX : List (Fin 6)) : Multiset (Fin 6)) ∈ tagOrder s 0 :=
  ⟨(order_letterX w).1.le.trans len, (order_letterX w).2.le⟩

/-- A tail of degree at least `d` whose derivatives in the first tag of order at most `s ≤ d + 1`
are square integrable vanishes at the origin of the first tag to the order `s`, in the mean. -/
theorem twoTagTail_hardy.{u} (d s : ℕ) (hs : s ≤ d + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      (J : Multiset (Fin 6) → Column 6 H) (B : ℝ),
      twoTagTail d (J 0) = J 0 →
      (∀ i c, letterX i ::ₘ c ∈ tagOrder s 0 →
        HasCoordinateDerivative (letterX i) (J c) (J (letterX i ::ₘ c))) →
      (∀ c ∈ tagOrder s 0, ‖J c‖ ≤ B) →
      ∀ c ∈ tagOrder s 0, ∃ v : Column 6 H, ‖v‖ ≤ C * B ∧
        ∀ᵐ z ∂(volume : Measure (Euclid 6)), J c z = ‖tagX z‖ ^ (s - orderX c) • v z := by
  refine ⟨oneHoleHighPoleBound 1 s, highPoleCost_one_nonneg s, ?_⟩
  intro H _ _ _ _ J B high der bd c hc
  obtain ⟨w, rfl⟩ := exists_word c (Nat.le_zero.mp hc.2)
  have len : w.length ≤ s := (order_letterX w).1.symm.le.trans hc.1
  have tail : angularTail d (tagCurry H (J 0)) = tagCurry H (J 0) := by
    rw [← tagCurry_twoTagTail, high]
  obtain ⟨y, bound, read⟩ := column_tail_hardy (G := Column 3 H) d s hs
    (K := fun v => tagCurry H (J ((v.map letterX : List (Fin 6)) : Multiset (Fin 6)))) tail
    (fun v hv j => tagCurry_derivative j (der j _ (word_mem (w := j :: v) hv)))
    (B := B) (fun v hv => by
      rw [LinearIsometryEquiv.norm_map]
      exact bd _ (word_mem hv)) w len
  refine ⟨(tagCurry H).symm y, by rwa [LinearIsometryEquiv.norm_map], ?_⟩
  have times : IsMultiple (fun x => ‖x‖ ^ (s - w.length)) (tagCurry H ((tagCurry H).symm y))
      (tagCurry H (J ((w.map letterX : List (Fin 6)) : Multiset (Fin 6)))) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact read
  rw [(order_letterX w).1]
  exact ae_of_isMultiple_tagCurry (c := fun x => ‖x‖ ^ (s - w.length)) (measurable_norm.pow_const _)
      times

/-! ## The tail of a column of finite energy -/

section Conj
variable {G V : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [TopologicalSpace.SeparableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Φ : V ≃ₗᵢ[ℝ] Lp G 2 (volume : Measure Phys)) (δ : Fin 3 → ℝ → V →L[ℝ] V)
  (comm : ∀ i t w, Φ (δ i t w) = coordinateDifference i t (Φ w))
include comm

private theorem conj_low {i : Fin 3} {u g : V}
    (h : Tendsto (fun t => δ i t u) (𝓝[≠] 0) (𝓝 g)) :
    HasCoordinateDerivative i (Φ u) (Φ g) :=
  ((Φ.continuous.tendsto _).comp h).congr fun t => comm i t u

private theorem conj_derivatives (d : ℕ) {u : V} {g : Fin 3 → V}
    (hg : ∀ i, Tendsto (fun t => δ i t u) (𝓝[≠] 0) (𝓝 (g i))) :
    ∃ h : Fin 3 → V,
      ∀ i, Tendsto (fun t => δ i t (conjugateTail Φ d u)) (𝓝[≠] 0) (𝓝 (h i)) := by
  have weak : HasHilbertWeakGradient (H := G) (Φ u) (fun j => Φ (g j)) :=
    hasHilbertWeakGradientN_of_coordinateDerivative fun i => conj_low Φ δ comm (hg i)
  obtain ⟨E, high⟩ := angularTail_mem_spaceH1 d (u := Φ u) ⟨fun j => Φ (g j), weak⟩
  refine ⟨fun i => Φ.symm (E i), fun i => ?_⟩
  have target : HasCoordinateDerivative i (angularTail d (Φ u)) (E i) :=
    HasCoordinateDerivative.of_weakGradient (d := E) high i
  refine ((Φ.symm.continuous.tendsto _).comp target).congr fun t => ?_
  refine Φ.injective ?_
  rw [Function.comp_apply, Φ.apply_symm_apply, comm, conjugateTail_apply]

private theorem conj_dirichlet (d : ℕ) {u v : V} {gu gv hu hv : Fin 3 → V}
    (du : ∀ i, Tendsto (fun t => δ i t u) (𝓝[≠] 0) (𝓝 (gu i)))
    (dv : ∀ i, Tendsto (fun t => δ i t v) (𝓝[≠] 0) (𝓝 (gv i)))
    (tu : ∀ i, Tendsto (fun t => δ i t (conjugateTail Φ d u)) (𝓝[≠] 0) (𝓝 (hu i)))
    (tv : ∀ i, Tendsto (fun t => δ i t (conjugateTail Φ d v)) (𝓝[≠] 0) (𝓝 (hv i))) :
    ∑ i, inner ℝ (hu i) (gv i) = ∑ i, inner ℝ (gu i) (hv i) := by
  have key (a b : V) : inner ℝ a b = (inner ℂ (Φ a) (Φ b) : ℂ).re := by
    have h1 := norm_add_sq_real a b
    have h2 := norm_add_sq (𝕜 := ℂ) (Φ a) (Φ b)
    rw [← map_add, Φ.norm_map, Φ.norm_map, Φ.norm_map] at h2
    simp only [RCLike.re_to_complex] at h2
    linarith
  have weak {w : V} {g : Fin 3 → V} (h : ∀ i, Tendsto (fun t => δ i t w) (𝓝[≠] 0) (𝓝 (g i))) :
      HasHilbertWeakGradient (H := G) (Φ w) (fun j => Φ (g j)) :=
    hasHilbertWeakGradientN_of_coordinateDerivative fun i => conj_low Φ δ comm (h i)
  have tail {w : V} {g : Fin 3 → V}
      (h : ∀ i, Tendsto (fun t => δ i t (conjugateTail Φ d w)) (𝓝[≠] 0) (𝓝 (g i))) :
      HasHilbertWeakGradient (H := G) (angularTail d (Φ w)) (fun j => Φ (g j)) := by
    rw [← conjugateTail_apply Φ d w]
    exact weak h
  have eq := angularTail_dirichlet (H := G) d (Φ u) (Φ v) (fun i => Φ (gu i)) (fun i => Φ (gv i))
    (fun i => Φ (hu i)) (fun i => Φ (hv i)) (weak du) (weak dv) (tail tu) (tail tv)
  simp only [key]
  simpa only [Complex.re_sum] using congrArg Complex.re eq

end Conj

private theorem energyOf_gradient (I : F →L[ℝ] H) (t : Column 6 F) (g : Fin 6 → Column 6 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume t) (fun j => g j)) (j : Fin 6) :
    energyGradient I j (energyOf I t g weak) = g j := by
  change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • g j) = _
  rw [smul_smul, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]

private theorem derivative_of_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {j : Fin n} {a g g' : Column n V} (h : g' = g)
    (der : HasCoordinateDerivative j a g) : HasCoordinateDerivative j a g' := by
  subst h
  exact der

/-- The tail of an energy column, row by row. -/
private theorem exists_tail_rows (I : F →L[ℝ] H) (d : ℕ) (u : energyGraph 6 I) :
    ∃ s : energyGraph 6 I,
      energyValue I s = twoTagTail d (energyValue I u) ∧
      energyTransverse I s = twoTagTail d (energyTransverse I u) ∧
      (∀ k, energyGradient I (letterY k) s = twoTagTail d (energyGradient I (letterY k) u)) ∧
      ∀ i, HasCoordinateDerivative (letterX i) (twoTagTail d (energyValue I u))
        (energyGradient I (letterX i) s) := by
  have der (j : Fin 6) : HasCoordinateDerivative j (energyValue I u) (energyGradient I j u) :=
    HasCoordinateDerivative.of_weakGradient (energyValue_gradient I u) j
  obtain ⟨E, high⟩ := conj_derivatives (tagCurry H)
    (fun i t => coordinateDifference (letterX i) t) tagCurry_coordinateDifference_letterX d
    (u := energyValue I u) (g := fun i => energyGradient I (letterX i) u)
    (fun i => der (letterX i))
  -- the value of the tail is `I` applied to the tail of the transverse column
  have value : twoTagTail d (energyValue I u) =
      I.compLpL 2 volume (twoTagTail d (energyTransverse I u)) := by
    have fibre : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
        energyValue I u z = I (energyTransverse I u z) := I.coeFn_compLpL _
    refine Lp.ext ?_
    filter_upwards [twoTagTail_field (A := fun _ => I) (C := ‖I‖) d aestronglyMeasurable_const
      (fun _ => le_rfl) fibre, I.coeFn_compLpL (twoTagTail d (energyTransverse I u))] with z a b
    rw [a, b]
  have derivativeX (i : Fin 3) :
      HasCoordinateDerivative (letterX i) (twoTagTail d (energyValue I u)) (E i) := high i
  have letters : ∀ j : Fin 6, (∃ i, letterX i = j) ∨ ∃ k, letterY k = j := by decide
  have distinct : ∀ i k : Fin 3, letterX i ≠ letterY k := by decide
  have row (j : Fin 6) : ∃ r : Column 6 H,
      HasCoordinateDerivative j (twoTagTail d (energyValue I u)) r ∧
        ∀ k, letterY k = j → r = twoTagTail d (energyGradient I j u) := by
    rcases letters j with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨E i, derivativeX i, fun k h => absurd h.symm (distinct i k)⟩
    · exact ⟨_, (der (letterY k)).twoTagTail d, fun _ _ => rfl⟩
  choose rows derivative second using row
  have weak : HasHilbertWeakGradientN
      (I.compLpL 2 volume (twoTagTail d (energyTransverse I u))) (fun j => rows j) := by
    rw [← value]
    exact hasHilbertWeakGradientN_of_coordinateDerivative derivative
  refine ⟨energyOf I (twoTagTail d (energyTransverse I u)) rows weak, value.symm, rfl,
    fun k => ?_, fun i => ?_⟩
  · exact (energyOf_gradient I _ rows weak (letterY k)).trans (second (letterY k) k rfl)
  · exact derivative_of_eq (energyOf_gradient I _ rows weak (letterX i)) (derivative (letterX i))

/-- The derivatives in the first tag of two tails pair symmetrically. -/
private theorem first_rows_inner (d : ℕ) {a b : Column 6 H} {ga gb ha hb : Fin 3 → Column 6 H}
    (da : ∀ i, HasCoordinateDerivative (letterX i) a (ga i))
    (db : ∀ i, HasCoordinateDerivative (letterX i) b (gb i))
    (ta : ∀ i, HasCoordinateDerivative (letterX i) (twoTagTail d a) (ha i))
    (tb : ∀ i, HasCoordinateDerivative (letterX i) (twoTagTail d b) (hb i)) :
    ∑ i, inner ℝ (ha i) (gb i) = ∑ i, inner ℝ (ga i) (hb i) := by
  have two (a b : Column 6 H) := inner_of_norm (W := Column 6 H) (L2.innerProductSpace (𝕜 := ℝ))
    InnerProductSpace.complexToReal a b
  exact (Finset.sum_congr rfl fun i _ => two _ _).trans
    ((conj_dirichlet (tagCurry H) (fun i t => coordinateDifference (letterX i) t)
      tagCurry_coordinateDifference_letterX d da db ta tb).trans (Finset.sum_congr rfl fun i _ =>
          (two _ _).symm))

private theorem rows_combine {t t' k k' : ℝ} {f g : Fin 6 → ℝ} (ht : t = t') (hk :
    k = t + (1/2) * ∑ j, f j)
    (hk' : k' = t' + (1/2) * ∑ j, g j)
    (hx : ∑ i, f (letterX i) = ∑ i, g (letterX i)) (hy : ∑ i, f (letterY i) = ∑ i, g (letterY i)) :
    k = k' := by
  have split (f : Fin 6 → ℝ) : ∑ j, f j = (∑ i, f (letterX i)) + ∑ i, f (letterY i) :=
    Fin.sum_univ_add (a := 3) (b := 3) f
  rw [hk, hk', ht, split f, split g, hx, hy]

attribute [local instance] GraphTransport.graphInner in
/-- The rows of the tail are symmetric for the energy product. -/
private theorem tail_rows_inner (I : F →L[ℝ] H) (d : ℕ) (u v s t : energyGraph 6 I)
    (su : energyTransverse I s = twoTagTail d (energyTransverse I u))
    (sy : ∀ k, energyGradient I (letterY k) s = twoTagTail d (energyGradient I (letterY k) u))
    (sx : ∀ i, HasCoordinateDerivative (letterX i) (twoTagTail d (energyValue I u))
      (energyGradient I (letterX i) s))
    (tv : energyTransverse I t = twoTagTail d (energyTransverse I v))
    (ty : ∀ k, energyGradient I (letterY k) t = twoTagTail d (energyGradient I (letterY k) v))
    (tx : ∀ i, HasCoordinateDerivative (letterX i) (twoTagTail d (energyValue I v))
      (energyGradient I (letterX i) t)) :
    inner ℝ s v = inner ℝ u t := by
  have der (w : energyGraph 6 I) (i : Fin 3) : HasCoordinateDerivative (letterX i)
      (energyValue I w) (energyGradient I (letterX i) w) :=
    HasCoordinateDerivative.of_weakGradient (energyValue_gradient I w) _
  refine rows_combine
    (f := fun j => inner ℝ (energyGradient I j s) (energyGradient I j v))
    (g := fun j => inner ℝ (energyGradient I j u) (energyGradient I j t))
    ?_ (energy_inner I s v) (energy_inner I u t)
    (first_rows_inner d (der u) (der v) sx tx) (Finset.sum_congr rfl fun k _ => ?_)
  · rw [su, tv]
    exact inner_twoTagTail d _ _
  · rw [sy k, ty k]
    exact inner_twoTagTail d _ _

attribute [local instance] GraphTransport.graphInner in
/-- The tail of a column of finite energy. -/
theorem exists_twoTagTail_energy (I : F →L[ℝ] H) (d : ℕ) :
    ∃ S : energyGraph 6 I → energyGraph 6 I,
      (∀ u, energyValue I (S u) = twoTagTail d (energyValue I u)) ∧
      ∀ u v, inner ℝ (S u) v = inner ℝ u (S v) := by
  choose S value transverse second first using exists_tail_rows I d
  exact ⟨S, value, fun u v => tail_rows_inner I d u v (S u) (S v) (transverse u) (second u)
    (first u) (transverse v) (second v) (first v)⟩

end ThermalCrystals.Ground.LiftRegularity

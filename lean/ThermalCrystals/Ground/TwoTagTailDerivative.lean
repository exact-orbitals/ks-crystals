module

public import ThermalCrystals.Ground.TwoTagTailBasic
public import ThermalCrystals.Ground.AngularGradientProjection
public import ThermalCrystals.Ground.AngularProjectionsH1
public import ThermalCrystals.Ground.FieldMultiplier

/-! # Derivatives in the first tag of the angular tails of a two-tag column

The tail `twoTagTail d` commutes with `x · ∇` and `x × ∇` in the first tag, and these fields
determine the gradient.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

/-- The coordinate derivatives of a column are its weak gradient. -/
theorem HasCoordinateDerivative.weakGradient {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {n : ℕ} {f : Column n G} {D : Fin n → Column n G}
    (h : ∀ i, HasCoordinateDerivative i f (D i)) : HasHilbertWeakGradientN f fun j => D j := by
  intro φ smooth compact v
  let ψ : Cutoff n := ⟨φ, smooth, compact, fun _ _ => trivial⟩
  have left (i : Fin n) : Integrable (fun x => cutDeriv i ψ x • f x) (volume : Measure (Euclid n)) :=
    ((Lp.memLp f).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (cutDeriv i ψ).continuous (cutDeriv i ψ).hasCompactSupport
  have right (i : Fin n) : Integrable (fun x => ψ x • D i x) (volume : Measure (Euclid n)) :=
    ((Lp.memLp (D i)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ψ.continuous ψ.hasCompactSupport
  have expand (x : Euclid n) : fderiv ℝ φ x v = ∑ i, v i * cutDeriv i ψ x := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      smul_eq_mul]
    rfl
  have first : (fun x => fderiv ℝ φ x v • f x) =
      fun x => ∑ i, v i • (cutDeriv i ψ x • f x) := by
    funext x
    rw [expand, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  have second : (fun x => φ x • ∑ a, v a • D a x) = fun x => ∑ i, v i • (ψ x • D i x) := by
    funext x
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have lhs : ∫ x, fderiv ℝ φ x v • f x = ∑ i, v i • ∫ x, cutDeriv i ψ x • f x := by
    rw [first, integral_finsetSum (f := fun i x => v i • (cutDeriv i ψ x • f x)) _
      fun i _ => (left i).smul (v i)]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _
  have rhs : ∫ x, φ x • ∑ a, v a • D a x = ∑ i, v i • ∫ x, ψ x • D i x := by
    rw [second, integral_finsetSum (f := fun i x => v i • (ψ x • D i x)) _
      fun i _ => (right i).smul (v i)]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _
  rw [lhs, rhs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(h i).weak ψ, smul_neg]

attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

section Fibre
variable {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [TopologicalSpace.SeparableSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

/-! ### Cartesian derivatives of the tail of a column -/

theorem hasHilbertWeakGradientN_of_coordinateDerivative {n : ℕ} {f : Column n G}
    {D : Fin n → Column n G} (h : ∀ i, HasCoordinateDerivative i f (D i)) :
    HasHilbertWeakGradientN (H := G) f fun j => D j := fun φ smooth compact v =>
  HasCoordinateDerivative.weakGradient h φ smooth compact v

/-- The tail commutes with the radial and the rotation fields of the gradient, and these fields
determine the gradient. -/
private theorem angularTail_gradient_identity (d : ℕ) {U : Column 3 G}
    {D E : Fin 3 → Column 3 G} (wu : HasHilbertWeakGradient U (fun j => D j))
    (wp : HasHilbertWeakGradient (angularTail d U) (fun j => E j)) {R : Column 3 G}
    {L : Fin 3 → Column 3 G}
    (hR : ∀ᵐ x ∂(volume : Measure Phys), R x = ∑ j, x j • D j x)
    (hL : ∀ k, ∀ᵐ x ∂(volume : Measure Phys),
      L k x = x (k + 1) • D (k + 2) x - x (k + 2) • D (k + 1) x) (i : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ ^ 2 • E i x = x i • angularTail d R x -
      (x (i + 1) • angularTail d (L (i + 2)) x - x (i + 2) • angularTail d (L (i + 1)) x) := by
  obtain ⟨radial, rotation⟩ := gradient_angularTail d U D E wu wp
  have away : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ ≠ 0 := by
    filter_upwards [Measure.ae_ne (volume : Measure Phys) 0] with x hx
    exact norm_ne_zero_iff.mpr hx
  have rad (W : Fin 3 → Column 3 G) : ∀ᵐ x ∂(volume : Measure Phys),
      radialGradLp W x = ∑ j, (x j / ‖x‖) • W j x :=
    (radialGradientField_memLp (fun j => Lp.memLp (W j))).coeFn_toLp
  have rot (W : Fin 3 → Column 3 G) (j : Fin 3) : ∀ᵐ x ∂(volume : Measure Phys),
      rotationGradLp W j x = (x (angPairA j) / ‖x‖) • W (angPairB j) x -
        (x (angPairB j) / ‖x‖) • W (angPairA j) x :=
    (rotationGradientField_memLp (fun i => Lp.memLp (W i)) j).coeFn_toLp
  have scale (x : Phys) (hx : ‖x‖ ≠ 0) (j : Fin 3) (w : G) :
      ‖x‖ • (x j / ‖x‖) • w = x j • w := by
    rw [smul_smul, mul_div_cancel₀ _ hx]
  -- the radial field
  have high_radial : ∀ᵐ x ∂(volume : Measure Phys), angularTail d R x = ∑ j, x j • E j x := by
    have low : IsMultiple (fun x => ‖x‖) (radialGradLp D) R := by
      filter_upwards [away, hR, rad D] with x hx a b
      rw [a, b, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => (scale x hx j _).symm
    have high := low.tail d (η := fun r => r) measurable_id
    rw [← radial] at high
    filter_upwards [away, high, rad E] with x hx a b
    rw [a, b, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => scale x hx j _
  -- the rotation fields, up to the sign of the middle one
  have from_rotation (j : Fin 3) (σ : ℝ) (σ2 : σ = 1 ∨ σ = -1) (V : Column 3 G)
      (low : ∀ᵐ x ∂(volume : Measure Phys), V x = σ • (x (angPairA j) • D (angPairB j) x -
        x (angPairB j) • D (angPairA j) x)) :
      ∀ᵐ x ∂(volume : Measure Phys), angularTail d V x =
        σ • (x (angPairA j) • E (angPairB j) x - x (angPairB j) • E (angPairA j) x) := by
    have formula (W : Fin 3 → Column 3 G) (x : Phys) (hx : ‖x‖ ≠ 0) :
        ‖x‖ • ((x (angPairA j) / ‖x‖) • W (angPairB j) x -
          (x (angPairB j) / ‖x‖) • W (angPairA j) x) =
          x (angPairA j) • W (angPairB j) x - x (angPairB j) • W (angPairA j) x := by
      rw [smul_sub, scale x hx, scale x hx]
    have signed : ∀ W : Column 3 G, ∀ᵐ x ∂(volume : Measure Phys),
        (((σ : ℂ) • W : Column 3 G)) x = σ • W x := by
      intro W
      filter_upwards [Lp.coeFn_smul (σ : ℂ) W] with x hx
      rw [hx, Pi.smul_apply, Complex.coe_smul]
    have times : IsMultiple (fun x => ‖x‖) ((σ : ℂ) • rotationGradLp D j) V := by
      filter_upwards [away, low, rot D j, signed (rotationGradLp D j)] with x hx a b c
      rw [a, c, b, smul_comm, formula D x hx]
    have high := times.tail d (η := fun r => r) measurable_id
    rw [map_smul, ← rotation j] at high
    filter_upwards [away, high, rot E j, signed (rotationGradLp E j)] with x hx a b c
    rw [a, c, b, smul_comm, formula E x hx]
  have zeroth : ∀ᵐ x ∂(volume : Measure Phys), angularTail d (L 0) x =
      x 1 • E 2 x - x 2 • E 1 x := by
    have low : ∀ᵐ x ∂(volume : Measure Phys), L 0 x = (1 : ℝ) • (x (angPairA 2) • D (angPairB 2) x -
        x (angPairB 2) • D (angPairA 2) x) := by
      filter_upwards [hL 0] with x hx
      rw [hx, one_smul]
      rfl
    filter_upwards [from_rotation 2 1 (Or.inl rfl) (L 0) low] with x hx
    rw [hx, one_smul]
    rfl
  have first : ∀ᵐ x ∂(volume : Measure Phys), angularTail d (L 1) x =
      x 2 • E 0 x - x 0 • E 2 x := by
    have low : ∀ᵐ x ∂(volume : Measure Phys), L 1 x = (-1 : ℝ) • (x (angPairA 1) • D (angPairB 1) x
        -
        x (angPairB 1) • D (angPairA 1) x) := by
      filter_upwards [hL 1] with x hx
      rw [hx, neg_one_smul, neg_sub]
      rfl
    filter_upwards [from_rotation 1 (-1) (Or.inr rfl) (L 1) low] with x hx
    rw [hx, neg_one_smul, neg_sub]
    rfl
  have second : ∀ᵐ x ∂(volume : Measure Phys), angularTail d (L 2) x =
      x 0 • E 1 x - x 1 • E 0 x := by
    have low : ∀ᵐ x ∂(volume : Measure Phys), L 2 x = (1 : ℝ) • (x (angPairA 0) • D (angPairB 0) x -
        x (angPairB 0) • D (angPairA 0) x) := by
      filter_upwards [hL 2] with x hx
      rw [hx, one_smul]
      rfl
    filter_upwards [from_rotation 0 1 (Or.inl rfl) (L 2) low] with x hx
    rw [hx, one_smul]
    rfl
  have high_rotation (k : Fin 3) : ∀ᵐ x ∂(volume : Measure Phys), angularTail d (L k) x =
      x (k + 1) • E (k + 2) x - x (k + 2) • E (k + 1) x := by
    fin_cases k
    exacts [zeroth, first, second]
  filter_upwards [high_radial, high_rotation (i + 2), high_rotation (i + 1)] with x a b c
  rw [a, b, c, EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;>
    simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
      Fin.isValue] <;>
    module

end Fibre

/-! ## Derivatives in the first tag -/

section Conj
variable {G V : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [TopologicalSpace.SeparableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Φ : V ≃ₗᵢ[ℝ] Lp G 2 (volume : Measure Phys))

private theorem conj_gradient (d : ℕ) (δ : Fin 3 → ℝ → V →L[ℝ] V)
    (comm : ∀ i t w, Φ (δ i t w) = coordinateDifference i t (Φ w)) {u : V} {g : Fin 3 → V}
    (hg : ∀ i, Tendsto (fun t => δ i t u) (𝓝[≠] 0) (𝓝 (g i))) {R : V} {L : Fin 3 → V}
    (hR : ∀ᵐ x ∂(volume : Measure Phys), Φ R x = ∑ j, x j • Φ (g j) x)
    (hL : ∀ k, ∀ᵐ x ∂(volume : Measure Phys),
      Φ (L k) x = x (k + 1) • Φ (g (k + 2)) x - x (k + 2) • Φ (g (k + 1)) x) :
    ∃ h : Fin 3 → V,
      (∀ i, Tendsto (fun t => δ i t (conjugateTail Φ d u)) (𝓝[≠] 0) (𝓝 (h i))) ∧
      ∀ i, ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ ^ 2 • Φ (h i) x = x i • Φ (conjugateTail Φ d R) x -
        (x (i + 1) • Φ (conjugateTail Φ d (L (i + 2))) x -
          x (i + 2) • Φ (conjugateTail Φ d (L (i + 1))) x) := by
  have low (i : Fin 3) : HasCoordinateDerivative i (Φ u) (Φ (g i)) := by
    refine ((Φ.continuous.tendsto _).comp (hg i)).congr fun t => ?_
    exact comm i t u
  have weak : HasHilbertWeakGradient (H := G) (Φ u) (fun j => Φ (g j)) :=
    hasHilbertWeakGradientN_of_coordinateDerivative low
  obtain ⟨E, high⟩ := angularTail_mem_spaceH1 d (u := Φ u) ⟨fun j => Φ (g j), weak⟩
  refine ⟨fun i => Φ.symm (E i), fun i => ?_, fun i => ?_⟩
  · have target : HasCoordinateDerivative i (angularTail d (Φ u)) (E i) :=
      HasCoordinateDerivative.of_weakGradient (d := E) high i
    refine ((Φ.symm.continuous.tendsto _).comp target).congr fun t => ?_
    refine Φ.injective ?_
    rw [Function.comp_apply, Φ.apply_symm_apply, comm, conjugateTail_apply]
  · rw [Φ.apply_symm_apply, conjugateTail_apply, conjugateTail_apply, conjugateTail_apply]
    exact angularTail_gradient_identity d weak high hR hL i

end Conj

private theorem column_comb {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (r s : ℝ) (a b : Lp K 2 (volume : Measure Phys)) :
    ∀ᵐ y ∂(volume : Measure Phys),
      (((r : ℂ) • a - (s : ℂ) • b : Lp K 2 (volume : Measure Phys))) y = r • a y - s • b y := by
  filter_upwards [Lp.coeFn_sub ((r : ℂ) • a) ((s : ℂ) • b), Lp.coeFn_smul (r : ℂ) a,
    Lp.coeFn_smul (s : ℂ) b] with y h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul, Complex.coe_smul]

private theorem column_identity {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (s a b c : ℝ) {p q r t : Lp K 2 (volume : Measure Phys)}
    (eq : (s : ℂ) • p = (a : ℂ) • q - ((b : ℂ) • r - (c : ℂ) • t)) :
    ∀ᵐ y ∂(volume : Measure Phys), s • p y = a • q y - (b • r y - c • t y) := by
  filter_upwards [Lp.coeFn_smul (s : ℂ) p,
    Lp.coeFn_sub ((a : ℂ) • q) ((b : ℂ) • r - (c : ℂ) • t),
    Lp.coeFn_smul (a : ℂ) q, column_comb b c r t] with y h1 h2 h3 h4
  rw [← eq, h1, Pi.smul_apply, Complex.coe_smul, Pi.sub_apply, h3, h4, Pi.smul_apply,
    Complex.coe_smul] at h2
  exact h2

private theorem column_sum (r : Fin 3 → ℝ) (a : Fin 3 → Column 3 H) :
    ∀ᵐ y ∂(volume : Measure Phys),
      ((∑ j, (r j : ℂ) • a j : Column 3 H)) y = ∑ j, r j • a j y := by
  have each : ∀ᵐ y ∂(volume : Measure Phys), ∀ j, ((r j : ℂ) • a j : Column 3 H) y =
      r j • a j y := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [Lp.coeFn_smul (r j : ℂ) (a j)] with y hy
    rw [hy, Pi.smul_apply, Complex.coe_smul]
  filter_upwards [each, Lp.coeFn_add ((r 0 : ℂ) • a 0 + (r 1 : ℂ) • a 1) ((r 2 : ℂ) • a 2),
    Lp.coeFn_add ((r 0 : ℂ) • a 0) ((r 1 : ℂ) • a 1)] with y h h1 h2
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h1, Pi.add_apply, h2, Pi.add_apply, h, h, h]

/-! The following rewritings are stated for abstract spaces, which keeps the column types out of the
rewriting itself. -/

private theorem combination_transport {W : Type*} [AddCommGroup W] [Module ℝ W] {r s : ℝ}
    {p q w p' q' w' z : W} (hw : w' = w) (eq : w = r • p - s • q) (hp : p' = p) (hq : q' = q)
    (hz : z = r • p' - s • q') : w' = z := by
  rw [hw, eq, hz, hp, hq]

private theorem identity_transport {W : Type*} [AddCommGroup W] [Module ℝ W] {s a b c : ℝ}
    {p q r t p' q' r' t' : W} (hp : p' = p) (hq : q' = q) (hr : r' = r) (ht : t' = t)
    (eq : s • p' = a • q' - (b • r' - c • t')) : s • p = a • q - (b • r - c • t) := by
  rw [← hp, ← hq, ← hr, ← ht]
  exact eq

private theorem real_of_complex_sum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {w : K} {r : Fin 3 → ℝ} {a : Fin 3 → K} (h : w = ∑ j, (r j : ℂ) • a j) :
    w = ∑ j, r j • a j :=
  h.trans (Finset.sum_congr rfl fun _ _ => Complex.coe_smul _ _)

private theorem real_of_complex_combination {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {w p q : K} {r s : ℝ} (h : w = (r : ℂ) • p - (s : ℂ) • q) :
    w = r • p - s • q := by
  rwa [Complex.coe_smul, Complex.coe_smul] at h

private theorem complex_of_real_identity {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {s a b c : ℝ} {p q r t : K}
    (h : s • p = a • q - (b • r - c • t)) :
    (s : ℂ) • p = (a : ℂ) • q - ((b : ℂ) • r - (c : ℂ) • t) := by
  rwa [Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul]

private theorem tagCurry_radial {g : Fin 3 → Column 6 H} {R : Column 6 H}
    (hR : ∀ᵐ z ∂(volume : Measure (Euclid 6)), R z = ∑ j, tagX z j • g j z) :
    ∀ᵐ x ∂(volume : Measure Phys),
      tagCurry H R x = ∑ j, ((x j : ℝ) : ℂ) • tagCurry H (g j) x := by
  filter_upwards [tagCurry_ae_eq_slice R, ae_all_iff.mpr fun j => tagCurry_ae_eq_slice (g j),
    ae_slices_of_ae hR] with x a b e
  refine Lp.ext ?_
  filter_upwards [a, ae_all_iff.mpr b, e, column_sum (fun j => x j)
    (fun j => tagCurry H (g j) x)] with y a b e f
  rw [f, a, e]
  exact Finset.sum_congr rfl fun j _ => by rw [b j, tagX_jointTagCoords_symm]

private theorem tagCurry_combination {p q w : Column 6 H} {r s : Phys → ℝ}
    (eq : ∀ᵐ z ∂(volume : Measure (Euclid 6)), w z = r (tagX z) • p z - s (tagX z) • q z) :
    ∀ᵐ x ∂(volume : Measure Phys),
      tagCurry H w x = (r x : ℂ) • tagCurry H p x - (s x : ℂ) • tagCurry H q x := by
  filter_upwards [tagCurry_ae_eq_slice w, tagCurry_ae_eq_slice p, tagCurry_ae_eq_slice q,
      ae_slices_of_ae eq]
    with x a b c e
  refine Lp.ext ?_
  filter_upwards [a, b, c, e, column_comb (r x) (s x) (tagCurry H p x) (tagCurry H q x)]
    with y a b c e f
  rw [tagX_jointTagCoords_symm] at e
  exact combination_transport a e b c f

private theorem ae_of_gradient_columns (i : Fin 3) {h R P Q : Column 6 H}
    (identity : ∀ᵐ x ∂(volume : Measure Phys), ((‖x‖ ^ 2 : ℝ) : ℂ) • tagCurry H h x =
      (x i : ℂ) • tagCurry H R x -
        ((x (i + 1) : ℂ) • tagCurry H P x - (x (i + 2) : ℂ) • tagCurry H Q x)) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), ‖tagX z‖ ^ 2 • h z =
      tagX z i • R z - (tagX z (i + 1) • P z - tagX z (i + 2) • Q z) := by
  have left : AEStronglyMeasurable (fun z : Euclid 6 => ‖tagX z‖ ^ 2 • h z) volume :=
    (tagX.continuous.norm.pow 2).aestronglyMeasurable.smul (Lp.aestronglyMeasurable h)
  have coordinate (j : Fin 3) (w : Column 6 H) :
      AEStronglyMeasurable (fun z : Euclid 6 => tagX z j • w z) volume :=
    ((EuclideanSpace.proj j : Phys →L[ℝ] ℝ).continuous.comp
      tagX.continuous).aestronglyMeasurable.smul (Lp.aestronglyMeasurable w)
  refine ae_eq_of_ae_slices left ((coordinate i R).sub
    ((coordinate (i + 1) P).sub (coordinate (i + 2) Q))) ?_
  filter_upwards [tagCurry_ae_eq_slice h, tagCurry_ae_eq_slice R, tagCurry_ae_eq_slice P,
      tagCurry_ae_eq_slice Q,
    identity] with x a b c e f
  have values := column_identity (‖x‖ ^ 2) (x i) (x (i + 1)) (x (i + 2)) f
  filter_upwards [a, b, c, e, values] with y a b c e f
  rw [tagX_jointTagCoords_symm]
  exact identity_transport a b c e f

/-- The tail commutes with `x · ∇` and `x × ∇`, and these fields determine the gradient. -/
theorem twoTagTail_gradient (d : ℕ) {u : Column 6 H} {g : Fin 3 → Column 6 H}
    (hg : ∀ i, HasCoordinateDerivative (letterX i) u (g i)) {R : Column 6 H}
        {L : Fin 3 → Column 6 H}
    (hR : ∀ᵐ z ∂(volume : Measure (Euclid 6)), R z = ∑ j, tagX z j • g j z)
    (hL : ∀ k, ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      L k z = tagX z (k + 1) • g (k + 2) z - tagX z (k + 2) • g (k + 1) z) :
    ∃ h : Fin 3 → Column 6 H,
      (∀ i, HasCoordinateDerivative (letterX i) (LiftRegularity.twoTagTail d u) (h i)) ∧
      ∀ i, ∀ᵐ z ∂(volume : Measure (Euclid 6)), ‖tagX z‖ ^ 2 • h i z =
        tagX z i • LiftRegularity.twoTagTail d R z -
          (tagX z (i + 1) • LiftRegularity.twoTagTail d (L (i + 2)) z -
            tagX z (i + 2) • LiftRegularity.twoTagTail d (L (i + 1)) z) := by
  obtain ⟨h, derivative, identity⟩ := conj_gradient (tagCurry H) d
    (fun i t => coordinateDifference (letterX i) t) tagCurry_coordinateDifference_letterX (u :=
        u) (g := g) (R := R)
    (L := L) hg
    (by
      filter_upwards [tagCurry_radial hR] with x hx
      exact real_of_complex_sum hx)
    (fun k => by
      filter_upwards [tagCurry_combination (r := fun x => x (k + 1)) (s := fun x => x (k + 2))
        (hL k)] with x hx
      exact real_of_complex_combination hx)
  refine ⟨h, derivative, fun i => ae_of_gradient_columns i ?_⟩
  filter_upwards [identity i] with x hx
  exact complex_of_real_identity hx

end ThermalCrystals.Ground.LiftRegularity

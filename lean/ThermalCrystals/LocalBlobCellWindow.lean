import ThermalCrystals.BlobBudget
import ThermalCrystals.GreenLocalRepresentative
import ThermalCrystals.NeutralField

/-! # Scaled Fourier orbital pairs in the physical supercell -/

noncomputable section
open MeasureTheory Metric Set Finset
open scoped ContDiff
namespace ThermalCrystals.BlobBudget

private abbrev I₃ := Fin 3 → ℤ
private abbrev V₃ := Fin 3 → ℝ

private def imageAt (S : Lattice) (v : V₃) (m : I₃) : Phys :=
  fromCoord S (v + fun i => (m i : ℝ))

private theorem image_sub (S : Lattice) (v : V₃) (m n : I₃) :
    imageAt S v m - imageAt S v n = greenLatticeVector S (m-n) := by
  unfold imageAt greenLatticeVector
  rw [← show ∀ x y : V₃, fromCoord S (x-y) = fromCoord S x - fromCoord S y from
    fun x y => by simp only [fromCoord, Matrix.mulVec_sub, WithLp.toLp_sub]]
  congr 1
  ext i
  simp

private theorem root_ball {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0<a)
    {y x : Phys} (hx : blobRoot u a y x ≠ 0) : dist x y < a := by
  have h : u (a⁻¹ • (x-y)) ≠ 0 := fun h => hx (by simp [blobRoot,h])
  have b := hu.root_test.2.2 (subset_tsupport u h)
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
    ← div_eq_inv_mul] at b
  simpa [dist_eq_norm] using (div_lt_iff₀ ha).mp b

private theorem image_unique {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (y : Phys)
    (v : V₃) {m n : I₃} (hm : blobRoot u a y (imageAt S v m) ≠ 0)
    (hn : blobRoot u a y (imageAt S v n) ≠ 0) : m=n := by
  by_contra ne
  have hmin := (greenInjectivityRadius_spec S).2.2 (m-n) (sub_ne_zero.mpr ne)
  rw [← image_sub S v m n, ← dist_eq_norm] at hmin
  have ht := dist_triangle_right (imageAt S v m) (imageAt S v n) y
  linarith [root_ball hu ha hm, root_ball hu ha hn]

/-- The local Fourier cube has physical side `b`. Translations affect the
phase and the envelope together, even when their support crosses a cell face. -/
def cellWindowPhase (b : ℝ) (y : Phys) (k : I₃) (x : Phys) : ℝ :=
  2*Real.pi * ∑ i, (k i : ℝ) * ((x i - y i)/b)

def cellWindowPair (S : Lattice) (u : Phys → ℝ) (a b : ℝ) (y : Phys)
    (k : I₃) (θ : Cell) : ℝ × ℝ :=
  (periodizedSmear S (fun x => blobRoot u a y x * Real.cos (cellWindowPhase b y k x)) θ,
   periodizedSmear S (fun x => blobRoot u a y x * Real.sin (cellWindowPhase b y k x)) θ)

private theorem all_lifts (θ : Cell) : ∃ v : V₃, toCell v = θ :=
  (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
    ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective θ

/-- Only one lift can contribute to a tagged pair. The two real columns
recover the translated, periodized square pointwise on every face. -/
theorem cellWindowPair_density {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (b : ℝ)
    (y : Phys) (k : I₃) (θ : Cell) :
    (cellWindowPair S u a b y k θ).1^2 + (cellWindowPair S u a b y k θ).2^2 =
      periodizedSmear S (fun x => (blobRoot u a y x)^2) θ := by
  obtain ⟨v,rfl⟩ := all_lifts θ
  simp only [cellWindowPair, periodizedSmear_toCell]
  let g (m : I₃) := blobRoot u a y (imageAt S v m)
  let p (m : I₃) := cellWindowPhase b y k (imageAt S v m)
  change (∑' m, g m * Real.cos (p m))^2 + (∑' m, g m * Real.sin (p m))^2 = ∑' m, (g m)^2
  by_cases h : ∃ m, g m ≠ 0
  · obtain ⟨m,hm⟩ := h
    have hz (n) (ne : n≠m) : g n=0 := by_contra fun hn => ne (image_unique hu S ha hsmall y v hn hm)
    rw [tsum_eq_single m (fun n hn => by rw [hz n hn,zero_mul]),
      tsum_eq_single m (fun n hn => by rw [hz n hn,zero_mul]),
      tsum_eq_single m (fun n hn => by simp [hz n hn]),mul_pow,mul_pow,← mul_add,
      Real.cos_sq_add_sin_sq,mul_one]
  · push Not at h
    simp [h]

/-- Exact normalization in physical volume, including the affine Jacobian
`a³` and the conversion from torus probability to supercell volume. -/
theorem cellWindowPair_mass {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (b : ℝ)
    (y : Phys) (k : I₃) :
    (∫ θ, ((cellWindowPair S u a b y k θ).1^2 + (cellWindowPair S u a b y k θ).2^2)
      ∂cellMeasure S) = 1 := by
  simp_rw [cellWindowPair_density hu S ha hsmall]
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') y
  have hs : ContDiff ℝ ∞ (blobRoot u a y) := contDiff_const.mul ht.1
  have hc : HasCompactSupport (blobRoot u a y) := ht.2.1.mul_left
  exact (periodizedSmear_mass S (hs.pow 2) (hc.comp_left (g := fun t : ℝ => t^2)
    (by norm_num))).trans (blob_mass hu ha y)


/-- The tagged physical pair vanishes outside the projected closed gate,
including all copies of a tag meeting a seam. -/
theorem cellWindowPair_outside {u : Phys → ℝ} (S : Lattice) (a b : ℝ) (y : Phys) (k : I₃)
    {D : Set Phys} (hs : tsupport (blobRoot u a y) ⊆ D) {θ : Cell}
    (hout : θ ∉ greenProjection S '' D) : cellWindowPair S u a b y k θ = (0,0) := by
  obtain ⟨v,rfl⟩ := all_lifts θ
  have hz (m : I₃) : blobRoot u a y (imageAt S v m) = 0 := by
    by_contra hn
    apply hout
    refine ⟨_,hs (subset_tsupport _ hn),?_⟩
    change toCell (toCoord S (fromCoord S _)) = toCell v
    rw [toCoord_fromCoord]
    funext i
    change ((v i + (m i : ℝ) : ℝ) : UnitAddCircle) = (v i : UnitAddCircle)
    rw [AddCircle.coe_add,show (((m i : ℝ) : UnitAddCircle)) = 0 from
      (AddCircle.coe_eq_zero_iff _).mpr ⟨m i,by simp⟩,add_zero]
  unfold cellWindowPair
  simp only [periodizedSmear_toCell]
  change (∑' m, blobRoot u a y (imageAt S v m) * _, ∑' m, blobRoot u a y (imageAt S v m) * _) = _
  simp [hz]


/-- At a torus point every multiplier of one tagged envelope uses the same
physical image. The zero alternative includes faces outside the projected ball. -/
theorem cellWindow_common_lift {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (y : Phys) (θ : Cell) :
    (∀ p : Phys → ℝ, periodizedSmear S (fun x => blobRoot u a y x * p x) θ = 0) ∨
      ∃ x, greenProjection S x = θ ∧ dist x y < a ∧ ∀ p : Phys → ℝ,
        periodizedSmear S (fun z => blobRoot u a y z * p z) θ = blobRoot u a y x * p x := by
  obtain ⟨v,rfl⟩ := all_lifts θ
  by_cases hit : ∃ m, blobRoot u a y (imageAt S v m) ≠ 0
  · obtain ⟨m,hm⟩ := hit
    refine Or.inr ⟨imageAt S v m,?_,root_ball hu ha hm,?_⟩
    · change toCell (toCoord S (fromCoord S _)) = toCell v
      rw [toCoord_fromCoord]
      funext i
      change ((v i + (m i : ℝ) : ℝ) : UnitAddCircle) = (v i : UnitAddCircle)
      rw [AddCircle.coe_add,show (((m i : ℝ) : UnitAddCircle)) = 0 from
        (AddCircle.coe_eq_zero_iff _).mpr ⟨m i,by simp⟩,add_zero]
    · intro p
      rw [periodizedSmear_toCell]
      apply tsum_eq_single m
      intro n ne
      have zero : blobRoot u a y (imageAt S v n) = 0 :=
        by_contra fun hn => ne (image_unique hu S ha hsmall y v hn hm)
      exact mul_eq_zero_of_left zero _
  · push Not at hit
    left
    intro p
    rw [periodizedSmear_toCell]
    change (∑' m, blobRoot u a y (imageAt S v m) * p (imageAt S v m)) = 0
    simp [hit]

/-- Exact physical quadratic form of a transported multiplier. In particular
one may insert a whole trigonometric polynomial before taking its norm. -/
theorem cellWindow_multiplier_norm {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (y : Phys)
    {p : Phys → ℝ} (hp : ContDiff ℝ ∞ p) :
    (∫ θ, (periodizedSmear S (fun x => blobRoot u a y x * p (a⁻¹ • (x-y))) θ)^2
      ∂cellMeasure S) = ∫ z, (u z * p z)^2 := by
  let P := fun x : Phys => p (a⁻¹ • (x-y))
  let g := blobRoot u a y
  have point (θ) : (periodizedSmear S (fun x => g x * P x) θ)^2 =
      periodizedSmear S (fun x => (g x * P x)^2) θ := by
    have eqn : (fun x => (g x * P x)^2) = fun x => g x * (g x * (P x)^2) := by
      ext x; ring
    rw [eqn]
    rcases cellWindow_common_lift hu S ha hsmall y θ with h | ⟨x,_,_,h⟩
    · rw [h P,h (fun x => g x * (P x)^2)]; norm_num
    · rw [h P,h (fun x => g x * (P x)^2)]; ring
  change (∫ θ, (periodizedSmear S (fun x => g x * P x) θ)^2 ∂cellMeasure S) = _
  simp_rw [point]
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') y
  have hs : ContDiff ℝ ∞ g := contDiff_const.mul ht.1
  have hP : ContDiff ℝ ∞ P := hp.comp (show ContDiff ℝ ∞ (fun x : Phys => a⁻¹ • (x-y)) by fun_prop)
  have hc : HasCompactSupport g := ht.2.1.mul_left
  rw [periodizedSmear_mass S ((hs.mul hP).pow 2)
    ((hc.mul_right).comp_left (g := fun t : ℝ => t^2) (by norm_num))]
  change (∫ x, (Real.sqrt ((a^3)⁻¹) * u (a⁻¹ • (x-y)) * p (a⁻¹ • (x-y)))^2) = _
  simp_rw [mul_assoc,mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity : 0 ≤ (a^3)⁻¹)]
  let f := fun z => (u z * p z)^2
  change (∫ x, (a^3)⁻¹ * f (a⁻¹ • (x-y))) = ∫ z, f z
  rw [integral_const_mul,integral_sub_right_eq_self (fun x => f (a⁻¹ • x)) y,
    Measure.integral_comp_inv_smul_of_nonneg volume f ha.le,finrank_euclideanSpace_fin,
    smul_eq_mul,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]

end ThermalCrystals.BlobBudget

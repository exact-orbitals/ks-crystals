module

public import ThermalCrystals.BumpProfile
public import ThermalCrystals.GreenLocalRepresentative
public import ThermalCrystals.NeutralField

/-! Localized Fourier modes on the supercell. The square root of a bump of radius `a` centred at
`y` is multiplied by a cosine and a sine and then periodized. As long as `a` is at most half the
shortest period, the translates do not overlap. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Finset
open scoped ContDiff
namespace ThermalCrystals.Crowding

/-- The point of `ℝ³` with reduced coordinates `v + m`. -/
private def imageAt (S : Lattice) (v : CoordVector) (m : FourierMode) : Phys :=
  fromCoord S (v + fun i => (m i : ℝ))

private theorem image_sub (S : Lattice) (v : CoordVector) (m n : FourierMode) :
    imageAt S v m - imageAt S v n = greenLatticeVector S (m-n) := by
  unfold imageAt greenLatticeVector
  rw [← show ∀ x y : CoordVector, fromCoord S (x-y) = fromCoord S x - fromCoord S y from
    fun x y => by simp only [fromCoord, Matrix.mulVec_sub, WithLp.toLp_sub]]
  congr 1
  ext i
  simp

private theorem root_ball {u : Phys → ℝ} (hu : UnitBump u) {a : ℝ} (ha : 0<a)
    {y x : Phys} (hx : bumpRoot u a y x ≠ 0) : dist x y < a := by
  have h : u (a⁻¹ • (x-y)) ≠ 0 := fun h => hx (by simp [bumpRoot,h])
  have b := hu.root_test.2.2 (subset_tsupport u h)
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
    ← div_eq_inv_mul] at b
  simpa [dist_eq_norm] using (div_lt_iff₀ ha).mp b

private theorem image_unique {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (y : Phys)
    (v : CoordVector) {m n : FourierMode} (hm : bumpRoot u a y (imageAt S v m) ≠ 0)
    (hn : bumpRoot u a y (imageAt S v n) ≠ 0) : m=n := by
  by_contra ne
  have hmin := (greenInjectivityRadius_spec S).2.2 (m-n) (sub_ne_zero.mpr ne)
  rw [← image_sub S v m n, ← dist_eq_norm] at hmin
  have ht := dist_triangle_right (imageAt S v m) (imageAt S v n) y
  linarith [root_ball hu ha hm, root_ball hu ha hn]

/-- The phase `2π k · (x - y) / b` of the Fourier mode `k` on a cube of side `b`. -/
def cellWindowPhase (b : ℝ) (y : Phys) (k : FourierMode) (x : Phys) : ℝ :=
  2*Real.pi * ∑ i, (k i : ℝ) * ((x i - y i)/b)

/-- The localized cosine and sine with frequency `k` as functions on the supercell. -/
def cellWindowPair (S : Lattice) (u : Phys → ℝ) (a b : ℝ) (y : Phys)
    (k : FourierMode) (θ : Cell) : ℝ × ℝ :=
  (periodizedSmear S (fun x => bumpRoot u a y x * Real.cos (cellWindowPhase b y k x)) θ,
   periodizedSmear S (fun x => bumpRoot u a y x * Real.sin (cellWindowPhase b y k x)) θ)

private theorem all_lifts (θ : Cell) : ∃ v : CoordVector, toCell v = θ :=
  (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
    ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective θ

/-- The sum of the squares of the cosine and the sine is the periodized bump, for every frequency.
-/
theorem cellWindowPair_density {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (b : ℝ)
    (y : Phys) (k : FourierMode) (θ : Cell) :
    (cellWindowPair S u a b y k θ).1^2 + (cellWindowPair S u a b y k θ).2^2 =
      periodizedSmear S (fun x => (bumpRoot u a y x)^2) θ := by
  obtain ⟨v,rfl⟩ := all_lifts θ
  simp only [cellWindowPair, periodizedSmear_toCell]
  let g (m : FourierMode) := bumpRoot u a y (imageAt S v m)
  let p (m : FourierMode) := cellWindowPhase b y k (imageAt S v m)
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

/-- The integral of this sum over the supercell is one. -/
theorem cellWindowPair_mass {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (b : ℝ)
    (y : Phys) (k : FourierMode) :
    (∫ θ, ((cellWindowPair S u a b y k θ).1^2 + (cellWindowPair S u a b y k θ).2^2)
      ∂cellMeasure S) = 1 := by
  simp_rw [cellWindowPair_density hu S ha hsmall]
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') y
  have hs : ContDiff ℝ ∞ (bumpRoot u a y) := contDiff_const.mul ht.1
  have hc : HasCompactSupport (bumpRoot u a y) := ht.2.1.mul_left
  exact (periodizedSmear_mass S (hs.pow 2) (hc.comp_left (g := fun t : ℝ => t^2)
    (by norm_num))).trans (bump_mass hu ha y)

/-- Both functions vanish outside the projection of a set that contains the support of the bump.
-/
theorem cellWindowPair_outside {u : Phys → ℝ} (S : Lattice) (a b : ℝ) (y : Phys) (k : FourierMode)
    {D : Set Phys} (hs : tsupport (bumpRoot u a y) ⊆ D) {θ : Cell}
    (hout : θ ∉ greenProjection S '' D) : cellWindowPair S u a b y k θ = (0,0) := by
  obtain ⟨v,rfl⟩ := all_lifts θ
  have hz (m : FourierMode) : bumpRoot u a y (imageAt S v m) = 0 := by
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
  change (∑' m, bumpRoot u a y (imageAt S v m) * _, ∑' m, bumpRoot u a y (imageAt S v m) * _) = _
  simp [hz]

/-- At each point of the supercell at most one translate contributes, and it is the same for all
multipliers of the bump. -/
theorem cellWindow_common_lift {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (y : Phys) (θ : Cell) :
    (∀ p : Phys → ℝ, periodizedSmear S (fun x => bumpRoot u a y x * p x) θ = 0) ∨
      ∃ x, greenProjection S x = θ ∧ dist x y < a ∧ ∀ p : Phys → ℝ,
        periodizedSmear S (fun z => bumpRoot u a y z * p z) θ = bumpRoot u a y x * p x := by
  obtain ⟨v,rfl⟩ := all_lifts θ
  by_cases hit : ∃ m, bumpRoot u a y (imageAt S v m) ≠ 0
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
      have zero : bumpRoot u a y (imageAt S v n) = 0 :=
        by_contra fun hn => ne (image_unique hu S ha hsmall y v hn hm)
      exact mul_eq_zero_of_left zero _
  · push Not at hit
    left
    intro p
    rw [periodizedSmear_toCell]
    change (∑' m, bumpRoot u a y (imageAt S v m) * p (imageAt S v m)) = 0
    simp [hit]

/-- The `L²` norm over the supercell of the periodized product of the bump with a function of `(x
- y)/a` equals the integral over `ℝ³` in the scaled variable. -/
theorem cellWindow_multiplier_norm {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (hsmall : a ≤ greenInjectivityRadius S) (y : Phys)
    {p : Phys → ℝ} (hp : ContDiff ℝ ∞ p) :
    (∫ θ, (periodizedSmear S (fun x => bumpRoot u a y x * p (a⁻¹ • (x-y))) θ)^2
      ∂cellMeasure S) = ∫ z, (u z * p z)^2 := by
  let P := fun x : Phys => p (a⁻¹ • (x-y))
  let g := bumpRoot u a y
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

end ThermalCrystals.Crowding

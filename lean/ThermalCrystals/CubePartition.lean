module

public import ThermalCrystals.WeightedDerivatives
public import ThermalCrystals.NeutralFieldMove

/-!
# Smooth cutoffs on small cubes near a point of the torus

A neighbourhood of a point of the torus is identified with a neighbourhood of the origin in `ℝ³`
and covered by cubes of side `h`. The cutoffs of the cubes are supported in cubes of twice the
size, and at most `125` of them overlap at any point. The change of a potential between two points
of one cube is bounded by the field energy near the cube. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal
namespace ThermalCrystals.CubePartition
open Interacting (electronCount)

/-- A smooth cutoff on the line, equal to one on `[-1/16, 1/16]` and supported in `[-1/8, 1/8]`. -/
def smallCutoff : ContDiffBump (0 : ℝ) := ⟨1/16, 1/8, by norm_num, by norm_num⟩
/-- A smooth cutoff on the line, equal to one on `[-1/8, 1/8]` and supported in `[-1/4, 1/4]`. -/
def mediumCutoff : ContDiffBump (0 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
/-- A smooth cutoff on the line, equal to one on `[-1, 1]` and supported in `[-2, 2]`. -/
def largeCutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- A function on `[-1/2, 1/2)` as a function on the circle. -/
def liftCircle (f : ℝ → ℝ) : UnitAddCircle → ℝ := AddCircle.liftIco 1 (-(1/2)) f

private lemma wrap_near {f : ℝ → ℝ} (hf : ∀ t, 1/4 ≤ |t| → f t = 0)
    {t : ℝ} (ht : |t| < 3/4) : liftCircle f (t : UnitAddCircle) = f t := by
  obtain ⟨hl,hu⟩ := abs_lt.mp ht
  by_cases hlo : t < -(1/2)
  · rw [← AddCircle.coe_add_period (1 : ℝ) t]
    rw [liftCircle, AddCircle.liftIco_coe_apply (show t+1 ∈ Ico (-(1/2):ℝ) (-(1/2)+1) from ⟨by linarith,by linarith⟩)]
    rw [hf _ (le_abs_self _ |>.trans' (by linarith)), hf _ (neg_le_abs _ |>.trans' (by linarith))]
  by_cases hhi : 1/2 ≤ t
  · have he : ((t-1 : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
      simp
    rw [← he,liftCircle,AddCircle.liftIco_coe_apply (show t-1 ∈ Ico (-(1/2):ℝ) (-(1/2)+1) from ⟨by linarith,by linarith⟩)]
    rw [hf _ (neg_le_abs _ |>.trans' (by linarith)), hf _ (le_abs_self _ |>.trans' (by linarith))]
  exact AddCircle.liftIco_coe_apply ⟨by linarith,by linarith⟩

private lemma smooth_wrap {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hf : ∀ t, 1/4 ≤ |t| → f t = 0) :
    ContDiff ℝ ∞ (fun t : ℝ => liftCircle f (t : UnitAddCircle)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let r : ℝ := AddCircle.equivIco 1 (-(1/2)) (t : UnitAddCircle)
  have hr := (AddCircle.equivIco 1 (-(1/2)) (t : UnitAddCircle)).2
  change -(1/2) ≤ r ∧ r < -(1/2)+1 at hr
  have he : (r : UnitAddCircle) = (t : UnitAddCircle) := AddCircle.coe_equivIco
  have hnear : ∀ᶠ y : ℝ in 𝓝 t, |y-t+r| < 3/4 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
      change |t-t+r| < 3/4
      rw [sub_self,zero_add]; exact abs_lt.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩)
  have hdiff : ContDiff ℝ ∞ (fun y : ℝ => f (y-t+r)) := hs.comp (by fun_prop)
  apply hdiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  have hc : ((y-t+r : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
    rw [AddCircle.coe_add, AddCircle.coe_sub, he]; abel
  rw [← hc, wrap_near hf hy]

private lemma smallCutoff_eq_zero (t : ℝ) (h : 1/4 ≤ |t|) : smallCutoff t = 0 :=
  smallCutoff.zero_of_le_dist (by simpa [smallCutoff,Real.dist_eq] using (show 1/8 ≤ |t| by linarith))
private lemma coord_zero (t : ℝ) (h : 1/4 ≤ |t|) : mediumCutoff t * t = 0 := by
  rw [mediumCutoff.zero_of_le_dist (by simpa [mediumCutoff,Real.dist_eq] using h),zero_mul]

/-- The representative of `x d - a d` in `[-1/2, 1/2)`. -/
def cubeCoord (a x : Cell) (d : Fin 3) : ℝ :=
  AddCircle.equivIco 1 (-(1/2)) (x d - a d)

private lemma rel_coe (a x : Cell) (d : Fin 3) :
    ((cubeCoord a x d : ℝ) : UnitAddCircle) = x d-a d := AddCircle.coe_equivIco

lemma liftCircle_cubeCoord (f : ℝ → ℝ) (a x : Cell) (d : Fin 3) :
    liftCircle f (x d-a d) = f (cubeCoord a x d) := by
  conv_lhs => rw [← rel_coe a x d]
  exact AddCircle.liftIco_coe_apply (AddCircle.equivIco 1 (-(1/2)) (x d-a d)).2

/-- The displacement from `a` to `x` in `ℝ³`, for the representative of `x - a` with reduced
coordinates in `[-1/2, 1/2)`. -/
def displacement (S : Lattice) (a x : Cell) : CoordVector := S.A.mulVec (cubeCoord a x)

/-- The displacement from `a` to `x` in `ℝ³`, cut off smoothly away from `a`. -/
def cubeDisplacement (S : Lattice) (a x : Cell) : CoordVector :=
  S.A.mulVec (fun d => liftCircle (fun t => mediumCutoff t*t) (x d-a d))
/-- A smooth cutoff on the torus near `a`. -/
def cubeMask (a x : Cell) : ℝ := ∏ d, liftCircle smallCutoff (x d-a d)

/-- The cutoff of the cube `c` of side `h`, in coordinates about `a`. -/
def theta (S : Lattice) (a : Cell) (h : ℝ) (c : FourierMode) (x : Cell) : ℝ :=
  cubeMask a x * ∏ d, largeCutoff (cubeDisplacement S a x d / h - (c d : ℝ))

private lemma component_smooth (f : ℝ → ℝ) (hs : ContDiff ℝ ∞ f)
    (hf : ∀ t, 1/4 ≤ |t| → f t = 0) (a : Cell) (d : Fin 3) :
    IsSmoothCell (fun x => liftCircle f (x d-a d)) := by
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective (a d)
  change ContDiff ℝ ∞ (fun x : CoordVector => liftCircle f ((x d : UnitAddCircle) - a d))
  rw [← hb]
  simp_rw [← AddCircle.coe_sub]
  have hd : ContDiff ℝ ∞ (fun x : CoordVector => x d-b) := by fun_prop
  exact (smooth_wrap hs hf).comp hd

theorem smooth_theta (S : Lattice) (a : Cell) (h : ℝ) (c : FourierMode) :
    IsSmoothCell (theta S a h c) := by
  have hg := component_smooth _ smallCutoff.contDiff smallCutoff_eq_zero a
  have hw := component_smooth _ (mediumCutoff.contDiff.mul contDiff_id) coord_zero a
  unfold IsSmoothCell at hg hw ⊢
  unfold theta cubeMask cubeDisplacement Matrix.mulVec dotProduct
  have hb : ContDiff ℝ ∞ (largeCutoff : ℝ → ℝ) := largeCutoff.contDiff
  fun_prop (disch := first | apply hg | apply hw | exact hb)

private lemma smallCutoff_mem_Icc (a x : Cell) (d : Fin 3) :
    liftCircle smallCutoff (x d-a d) ∈ Icc (0:ℝ) 1 := by
  rw [liftCircle_cubeCoord]; exact ⟨smallCutoff.nonneg,smallCutoff.le_one⟩

private lemma mask_range (a x : Cell) : cubeMask a x ∈ Icc (0:ℝ) 1 := by
  exact ⟨Finset.prod_nonneg (fun i _ => (smallCutoff_mem_Icc a x i).1),
    Finset.prod_le_one₀ (fun i _ => (smallCutoff_mem_Icc a x i).1) (fun i _ => (smallCutoff_mem_Icc a x i).2)⟩

theorem theta_range (S : Lattice) (a : Cell) (h : ℝ) (c : FourierMode) (x : Cell) :
    theta S a h c x ∈ Icc (0:ℝ) 1 := by
  have hp : (∏ d, largeCutoff (cubeDisplacement S a x d/h-(c d:ℝ))) ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg (fun _ _ => largeCutoff.nonneg),
     Finset.prod_le_one₀ (fun _ _ => largeCutoff.nonneg) (fun _ _ => largeCutoff.le_one)⟩
  exact ⟨mul_nonneg (mask_range a x).1 hp.1,(mul_le_mul_of_nonneg_right (mask_range a x).2 hp.1).trans (by simpa using hp.2)⟩

lemma cubeDisplacement_eq_on_mask {a x : Cell} (hm : cubeMask a x ≠ 0) (S : Lattice) :
    (∀ d, |cubeCoord a x d| < 1/8) ∧ cubeDisplacement S a x = displacement S a x := by
  have small (d : Fin 3) : |cubeCoord a x d| < 1/8 := by
    by_contra! hn
    apply hm
    apply Finset.prod_eq_zero (Finset.mem_univ d)
    rw [liftCircle_cubeCoord]
    exact smallCutoff.zero_of_le_dist (by simpa [smallCutoff,Real.dist_eq] using hn)
  refine ⟨small,?_⟩
  unfold cubeDisplacement displacement
  congr 1
  funext d
  rw [liftCircle_cubeCoord,mediumCutoff.one_of_mem_closedBall (by simpa [mediumCutoff,Metric.mem_closedBall,Real.dist_eq] using (small d).le),one_mul]

/-- The labels of the cubes near `y`. -/
private def neighbors (y : CoordVector) : Finset FourierMode :=
  Fintype.piFinset fun d => Finset.Icc (⌊y d⌋-2) (⌊y d⌋+2)

private lemma neighbors_card (y : CoordVector) : (neighbors y).card = 125 := by
  unfold neighbors
  rw [Fintype.card_piFinset]
  have h (d : Fin 3) : (Finset.Icc (⌊y d⌋-2) (⌊y d⌋+2)).card = 5 := by
    rw [Int.card_Icc]; omega
  simp_rw [h]
  norm_num

private lemma theta_support {S : Lattice} {a x : Cell} {h : ℝ} {c : FourierMode}
    (hne : theta S a h c x ≠ 0) :
    ∀ d, |cubeDisplacement S a x d / h - (c d : ℝ)| < 2 := by
  intro d
  by_contra! hn
  apply hne
  suffices (∏ j, largeCutoff (cubeDisplacement S a x j / h - (c j : ℝ))) = 0 by simp [theta,this]
  apply Finset.prod_eq_zero (Finset.mem_univ d)
  exact largeCutoff.zero_of_le_dist (by simpa [largeCutoff,Real.dist_eq] using hn)

theorem cube_overlap (S : Lattice) (a : Cell) (h : ℝ) (s : Finset FourierMode) (x : Cell) :
    ∑ c ∈ s, (theta S a h c x)^2 ≤ 125 := by
  classical
  let y : CoordVector := fun d => cubeDisplacement S a x d / h
  let v := neighbors y
  have hmem (c : FourierMode) (hc : theta S a h c x ≠ 0) : c ∈ v := by
    apply Fintype.mem_piFinset.mpr
    intro d
    have hh := abs_lt.mp (theta_support hc d)
    change -2 < y d-(c d:ℝ) ∧ y d-(c d:ℝ) < 2 at hh
    have hl := Int.floor_le (y d)
    have hu := Int.lt_floor_add_one (y d)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast (by linarith [hh.2] : (⌊y d⌋:ℝ) - 2 ≤ (c d : ℝ))
    · have lt : c d < ⌊y d⌋ + 3 := by exact_mod_cast (by linarith [hh.1] : (c d : ℝ) < (⌊y d⌋:ℝ)+3)
      omega
  calc
    _ = ∑ c ∈ s ∩ v, (theta S a h c x)^2 := by
      symm; apply Finset.sum_subset Finset.inter_subset_left
      intro c hc hn
      have hz : theta S a h c x = 0 := by
        by_contra hne; exact hn (Finset.mem_inter.mpr ⟨hc,hmem c hne⟩)
      simp [hz]
    _ ≤ ∑ _c ∈ s ∩ v, (1:ℝ) := Finset.sum_le_sum fun c _ => by
      have hu := theta_range S a h c x
      nlinarith [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
    _ ≤ 125 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := v))).trans
        (neighbors_card y).le

/-- The labels of the cubes of side `h` that cover the cube `[-R, R]³`. -/
def labels (R h : ℝ) : Finset FourierMode :=
  Fintype.piFinset fun _ => Finset.Icc ⌊-R/h⌋ ⌊R/h⌋

/-- The points whose displacement from `a` has components at most `R + 3h₀`. -/
def patch (S : Lattice) (a : Cell) (R h₀ : ℝ) : Set Cell :=
  {x | ∀ d, |cubeCoord a x d| < 1/8 ∧ |displacement S a x d| ≤ R+3*h₀}

theorem input_support {S : Lattice} {a x : Cell} {R h h₀ : ℝ} (hh : 0 < h)
    (hh₀ : h ≤ h₀) {c : FourierMode} (hc : c ∈ labels R h) (hx : theta S a h c x ≠ 0) :
    x ∈ patch S a R h₀ := by
  have hm : cubeMask a x ≠ 0 := fun hz => hx (by simp [theta,hz])
  obtain ⟨hs,he⟩ := cubeDisplacement_eq_on_mask hm S
  intro d
  refine ⟨hs d,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    have hp := abs_lt.mp (theta_support hx d) <;> rw [he] at hp <;>
    have hc' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc d) <;>
    have hl : (⌊-R/h⌋:ℝ) ≤ (c d:ℝ) := by exact_mod_cast hc'.1
  · have hlow : -R/h-1 ≤ (c d:ℝ) := by linarith [Int.lt_floor_add_one (-R/h)]
    have hg : -R/h-3 ≤ displacement S a x d / h := by linarith [hp.1]
    have hm' := (le_div_iff₀ hh).mp hg
    field_simp [hh.ne'] at hm'
    nlinarith
  · have hh' : (c d:ℝ) ≤ (⌊R/h⌋:ℝ) := by exact_mod_cast hc'.2
    have hg : displacement S a x d / h ≤ R/h + 2 := by linarith [hp.2,Int.floor_le (R/h)]
    have hm' := (div_le_iff₀ hh).mp hg
    field_simp [hh.ne'] at hm'
    nlinarith

lemma cubeCoord_add_toCoord (S : Lattice) (a : Cell) (v : Phys)
    (hv : ∀ d, |toCoord S v d| ≤ 1/16) :
    cubeCoord a (a + toCell (toCoord S v)) = toCoord S v := by
  funext d
  have hm : (a + toCell (toCoord S v)) d - a d = ((toCoord S v d : ℝ) : UnitAddCircle) := by
    simp [toCell]
  unfold cubeCoord
  rw [hm]
  have hh : toCoord S v d ∈ Ico (-(1/2):ℝ) (-(1/2)+1) := by
    constructor <;> linarith [(abs_le.mp (hv d)).1,(abs_le.mp (hv d)).2]
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hh)

/-- The displacement from `a` to `a + v` is `v`, for small `v`. -/
theorem centered_displacement (S : Lattice) (a : Cell) (v : Phys)
    (hv : ∀ d, |toCoord S v d| ≤ 1/16) :
    let x := a + toCell (toCoord S v)
    displacement S a x = fun d => v d := by
  let x := a + toCell (toCoord S v)
  have hr := cubeCoord_add_toCoord S a v hv
  change S.A.mulVec (cubeCoord a x) = _
  rw [hr]
  exact congrArg (fun z : Phys => fun d => z d) (fromCoord_toCoord S v)

/-- The sum over the electrons of the squared cutoff of the cube `c`. -/
def tagWeight {N : ℕ} (S : Lattice) (a : Cell) (h : ℝ) (c : FourierMode)
    (q : SectorConfig N) : ℝ := ∑ i, theta S a h c (q i).1 ^ 2

theorem tags_overlap {N : ℕ} (S : Lattice) (a : Cell) (R h h₀ : ℝ)
    (hh : 0 < h) (hh₀ : h ≤ h₀) (q : SectorConfig N) :
    ∑ c ∈ labels R h, tagWeight S a h c q ≤ 125 * electronCount (patch S a R h₀) q := by
  classical
  let p := patch S a R h₀
  unfold tagWeight
  rw [Finset.sum_comm]
  let active := Finset.univ.filter (fun i : Fin N => (q i).1 ∈ p)
  calc
    _ = ∑ i ∈ active, ∑ c ∈ labels R h, theta S a h c (q i).1 ^ 2 := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hn
      apply Finset.sum_eq_zero
      intro c hc
      have hz : theta S a h c (q i).1 = 0 := by
        by_contra he; exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, input_support hh hh₀ hc he⟩)
      simp [hz]
    _ ≤ ∑ _i ∈ active, (125:ℝ) := Finset.sum_le_sum fun i _ => cube_overlap ..
    _ = _ := by simp [active,p,electronCount,mul_comm]

/-- The centre of the cube `c`. -/
def center (h : ℝ) (c : FourierMode) : Phys := WithLp.toLp 2 (fun d => h * (c d : ℝ))

/-- The displacement from `a` to `x` as a point of `ℝ³`. -/
def inputPoint (S : Lattice) (a x : Cell) : Phys := WithLp.toLp 2 (displacement S a x)

theorem input_in_ball {S : Lattice} {a x : Cell} {h : ℝ} (hh : 0 < h) {c : FourierMode}
    (hw : theta S a h c x ≠ 0) :
    inputPoint S a x ∈ Metric.closedBall (center h c) (4*h) := by
  have hm : cubeMask a x ≠ 0 := fun hz => hw (by simp [theta,hz])
  have he := (cubeDisplacement_eq_on_mask hm S).2
  let z := inputPoint S a x - center h c
  have hau (d : Fin 3) : |z d| ≤ 2*h := by
    have hg := abs_lt.mp (theta_support hw d)
    rw [he] at hg
    have hl := (lt_div_iff₀ hh).mp (by linarith [hg.1] : (c d:ℝ)-2 < displacement S a x d/h)
    have hu := (div_lt_iff₀ hh).mp (by linarith [hg.2] : displacement S a x d/h < (c d:ℝ)+2)
    change |displacement S a x d - h*(c d:ℝ)| ≤ 2*h
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hs (d : Fin 3) : (z d)^2 ≤ (2*h)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (z d)) (hau d) 2
  have hnorm := EuclideanSpace.real_norm_sq_eq z
  simp only [Fin.sum_univ_three] at hnorm
  change dist _ _ ≤ _
  rw [dist_eq_norm]
  change ‖z‖ ≤ _
  nlinarith [hs 0,hs 1,hs 2, norm_nonneg z, sq_nonneg h]

/-- The change of the averaged potential `φ` when a charge with density `η` moves from `z` to `y`.
-/
def dipole (η φ : Phys → ℝ) (y z : Phys) : ℝ :=
  ∫ t, φ t * (η (t-y) - η (t-z))

/-- The integral of the square of `η`. -/
def smearMass (η : Phys → ℝ) : ℝ := ∫ t, ‖η t‖^2
/-- The integral of `|∇φ|²` over `O`. -/
def fieldEnergy (O : Set Phys) (φ : Phys → ℝ) : ℝ := ∫ t in O, ‖gradient φ t‖^2

/-- The squared change of the averaged potential between two points of a ball of radius `4h` is at
most a constant times `h²` times the field energy near the ball. -/
theorem dipole_square {η φ : Phys → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (he : ∀ x, η (-x) = η x)
    (hφ : ContDiff ℝ ∞ φ) {O : Set Phys} (hE : MemLp (gradient φ) 2 (volume.restrict O))
    {h : ℝ} (hh : 0 < h) {c : FourierMode} {y z : Phys}
    (hy : y ∈ Metric.closedBall (center h c) (4*h)) (hz : z ∈ Metric.closedBall (center h c) (4*h))
    (hO : ∀ v ∈ Metric.closedBall (center h c) (4*h), ∀ t ∈ tsupport η, v-t ∈ O) :
    dipole η φ y z ^ 2 ≤ 64*h^2*smearMass η*fieldEnergy O φ := by
  let V := Metric.closedBall (center h c) (4*h)
  have hh' : 0 ≤ 4*h := by positivity
  have hd : Metric.diam V ≤ 2*(4*h) := Metric.diam_closedBall hh'
  have H' : |dipole η φ y z| ≤ Metric.diam V * Real.sqrt (smearMass η) * Real.sqrt (fieldEnergy O φ) :=
    abs_integral_smear_sub_le (convex_closedBall _ _) Metric.isBounded_closedBall hy hz hη hc he hφ hO hE
  have hm : 0 ≤ smearMass η := integral_nonneg fun _ => sq_nonneg _
  have hen : 0 ≤ fieldEnergy O φ := integral_nonneg fun _ => sq_nonneg _
  have hl := H'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have Hsq := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hm,Real.sq_sqrt hen] at Hsq
  linarith only [Hsq]

/-- The change of the averaged potential plus the correction for the field of the moving charge
itself. -/
def restoredMove (η φ σ : Phys → ℝ) (y z : Phys) : ℝ :=
  dipole η φ y z + (σ 0 - σ (z-y))

private theorem plateau_on_chart (S : Lattice) (a : Cell) (h : ℝ) (c : FourierMode) (v : Phys)
    (hv : ∀ d, |toCoord S v d| ≤ 1/16) (hp : ∀ d, |v d/h-(c d:ℝ)| ≤ 1) :
    theta S a h c (a + toCell (toCoord S v)) = 1 := by
  let x := a + toCell (toCoord S v)
  have hr := cubeCoord_add_toCoord S a v hv
  have hm : cubeMask a x = 1 := by
    apply Finset.prod_eq_one
    intro d _
    rw [liftCircle_cubeCoord]
    apply smallCutoff.one_of_mem_closedBall
    change dist (cubeCoord a (a + toCell (toCoord S v)) d) 0 ≤ 1/16
    rw [hr,Real.dist_eq,sub_zero]
    exact hv d
  have hn : cubeMask a x ≠ 0 := by rw [hm]; norm_num
  change theta S a h c x = 1
  rw [theta,hm,one_mul,(cubeDisplacement_eq_on_mask hn S).2,centered_displacement S a v hv]
  apply Finset.prod_eq_one
  intro d _
  exact largeCutoff.one_of_mem_closedBall (by simpa [largeCutoff,Metric.mem_closedBall,Real.dist_eq] using hp d)

/-- Every point of the cube `[-R, R]³` has a label for which the cutoff equals one in a
neighbourhood of the point. -/
theorem core_plateau (S : Lattice) (a : Cell) {R h : ℝ} (hh : 0 < h) (v : Phys)
    (hv : ∀ d, |toCoord S v d| < 1/16) (hR : ∀ d, |v d| ≤ R) :
    ∃ c ∈ labels R h, ∀ᶠ w in 𝓝 v, theta S a h c (a + toCell (toCoord S w)) = 1 := by
  let c : FourierMode := fun d => ⌊v d/h⌋
  refine ⟨c,Fintype.mem_piFinset.mpr (fun d => Finset.mem_Icc.mpr ⟨?_,?_⟩),?_⟩
  · exact Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hR d)).1 hh.le)
  · exact Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hR d)).2 hh.le)
  have hsmall : ∀ᶠ w in 𝓝 v, ∀ d, |toCoord S w d| < 1/16 := by
    rw [Filter.eventually_all]
    intro d
    apply (isOpen_lt _ continuous_const).mem_nhds (hv d)
    unfold toCoord Matrix.mulVec dotProduct
    fun_prop
  have hcube : ∀ᶠ w : Phys in 𝓝 v, ∀ d, |w d/h-(c d:ℝ)| < 1 := by
    rw [Filter.eventually_all]
    intro d
    apply (isOpen_lt (by fun_prop) continuous_const).mem_nhds
    change |v d/h-(c d:ℝ)| < 1
    apply abs_lt.mpr
    change -1 < Int.fract (v d/h) ∧ Int.fract (v d/h) < 1
    exact ⟨(by linarith [Int.fract_nonneg (v d/h)]),Int.fract_lt_one _⟩
  filter_upwards [hsmall,hcube] with w hw hy
  exact plateau_on_chart S a h c w (fun d => (hw d).le) (fun d => (hy d).le)

/-- A fixed bounded region of `ℝ³` fits into every sufficiently large supercell. -/
theorem fits_supercell (Λ : Lattice) {L : ℕ} (hL : 1 ≤ L) (v : Phys) (D : ℝ)
    (hv : ∀ d, |toCoord Λ v d| ≤ D) (hsize : 16*D < (L:ℝ)) :
    ∀ d, |toCoord (Λ.supercell L hL) v d| < 1/16 := by
  let S := Λ.supercell L hL
  have he := toCoord_supercell_fromCoord Λ L hL (toCoord S v)
  rw [fromCoord_toCoord] at he
  have hpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  intro d
  have hd := congrFun he d
  change toCoord Λ v d = (L:ℝ)*toCoord S v d at hd
  have hab := hv d
  rw [hd,abs_mul,abs_of_pos hpos] at hab
  change |toCoord S v d| < _
  apply (lt_div_iff₀ (by norm_num : (0:ℝ)<16)).2
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left hn hpos.le]

/-- A cube that contains the supports of the charges moved within the small balls, for every `h ≤
h₀`. -/
def fieldBox (R h₀ D : ℝ) : Set Phys := {w | ∀ d, |w d| ≤ R+5*h₀+D}

theorem fixed_field_collar {η : Phys → ℝ} (hc : HasCompactSupport η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {R h h₀ : ℝ}, 0 < h → h ≤ h₀ → ∀ c ∈ labels R h,
      ∀ v ∈ Metric.closedBall (center h c) (4*h), ∀ t ∈ tsupport η, v-t ∈ fieldBox R h₀ D := by
  obtain ⟨D,hD⟩ := hc.isCompact.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro R h h₀ hh hh₀ c hc' v hv t ht d
  have hti : |t d| ≤ max D 0 := by
    exact (show |t d| ≤ ‖t‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t d).trans
      ((hD t ht).trans (le_max_left _ _))
  have hp : |v d - h*(c d:ℝ)| ≤ 4*h := by
    have hl := PiLp.norm_apply_le (v-center h c) d
    rw [← dist_eq_norm] at hl
    exact (show |v d-h*(c d:ℝ)| ≤ dist v (center h c) by simpa [center,Real.norm_eq_abs] using hl).trans hv
  have hc'' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc' d)
  have hcL : (⌊-R/h⌋:ℝ) ≤ (c d:ℝ) := by exact_mod_cast hc''.1
  have hcU : (c d:ℝ) ≤ (⌊R/h⌋:ℝ) := by exact_mod_cast hc''.2
  have h1 := (le_div_iff₀ hh).mp (hcU.trans (Int.floor_le (R/h)))
  have h2 := (div_lt_iff₀ hh).mp (show -R/h < (c d:ℝ)+1 by linarith [Int.lt_floor_add_one (-R/h)])
  change |v d-t d| ≤ R+5*h₀+max D 0
  apply abs_le.mpr
  constructor <;> linarith [h1,h2,(abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp hti).1,(abs_le.mp hti).2]

/-- The reduced coordinates of the points of a cube are bounded by a constant that depends only on
the cube and the lattice. -/
theorem primitive_chart_radius (Λ : Lattice) {R : ℝ} (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v : Phys, (∀ j, |v j| ≤ R) → ∀ d, |toCoord Λ v d| ≤ D := by
  let row := fun d : Fin 3 => ∑ j, |Λ.A⁻¹ d j| * R
  have hn (d) : 0 ≤ row d := Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) hR)
  refine ⟨∑ d, row d,Finset.sum_nonneg (fun d _ => hn d),?_⟩
  intro v hv d
  calc
    _ ≤ ∑ j, |Λ.A⁻¹ d j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ row d := Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact hv j
    _ ≤ _ := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ d)

end ThermalCrystals.CubePartition

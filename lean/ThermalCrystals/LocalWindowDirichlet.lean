import ThermalCrystals.LocalWindowPhysicalDerivative
import ThermalCrystals.LocalBlobFourierFrame

/-! # Transport of tagged orbital derivatives into the physical cell norm -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace ThermalCrystals.BlobBudget

private theorem square_on_root {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (small : a ≤ greenInjectivityRadius S) (y : Phys)
    {f : Phys → ℝ} (hf : ∀ x, blobRoot u a y x = 0 → f x = 0) (θ : Cell) :
    (periodizedSmear S f θ)^2 = periodizedSmear S (fun x => (f x)^2) θ := by
  let g := blobRoot u a y
  let p := fun x => f x / g x
  have one x : g x * p x = f x := by
    by_cases z : g x = 0
    · rw [z,zero_mul,hf x z]
    · dsimp [p]; field_simp
  have two x : g x * (g x*(p x)^2) = (f x)^2 := by rw [← one x]; ring
  rw [← funext one,show (fun x => (g x*p x)^2) = fun x => g x*(g x*(p x)^2) by ext; ring]
  rcases cellWindow_common_lift hu S ha small y θ with h | ⟨x,_,_,h⟩
  · rw [h p,h (fun x => g x*(p x)^2)]; norm_num
  · rw [h p,h (fun x => g x*(p x)^2)]; ring

/-- A directional derivative of a tagged smooth orbital has exactly its
Euclidean squared norm in the cell. The vanishing of the root derivative
at a zero of the nonnegative envelope handles internal nodal sets. -/
theorem window_dirichlet_transport {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (small : a ≤ greenInjectivityRadius S) (y v : Phys)
    {p : Phys → ℝ} (hp : ContDiff ℝ ∞ p) :
    let f := fun x => blobRoot u a y x * p x
    let d := fun x => fderiv ℝ f x v
    (∀ x, fderiv ℝ (S.lift (periodizedSmear S f)) x v = S.lift (periodizedSmear S d) x) ∧
      (∫ θ, (periodizedSmear S d θ)^2 ∂cellMeasure S) = ∫ x, (d x)^2 := by
  intro f d
  let g := blobRoot u a y
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') y
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul ht.1
  have cg : HasCompactSupport g := ht.2.1.mul_left
  have smooth : ContDiff ℝ ∞ f := hg.mul hp
  have comp : HasCompactSupport f := cg.mul_right
  refine ⟨fun x => window_periodized_derivative S (smooth.differentiable (by simp)) comp x v,?_⟩
  have vanish x (hx : g x = 0) : d x = 0 := by
    have min : IsLocalMin g x := Filter.Eventually.of_forall fun z => by
      change g x ≤ g z
      rw [hx]; exact mul_nonneg (Real.sqrt_nonneg _) (hu.root_nonneg _)
    change (fderiv ℝ (fun z => g z*p z) x) v = 0
    rw [fderiv_fun_mul ((hg.differentiable (by simp)) x) ((hp.differentiable (by simp)) x),
      hx,min.fderiv_eq_zero]; simp
  have ds : ContDiff ℝ ∞ d := (smooth.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have dc : HasCompactSupport d := comp.fderiv_apply ℝ v
  simp_rw [square_on_root hu S ha small y vanish]
  exact periodizedSmear_mass S (ds.pow 2) (dc.comp_left (g:=fun t : ℝ => t^2) (by norm_num))


private theorem line_deriv {f : Phys → ℝ} (hf : Differentiable ℝ f) (x v : Phys) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have line : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  simpa [Function.comp_def] using (hf (x+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 line

theorem phase_smooth (b : ℝ) (y : Phys) (k : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (cellWindowPhase b y k) := by
  unfold cellWindowPhase
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  have proj : ContDiff ℝ ∞ (fun x : Phys => x i) := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Phys →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul ((proj.sub contDiff_const).div_const _)

private theorem phase_line (b : ℝ) (y x v : Phys) (k : Fin 3 → ℤ) :
    HasDerivAt (fun t : ℝ => cellWindowPhase b y k (x+t • v))
      (cellWindowPhase b 0 k v) 0 := by
  have eqn : (fun t : ℝ => cellWindowPhase b y k (x+t • v)) =
      fun t => cellWindowPhase b y k x + t * cellWindowPhase b 0 k v := by
    funext t
    simp [cellWindowPhase,Fin.sum_univ_three,PiLp.add_apply,PiLp.smul_apply]
    ring
  rw [eqn]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (cellWindowPhase b 0 k v)).const_add (cellWindowPhase b y k x)

private theorem scaled_root_direction {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0<a)
    (y v : Phys) : (∫ x, (fderiv ℝ (blobRoot u a y) x v)^2) =
      a⁻¹^2 * ∫ x, (fderiv ℝ u x v)^2 := by
  let f := fun z : Phys => (fderiv ℝ u z v)^2
  have each x : (fderiv ℝ (blobRoot u a y) x v)^2 =
      ((a^3)⁻¹ * a⁻¹^2) * f (a⁻¹ • (x-y)) := by
    have aff := (((hasFDerivAt_id (𝕜:=ℝ) x).sub_const y).const_smul a⁻¹)
    have diff := ((hu.root_test.1.differentiable (by simp) _).hasFDerivAt.comp x aff).const_mul
      (Real.sqrt ((a^3)⁻¹))
    have h : fderiv ℝ (blobRoot u a y) x = _ := diff.fderiv
    rw [h]
    simp [ContinuousLinearMap.comp_apply,Real.sq_sqrt (by positivity : 0 ≤ (a^3)⁻¹),
      mul_pow,f,smul_eq_mul]
    rw [Real.sq_sqrt (by positivity : 0 ≤ a^3)]
    ring
  simp_rw [each]
  rw [integral_const_mul,integral_sub_right_eq_self (fun x => f (a⁻¹ • x)) y,
    Measure.integral_comp_inv_smul_of_nonneg volume f ha.le,finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp [f,ha.ne'] <;> rfl

/-- Exact kinetic cost of a real pair for every physical direction. The
coefficient is the reciprocal phase at cube side b, including the factor
2π. The two transported derivatives above are derivatives of the actual
periodized columns. -/
theorem cellWindowPair_directional_cost {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0<a) (small : a ≤ greenInjectivityRadius S) (b : ℝ)
    (y v : Phys) (k : Fin 3 → ℤ) :
    let g := blobRoot u a y
    let p := cellWindowPhase b y k
    let dc := fun x => fderiv ℝ (fun z => g z * Real.cos (p z)) x v
    let ds := fun x => fderiv ℝ (fun z => g z * Real.sin (p z)) x v
    (∫ θ, (periodizedSmear S dc θ)^2 ∂cellMeasure S) +
      (∫ θ, (periodizedSmear S ds θ)^2 ∂cellMeasure S) =
        a⁻¹^2 * (∫ x, (fderiv ℝ u x v)^2) + (cellWindowPhase b 0 k v)^2 := by
  intro g p dc ds
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') y
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul ht.1
  have cg : HasCompactSupport g := ht.2.1.mul_left
  have hp := phase_smooth b y k
  have hc := (window_dirichlet_transport hu S ha small y v hp.cos).2
  have hs := (window_dirichlet_transport hu S ha small y v hp.sin).2
  rw [hc,hs]
  have int {f : Phys → ℝ} (h : ContDiff ℝ ∞ f) (c : HasCompactSupport f) :
      Integrable (fun x => (fderiv ℝ f x v)^2) volume := by
    have dsmooth : ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
      (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    have hcpt : HasCompactSupport (fun x => (fderiv ℝ f x v)^2) :=
      (c.fderiv_apply ℝ v).comp_left (g:=fun t : ℝ => t^2) (by norm_num)
    exact (show Continuous (fun x => (fderiv ℝ f x v)^2) from dsmooth.continuous.pow 2).integrable_of_hasCompactSupport hcpt
  rw [← integral_add (int (hg.mul hp.cos) cg.mul_right) (int (hg.mul hp.sin) cg.mul_right)]
  have each x : dc x^2 + ds x^2 = (fderiv ℝ g x v)^2 + (g x)^2*(cellWindowPhase b 0 k v)^2 := by
    have hdc := (line_deriv ((hg.mul hp.cos).differentiable (by simp)) x v).deriv
    have hds := (line_deriv ((hg.mul hp.sin).differentiable (by simp)) x v).deriv
    have pair := window_directional_energy (line_deriv (hg.differentiable (by simp)) x v) (phase_line b y x v k)
    simpa only [zero_smul,add_zero,hdc,hds] using pair
  change (∫ x, dc x^2 + ds x^2) = _
  simp_rw [each]
  rw [integral_add (int hg cg) (((hg.pow 2).continuous.integrable_of_hasCompactSupport
    (cg.comp_left (g:=fun t : ℝ => t^2) (by norm_num))).mul_const _),
    integral_mul_const,blob_mass hu ha y,one_mul,scaled_root_direction hu ha y v]

theorem cellWindowPair_smooth {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (y : Phys) (k : Fin 3 → ℤ) :
    IsSmoothCell (fun θ => (cellWindowPair S u a b y k θ).1) ∧
    IsSmoothCell (fun θ => (cellWindowPair S u a b y k θ).2) := by
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') y
  have hg : ContDiff ℝ ∞ (blobRoot u a y) := contDiff_const.mul ht.1
  have cg : HasCompactSupport (blobRoot u a y) := ht.2.1.mul_left
  exact ⟨periodizedSmear_smooth S (hg.mul (phase_smooth b y k).cos) cg.mul_right,
    periodizedSmear_smooth S (hg.mul (phase_smooth b y k).sin) cg.mul_right⟩

end ThermalCrystals.BlobBudget

module

public import ThermalCrystals.WeightedShellPlateau

/-!
# The cutoffs of the cubes and their derivatives

The cutoff of a cube of side `h` has first derivatives of order `1/h` and second derivatives of
order `1/h²`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff
namespace ThermalCrystals.Interacting
open CubePartition RadialCountCutoff

/-- A smooth cutoff on `ℝ³`, equal to one on the cube `[-1,1]³` and supported in `[-2,2]³`. -/
def unitCube (v : Phys) : ℝ := ∏ d, largeCutoff (v d)

private theorem unitCube_smooth : ContDiff ℝ ∞ unitCube := by
  apply contDiff_prod
  exact fun d _ => largeCutoff.contDiff.comp (EuclideanSpace.proj d : Phys →L[ℝ] ℝ).contDiff

/-- This cutoff rescaled by `h` and translated to `z`. -/
def cubeCutoff (z : Phys) (h : ℝ) (u : Phys) := unitCube (h⁻¹ • (u-z))

private theorem cubeCutoff_smooth (z : Phys) (h : ℝ) : ContDiff ℝ ∞ (cubeCutoff z h) :=
  unitCube_smooth.comp (show ContDiff ℝ ∞ (fun u : Phys => h⁻¹ • (u-z)) by fun_prop)

private theorem cubeCutoff_support (z : Phys) {h : ℝ} (hh : 0 < h) :
    tsupport (cubeCutoff z h) ⊆ closedBall z (4*h) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have B (d : Fin 3) : |(x-z) d| ≤ 2*h := by
    by_contra! hn
    apply hx
    change (∏ j, largeCutoff ((h⁻¹ • (x-z) : Phys) j)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ d)
    apply largeCutoff.zero_of_le_dist
    change 2 ≤ dist (h⁻¹ * ((x-z) d)) 0
    rw [Real.dist_eq,sub_zero,abs_mul,abs_inv,abs_of_pos hh,← div_eq_inv_mul]
    exact (le_div_iff₀ hh).mpr hn.le
  have sq (d : Fin 3) : ((x-z) d)^2 ≤ (2*h)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (B d) 2
  have H := EuclideanSpace.real_norm_sq_eq (x-z)
  simp only [Fin.sum_univ_three] at H
  rw [mem_closedBall,dist_eq_norm]
  nlinarith [sq 0,sq 1,sq 2,norm_nonneg (x-z),sq_nonneg h]

private theorem cubeCutoff_compact (z : Phys) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (cubeCutoff z h) :=
  (isCompact_closedBall z (4*h)).of_isClosed_subset (isClosed_tsupport _) (cubeCutoff_support z hh)

private theorem axisDeriv_scaled (f : Phys → ℝ) (z : Phys) (r : ℝ) (d : Fin 3) :
    axisDeriv (fun x => f (r • (x-z))) d = fun x => r * axisDeriv f d (r • (x-z)) := by
  change axisDeriv (fun x => (fun v => f (r • v)) (x-z)) d = _
  rw [axisDeriv_translate (fun v : Phys => f (r • v)) z d]
  funext x
  simp [axisDeriv, fderiv_comp_smul]

private theorem axisDeriv_mul (f : Phys → ℝ) (r : ℝ) (d : Fin 3) :
    axisDeriv (fun x => r * f x) d = fun x => r * axisDeriv f d x := by
  funext x
  change fderiv ℝ (r • f) x _ = _
  rw [fderiv_const_smul_field]
  rfl

private theorem cubeCutoff_derivatives :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z x : Phys, ∀ h : ℝ, 0 < h → ∀ j : Fin 3,
      |axisDeriv (cubeCutoff z h) j x| ≤ h⁻¹*C ∧
      |axisDeriv (axisDeriv (cubeCutoff z h) j) j x| ≤ h⁻¹^2*C := by
  have cs : HasCompactSupport unitCube := by
    have e : cubeCutoff 0 1 = unitCube := by funext x; simp [cubeCutoff]
    rw [← e]
    exact cubeCutoff_compact 0 zero_lt_one
  have bnd (f : Phys → ℝ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      ∃ B : ℝ, ∀ x, |f x| ≤ B := by
    obtain ⟨B,H⟩ := hs.continuous.norm.bounded_above_of_compact_support hc.norm
    exact ⟨B, fun x => by simpa [Real.norm_eq_abs] using H x⟩
  choose A hA using fun j => bnd _ (axisDeriv_smooth unitCube_smooth j) (axisDeriv_compact cs j)
  choose B hB using fun j => bnd _ (axisDeriv_smooth (axisDeriv_smooth unitCube_smooth j) j)
    (axisDeriv_compact (axisDeriv_compact cs j) j)
  let C := 1 + ∑ j, (|A j|+|B j|)
  have nonneg : 0 ≤ ∑ j : Fin 3, (|A j|+|B j|) := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro z x h hh j
  have bound := Finset.single_le_sum (f := fun j => |A j|+|B j|)
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
  have HA : A j ≤ C := by dsimp [C]; linarith [le_abs_self (A j),abs_nonneg (B j)]
  have HB : B j ≤ C := by dsimp [C]; linarith [le_abs_self (B j),abs_nonneg (A j)]
  unfold cubeCutoff
  rw [axisDeriv_scaled,axisDeriv_mul,axisDeriv_scaled]
  simp only [abs_mul,abs_inv,abs_of_pos hh]
  constructor
  · exact mul_le_mul_of_nonneg_left ((hA ..).trans HA) (inv_nonneg.mpr hh.le)
  · rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left ((hB ..).trans HB) (sq_nonneg _)

private theorem theta_add_toCoord (S : Lattice) (a : Cell) (h : ℝ) (c : FourierMode) (v : Phys)
    (hv : ∀ d, |toCoord S v d| ≤ 1/16) :
    theta S a h c (a + toCell (toCoord S v)) = ∏ d, largeCutoff (v d / h - (c d : ℝ)) := by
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
  change theta S a h c x = _
  rw [theta,hm,one_mul,(cubeDisplacement_eq_on_mask hn S).2,centered_displacement S a v hv]

/-- The cutoff of the cube `c` of side `h` about `y`, with its first and second derivatives. -/
def shellCubeProfile (S : Lattice) (y : Phys) {h : ℝ} (hh : 0 < h) (c : FourierMode) :
    WeightedDerivatives.Profile S :=
  compactProfilePeriodization S (f := cubeCutoff (y+center h c) h) (by exact cubeCutoff_smooth _ h)
    (by exact cubeCutoff_compact _ hh)

/-- On a sufficiently large supercell all cubes lie in the neighbourhood of `y` that is identified
with a subset of `ℝ³`. -/
theorem eventually_shell_cube_chart (Λ : Lattice) {R h₀ : ℝ} (hR : 0 ≤ R) (hh₀ : 0 < h₀) :
    ∀ᶠ l : ℕ in atTop, ∀ hl : 1 ≤ l, ∀ (y : Phys) (h : ℝ), 0 < h → h ≤ h₀ →
      ∀ c ∈ labels R h, ∀ u ∈ closedBall (y+center h c) (4*h),
        ∀ d, |toCoord (Λ.supercell l hl) (u-y) d| ≤ 1/16 := by
  obtain ⟨D,_,bounds⟩ := primitive_chart_radius Λ (by linarith : 0 ≤ R+5*h₀)
  obtain ⟨L,hL⟩ := exists_nat_gt (16*D)
  filter_upwards [eventually_ge_atTop L] with l hlL
  intro hl y h hh small c hc u hu d
  have size := hL.trans_le (show (L:ℝ) ≤ l by exact_mod_cast hlL)
  exact (fits_supercell Λ hl (u-y) D (bounds _ (shell_cube_ball_axis y hh small hc hu)) size d).le

private theorem cubeCutoff_on_chart (S : Lattice) (y u : Phys) {h : ℝ} (hh : 0 < h) (c : FourierMode)
    (hv : ∀ d, |toCoord S (u-y) d| ≤ 1/16) :
    cubeCutoff (y+center h c) h u = shellCubeCutoff S (toCell (toCoord S y)) h c (greenProjection S u) := by
  have add : greenProjection S u = toCell (toCoord S y) + toCell (toCoord S (u-y)) := by
    conv_lhs => rw [show u = y+(u-y) by abel]
    change toCell (toCoord S (y+(u-y))) = _
    rw [show toCoord S (y+(u-y)) = toCoord S y + toCoord S (u-y) from Matrix.mulVec_add _ _ _]
    rfl
  change cubeCutoff _ h u = theta S _ h c _
  rw [add,theta_add_toCoord S _ _ _ _ hv]
  unfold cubeCutoff unitCube
  apply Finset.prod_congr rfl
  intro d _
  congr 1
  change h⁻¹*(u d-(y d+h*(c d:ℝ))) = (u d-y d)/h-(c d:ℝ)
  field_simp
  ring

/-- The cutoff and its derivatives vanish outside the ball of radius `4h` about the centre of the
cube, and the derivatives are bounded by `C/h` and `C/h²`. -/
theorem shell_cube_profile_estimate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Lattice) (y : Phys) (h : ℝ) (hh : 0 < h) (c : FourierMode),
      4*h < greenInjectivityRadius S →
      (∀ u ∈ closedBall (y+center h c) (4*h), ∀ d, |toCoord S (u-y) d| ≤ 1/16) →
      let P := shellCubeProfile S y hh c
      let V := greenProjection S '' closedBall (y+center h c) (4*h)
      P.val = shellCubeCutoff S (toCell (toCoord S y)) h c ∧
      ∀ (x : Cell) (d : Fin 3), |P.d d x| ≤ h⁻¹*C ∧ |P.dd d x| ≤ h⁻¹^2*C ∧
        (x ∉ V → P.val x = 0 ∧ P.d d x = 0 ∧ P.dd d x = 0) := by
  obtain ⟨C,hC,H⟩ := cubeCutoff_derivatives
  refine ⟨C,hC,?_⟩
  intro S y h hh c fit chart P V
  let z := y+center h c
  obtain ⟨_,L,_,left,_⟩ := Crowding.windowCutoff_lift S z (by positivity : 0 ≤ 4*h) fit
  have eqn (x : Cell) (d : Fin 3) :
      P.val x = V.indicator (fun t => cubeCutoff z h (L t)) x ∧
      P.d d x = V.indicator (fun t => axisDeriv (cubeCutoff z h) d (L t)) x ∧
      P.dd d x = V.indicator (fun t => axisDeriv (axisDeriv (cubeCutoff z h) d) d (L t)) x :=
    compactProfile_chart S (cubeCutoff_smooth z h)
    (cubeCutoff_compact z hh) L left (cubeCutoff_support z hh) x d
  constructor
  · ext x
    rw [(eqn x 0).1]
    by_cases hx : x ∈ V
    · obtain ⟨u,hu,rfl⟩ := hx
      rw [indicator_of_mem (show greenProjection S u ∈ V from ⟨u,hu,rfl⟩),left u hu]
      exact cubeCutoff_on_chart S y u hh c (chart u hu)
    · rw [indicator_of_notMem hx]
      symm
      by_contra nz
      apply hx
      let a := toCell (toCoord S y)
      let v := inputPoint S a x
      have hv : v ∈ closedBall (center h c) (4*h) := input_in_ball hh nz
      refine ⟨y+v, by simpa [z,mem_closedBall] using hv, ?_⟩
      change toCell (toCoord S (y+v)) = x
      rw [show toCoord S (y+v) = toCoord S y + toCoord S v from Matrix.mulVec_add _ _ _]
      exact chart_inputPoint S (toCoord S y) x
  · intro x d
    rw [(eqn x d).2.1,(eqn x d).2.2,(eqn x d).1]
    by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx]
      exact ⟨(H z (L x) h hh d).1,(H z (L x) h hh d).2,fun off => (off hx).elim⟩
    · simp only [indicator_of_notMem hx,abs_zero]
      have C0 : 0 ≤ C := by linarith
      exact ⟨by positivity,by positivity,by simp⟩

/-- The cutoff of the electron count is constant near the cubes, so the derivatives of the two
cutoffs do not overlap. -/
theorem shell_cube_cutoff_geometry :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Lattice) (y : Phys) (R h₀ a h : ℝ) (hh : 0 < h)
      (ha : 0 < a) (c : FourierMode), c ∈ labels R h → h ≤ h₀ → 3*(R+5*h₀) < a →
      4*h < greenInjectivityRadius S → 2*a < greenInjectivityRadius S →
      (∀ u ∈ closedBall (y+center h c) (4*h), ∀ d, |toCoord S (u-y) d| ≤ 1/16) →
      let P := shellCubeProfile S y hh c
      let χ := countProfile_cartesian S y ha
      P.val = shellCubeCutoff S (toCell (toCoord S y)) h c ∧
      ∀ (d : Fin 3) (x : Cell),
        ((χ.d d x = 0 ∧ χ.dd d x = 0) ∨ (P.val x = 0 ∧ P.d d x = 0)) ∧
        (P.d d x)^2 ≤ (h⁻¹*C)^2 * χ.val x ∧
        (P.dd d x)^2 ≤ (h⁻¹^2*C)^2 * (countWindow S y a).indicator 1 x := by
  obtain ⟨C,hC,H⟩ := shell_cube_profile_estimate
  refine ⟨C,hC,?_⟩
  intro S y R h₀ a h hh ha c hc small cover fit fitχ chart P χ
  let V := greenProjection S '' closedBall (y+center h c) (4*h)
  obtain ⟨val,bounds⟩ := H S y h hh c fit chart
  obtain ⟨_,L,_,left,_⟩ := Crowding.windowCutoff_lift S y (by positivity : 0 ≤ 2*a) fitχ
  refine ⟨val,?_⟩
  intro d x
  obtain ⟨b₁,b₂,off⟩ := bounds x d
  by_cases hx : x ∈ V
  · obtain ⟨u,hu,rfl⟩ := hx
    have axis := shell_cube_ball_axis y hh small hc hu
    have bound : dist u y ≤ 3*(R+5*h₀) := by
      rw [dist_eq_norm]; exact norm_le_three_mul ((abs_nonneg _).trans (axis 0)) axis
    have near : u ∈ ball y a := mem_ball.mpr (bound.trans_lt cover)
    have wide : u ∈ closedBall y (2*a) := mem_closedBall.mpr (by linarith)
    have win : greenProjection S u ∈ countWindow S y a := ⟨u,wide,rfl⟩
    have pe : χ.val (greenProjection S u) = 1 := countProfile_plateau S y ha fitχ _ ⟨u,by
      rw [mem_closedBall]; linarith,rfl⟩
    obtain ⟨_,dv,ddv⟩ := countProfile_chart S y ha L left (greenProjection S u) d
    have flat := TaggedHessian.ballCount_flat y ha near d
    have mem : greenProjection S u ∈ greenProjection S '' closedBall y (2*a) := win
    rw [indicator_of_mem mem,left u wide] at dv ddv
    refine ⟨Or.inl ⟨dv.trans flat.1,ddv.trans flat.2⟩,?_,?_⟩
    · rw [pe,mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b₁ 2
    · rw [indicator_of_mem win,Pi.one_apply,mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b₂ 2
  · obtain ⟨v,dv,ddv⟩ := off hx
    refine ⟨Or.inr ⟨v,dv⟩,?_,?_⟩
    · rw [show P.d d x = 0 from dv,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (profile_nonneg S y ha fitχ x)
    · rw [show P.dd d x = 0 from ddv,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) x)

/-- The squares of the derivatives, summed over the cubes with the weight `K^m`, are at most a
constant times `K` to the power `weightedShellDegree m`. -/
theorem weighted_shell_cutoff_bound {R h₀ : ℝ} (hR : 0 ≤ R) (hh₀ : 0 < h₀)
    (C : ℝ) (m b : ℕ) (hb : b ≤ 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : ℝ, 1 ≤ K →
      let h := weightedShellSpacing h₀ K m
      K^m * ((labels R h).card : ℝ) * (h⁻¹^b*C)^2 ≤ A*K^(weightedShellDegree m) := by
  let W := (2*R+2*h₀)^3
  let n := 3+2*b
  let A := W*h₀⁻¹^n*C^2
  have wpos : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro K hK h
  have pos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨hh,small⟩ := weightedShellSpacing_bounds hK hh₀ m
  have card := shell_labels_card_le hR hh small
  have deg : 5*m+8 ≤ weightedShellDegree m := le_max_right ..
  have db : (b:ℝ) ≤ 2 := by exact_mod_cast hb
  have hd : (5:ℝ)*m+8 ≤ (weightedShellDegree m:ℝ) := by exact_mod_cast deg
  have exponent : (m:ℝ)+(((m:ℝ)+2)*(n:ℝ))/2 ≤ (weightedShellDegree m:ℝ) := by
    dsimp only [n]
    push_cast
    have prod := mul_le_mul_of_nonneg_left db (show 0 ≤ (m:ℝ)+2 by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    _ ≤ K^m * (W*h⁻¹^3) * (h⁻¹^b*C)^2 := by gcongr
    _ = W * (K^m * h⁻¹^n) * C^2 := by
      dsimp only [n]; rw [pow_add,pow_mul]; ring
    _ = A * K^((m:ℝ)+((m:ℝ)+2)*n/2) := by
      dsimp only [h,A]
      rw [weightedShellSpacing_inv_pow pos,Real.rpow_add pos,Real.rpow_natCast]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast K (weightedShellDegree m)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK exponent)
        (by dsimp [A]; positivity)

end ThermalCrystals.Interacting

import ThermalCrystals.NearbyResolvent
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.Tannery

/-! Backward Euler on the spectral resolution of the same ground.
Each fibre uses normalized reduced-cell Haar measure. -/
open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
namespace ThermalCrystals.GridMinimizer
open Passage Uniqueness
local notation "H" => Lp ℂ 2 μcell
variable {L : Lattice} {v g : Cell → ℝ} {κ : Fin 3 → ℝ} {e : ℝ}
local notation "G" => (fun x : Cell => (g x : ℂ))
local notation "I" => (fun x : Cell => (g x : ℂ)⁻¹)

private theorem step_le {gap h : ℝ} (hl : 0 ≤ gap) (hh : 0 ≤ h) : |(1+h*gap)⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg hh hl])

private theorem heat_le {gap t : ℝ} (hl : 0 ≤ gap) (ht : 0 ≤ t) : |Real.exp (-(t*gap))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]; exact neg_nonpos.mpr (mul_nonneg ht hl)

def nearbyPhysicalStep (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i) (h : ℝ) (hh : 0 ≤ h) : H →L[ℂ] H :=
  basisMultiplier (hilbertBasis E) (fun i => (1+h*(E.ε i-e))⁻¹) zero_le_one
    (fun i => step_le (sub_nonneg.mpr (he i)) hh)

def nearbyPhysicalHeat (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i) (t : ℝ) (ht : 0 ≤ t) : H →L[ℂ] H :=
  basisMultiplier (hilbertBasis E) (fun i => Real.exp (-(t*(E.ε i-e)))) zero_le_one
    (fun i => heat_le (sub_nonneg.mpr (he i)) ht)

def nearbyEulerStep (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (hg : MemLp G ∞ μcell) (hi : MemLp I ∞ μcell) (h : ℝ) (hh : 0 ≤ h) : H →L[ℂ] H :=
  (groundMul I hi).comp ((nearbyPhysicalStep E he h hh).comp (groundMul G hg))

def nearbyHeat (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (hg : MemLp G ∞ μcell) (hi : MemLp I ∞ μcell) (t : ℝ) (ht : 0 ≤ t) : H →L[ℂ] H :=
  (groundMul I hi).comp ((nearbyPhysicalHeat E he t ht).comp (groundMul G hg))

theorem nearbyPhysicalHeat_coeff (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i) (t : ℝ) (ht : 0 ≤ t)
    (x : H) (i : ℕ) :
    (hilbertBasis E).repr (nearbyPhysicalHeat E he t ht x) i =
      (Real.exp (-(t*(E.ε i-e))) : ℂ) * (hilbertBasis E).repr x i := basisMultiplier_coeff _ _ _ _ _ _

private theorem step_coeff (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i) (h : ℝ) (hh : 0 ≤ h)
    (x : H) (i : ℕ) : (hilbertBasis E).repr (nearbyPhysicalStep E he h hh x) i =
      (((1+h*(E.ε i-e))⁻¹:ℝ):ℂ) * (hilbertBasis E).repr x i := basisMultiplier_coeff _ _ _ _ _ _

private theorem step_pow_coeff (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i) (h : ℝ) (hh : 0 ≤ h)
    (x : H) (i n : ℕ) : (hilbertBasis E).repr (((nearbyPhysicalStep E he h hh)^n) x) i =
      ((((1+h*(E.ε i-e))⁻¹)^n:ℝ):ℂ) * (hilbertBasis E).repr x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,step_coeff,ih,pow_succ']
    push_cast; ring

theorem nearby_euler_scalar_limit (t gap : ℝ) :
    Tendsto (fun n : ℕ => ((1+(t/n)*gap)⁻¹)^n) atTop (𝓝 (Real.exp (-(t*gap)))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (t*gap)).inv₀ (Real.exp_pos _).ne'
  simpa only [← inv_pow,Real.exp_neg,show ∀ n : ℕ, t / n * gap = t*gap/n by intro; ring] using h

/-- The diagonal Euler approximants converge strongly for every original
L² vector. Domination is by its summable squared basis coefficients. -/
theorem nearby_physical_euler_tendsto (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (t : ℝ) (ht : 0 ≤ t) (x : H) :
    Tendsto (fun n : ℕ => ((nearbyPhysicalStep E he (t/n) (by positivity))^n) x)
      atTop (𝓝 (nearbyPhysicalHeat E he t ht x)) := by
  let b := hilbertBasis E
  let U (n : ℕ) := ((nearbyPhysicalStep E he (t/n) (by positivity))^n) x
  let V := nearbyPhysicalHeat E he t ht x
  let c (n i : ℕ) := (((1+(t/n)*(E.ε i-e))⁻¹)^n - Real.exp (-(t*(E.ε i-e))))
  have hdiff (n i : ℕ) : b.repr (U n - V) i = (c n i : ℂ)*b.repr x i := by
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, b, U, V, step_pow_coeff, nearbyPhysicalHeat_coeff,c]
    push_cast; ring
  have hlim (i : ℕ) : Tendsto (fun n => c n i) atTop (𝓝 0) := by
    simpa [c] using (nearby_euler_scalar_limit t (E.ε i-e)).sub_const (Real.exp (-(t*(E.ε i-e))))
  have hmaj (n i : ℕ) : |c n i| ≤ 1 := by
    let gap := E.ε i-e
    have hl : 0 ≤ gap := sub_nonneg.mpr (he i)
    have hw : 0 ≤ (1+t/n*gap)⁻¹ := by positivity
    have hw' := step_le hl (show 0 ≤ t/(n:ℝ) by positivity)
    rw [abs_of_nonneg hw] at hw'
    have he' := heat_le hl ht
    rw [abs_of_pos (Real.exp_pos _)] at he'
    exact abs_le.mpr ⟨by dsimp [c]; linarith [pow_nonneg hw n],by
      dsimp [c]; linarith [pow_le_one₀ hw hw' (n:=n),Real.exp_pos (-(t*gap))]⟩
  have hsum : Summable (fun i => ‖b.repr x i‖^2) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp (b.repr x).property
  have hdct := tendsto_tsum_of_dominated_convergence (𝓕:=atTop)
    (f:=fun n i => ‖b.repr (U n-V) i‖^2) (g:=fun _ : ℕ => (0:ℝ)) hsum
    (fun i => by
      simp_rw [hdiff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      simpa using (((hlim i).abs.mul_const ‖b.repr x i‖).pow 2)) <|
    Eventually.of_forall fun n i => by
      rw [hdiff,Real.norm_of_nonneg (sq_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _) (hmaj n i)
  have hs (n : ℕ) : ‖U n-V‖^2 = ∑' i, ‖b.repr (U n-V) i‖^2 := by
    rw [←b.repr.norm_map (U n-V)]
    simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (b.repr (U n-V))
  have hsq : Tendsto (fun n => ‖U n-V‖^2) atTop (𝓝 0) := by
    simpa only [←hs,tsum_zero] using hdct
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq

private theorem ground_cancel (hg : MemLp G ∞ μcell) (hi : MemLp I ∞ μcell)
    (hn : ∀ᵐ t ∂μcell, g t ≠ 0) (x : H) :
    groundMul G hg (groundMul I hi x) = x ∧ groundMul I hi (groundMul G hg x) = x := by
  constructor
  · apply Lp.ext
    filter_upwards [groundMul_ae G hg (groundMul I hi x), groundMul_ae I hi x,hn] with t h h' hh
    change (groundMul G hg (groundMul I hi x)) t = x t
    rw [h,h',←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hh : (g t:ℂ)≠0),one_mul]
  · apply Lp.ext
    filter_upwards [groundMul_ae I hi (groundMul G hg x), groundMul_ae G hg x,hn] with t h h' hh
    change (groundMul I hi (groundMul G hg x)) t = x t
    rw [h,h',←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hh : (g t:ℂ)≠0),one_mul]

private theorem conjugate_power (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (hg : MemLp G ∞ μcell) (hi : MemLp I ∞ μcell) (hn : ∀ᵐ t ∂μcell, g t ≠ 0)
    (h : ℝ) (hh : 0 ≤ h) (n : ℕ) (x : H) :
    ((nearbyEulerStep E he hg hi h hh)^n) x =
      groundMul I hi (((nearbyPhysicalStep E he h hh)^n) (groundMul G hg x)) := by
  induction n with
  | zero => simpa using (ground_cancel hg hi hn x).2.symm
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_apply_eq_comp]
    change groundMul I hi (nearbyPhysicalStep E he h hh (groundMul G hg (groundMul I hi _))) = _
    rw [(ground_cancel hg hi hn _).1]

theorem nearby_euler_heat_tendsto (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (hg : MemLp G ∞ μcell) (hi : MemLp I ∞ μcell) (hn : ∀ᵐ t ∂μcell, g t ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) (x : H) :
    Tendsto (fun n : ℕ => ((nearbyEulerStep E he hg hi (t/n) (by positivity))^n) x)
      atTop (𝓝 (nearbyHeat E he hg hi t ht x)) := by
  refine (((groundMul I hi).continuous.tendsto _).comp
    (nearby_physical_euler_tendsto E he t ht (groundMul G hg x))).congr fun n => ?_
  exact (conjugate_power E he hg hi hn _ _ n x).symm

theorem nearby_euler_step_one (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (hg : MemLp G ∞ μcell) (hi : MemLp I ∞ μcell) :
    nearbyEulerStep E he hg hi 1 zero_le_one = nearbyGroundResolvent E e he g hg hi := by
  ext x : 1
  change groundMul I hi (nearbyPhysicalStep E he 1 zero_le_one (groundMul G hg x)) =
    groundMul I hi (nearbyPhysicalResolvent E e he (groundMul G hg x))
  congr 1
  apply (hilbertBasis E).repr.injective
  apply lp.ext
  funext i
  simp only [step_coeff,one_mul,nearbyPhysicalResolvent,spectralResolvent_coeff]
  rw [show 1+(E.ε i-e) = E.ε i+(1-e) by ring]

/-- Spectral coefficients and multiplication identity for the nearby heat of
the unit weighted input, in the normalization of the actual fibre density. -/
theorem nearby_heat_one_data (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (hg : MemLp G ∞ μcell) (hi : MemLp I ∞ μcell) (hn : ∀ᵐ t ∂μcell, g t ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) :
    let one : H := (memLp_const (μ:=μcell) (p:=2) (1:ℂ)).toLp (fun _ => 1)
    let u := nearbyHeat E he hg hi t ht one
    let y := nearbyPhysicalHeat E he t ht (groundMul G hg one)
    (∀ i, (hilbertBasis E).repr y i = (Real.exp (-t*(E.ε i-e)):ℂ) * inner2 (E.φ i) G) ∧
      ((y : Cell → ℂ) =ᵐ[μcell] fun x => (g x:ℂ)*u x) := by
  intro one u y
  have h1 : (one : Cell → ℂ) =ᵐ[μcell] fun _ => 1 := (memLp_const (μ:=μcell) (p:=2) (1:ℂ)).coeFn_toLp
  have hg' : (groundMul G hg one : Cell → ℂ) =ᵐ[μcell] G := by
    filter_upwards [groundMul_ae G hg one,h1] with x hx hx'
    rw [hx,hx',mul_one]
  constructor
  · intro i
    dsimp only [y]; rw [nearbyPhysicalHeat_coeff, HilbertBasis.repr_apply_apply,hilbertBasis_apply,
      eigenvector_inner,neg_mul]
    rw [MeasurableEigen.inner2_congr_ae (Filter.EventuallyEq.rfl : E.φ i =ᵐ[μcell] E.φ i) hg']
  · have hu : groundMul G hg u = y := (ground_cancel hg hi hn y).1
    exact hu ▸ groundMul_ae G hg u

private theorem physical_increment (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (h : ℝ) (hh : 0 ≤ h) (x : H) :
    let P := nearbyPhysicalStep E he h hh
    let R := nearbyPhysicalResolvent E e he
    P (R x) - R x = (h:ℂ) • P (R x-x) := by
  apply (hilbertBasis E).repr.injective
  apply lp.ext
  funext i
  simp only [map_sub,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_sub,Pi.sub_apply,
    step_coeff,nearbyPhysicalResolvent,spectralResolvent_coeff]
  have hl := sub_nonneg.mpr (he i)
  have h₁ : ((1+h*(E.ε i-e):ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show 1+h*(E.ε i-e) ≠ 0 by linarith [mul_nonneg hh hl])
  have h₂ : ((E.ε i+(1-e):ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show E.ε i+(1-e) ≠ 0 by linarith)
  simp only [Complex.ofReal_inv]
  field_simp [h₁,h₂]; push_cast; ring

theorem nearby_euler_increment (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (hg : MemLp G ∞ μcell) (hi : MemLp I ∞ μcell) (hn : ∀ᵐ t ∂μcell, g t ≠ 0)
    (h : ℝ) (hh : 0 ≤ h) (x : H) :
    let P := nearbyEulerStep E he hg hi h hh
    let R := nearbyGroundResolvent E e he g hg hi
    P (R x) - R x = (h:ℂ) • P (R x-x) := by
  let y := groundMul G hg x
  let u := nearbyPhysicalResolvent E e he y
  let A := nearbyPhysicalStep E he h hh
  change groundMul I hi (A (groundMul G hg (groundMul I hi u))) - groundMul I hi u =
    (h:ℂ) • groundMul I hi (A (groundMul G hg (groundMul I hi u-x)))
  rw [(ground_cancel hg hi hn u).1,map_sub,(ground_cancel hg hi hn u).1,←map_sub,←map_smul]
  exact congrArg (groundMul I hi) (physical_increment E he h hh y)

/-- Essential sup bound on an ordinary L² representative; the same null sets
are available under a positive bounded ground weight. -/
def NearbyBound (x : H) (D : ℝ) : Prop := ∀ᵐ t ∂μcell, ‖x t‖ ≤ D

private theorem bound_add {x y : H} {a b : ℝ} (hx : NearbyBound x a) (hy : NearbyBound y b) :
    NearbyBound (x+y) (a+b) := by
  filter_upwards [hx,hy,Lp.coeFn_add x y] with t h₁ h₂ ht
  rw [ht]; exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

private theorem bound_neg {x : H} {a : ℝ} (hx : NearbyBound x a) : NearbyBound (-x) a := by
  filter_upwards [hx,Lp.coeFn_neg x] with t h ht
  simpa only [ht,Pi.neg_apply,norm_neg] using h

private theorem bound_smul {x : H} {a h : ℝ} (hh : 0 ≤ h) (hx : NearbyBound x a) :
    NearbyBound ((h:ℂ) • x) (h*a) := by
  filter_upwards [hx,Lp.coeFn_smul (h:ℂ) x] with t h₁ ht
  rw [ht,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left h₁ hh

/-- The constants in this finite bridge are independent of the L² operator norm
of multiplication or division by g. -/
theorem nearby_euler_telescoping (P : H →L[ℂ] H) (x r : H) {h δ : ℝ} (hh : 0 ≤ h)
    (hclose : NearbyBound (r-x) δ)
    (hcontract : ∀ (y : H) (a : ℝ), NearbyBound y a → NearbyBound (P y) a)
    (hinc : P r-r = (h:ℂ) • P (r-x)) (n : ℕ) :
    NearbyBound ((P^n) x-x) ((2+n*h)*δ) := by
  have hp (k : ℕ) {y : H} {a : ℝ} (hy : NearbyBound y a) : NearbyBound ((P^k) y) a := by
    induction k with
    | zero => simpa using hy
    | succ k ih => rw [pow_succ',mul_apply_eq_comp]; exact hcontract _ _ ih
  have hs : NearbyBound (P r-r) (h*δ) := hinc ▸ bound_smul hh (hcontract _ _ hclose)
  have hr (k : ℕ) : NearbyBound ((P^k) r-r) (k*(h*δ)) := by
    induction k with
    | zero =>
      change NearbyBound (r-r) ((0:ℝ)*(h*δ))
      rw [sub_self,zero_mul]
      filter_upwards [Lp.coeFn_zero ℂ 2 μcell] with t ht
      rw [ht]; simp
    | succ k ih =>
      have ha := bound_add (hcontract _ _ ih) hs
      rw [map_sub,sub_add_sub_cancel] at ha
      rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,add_mul,one_mul]
      exact ha
  have outer := hp n (bound_neg hclose)
  rw [neg_sub,map_sub] at outer
  have hall := bound_add (bound_add outer (hr n)) hclose
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at hall
  convert hall using 1; ring

/-- A uniform bound on the unit resolvent gives a heat bound at any fixed
positive time once the small-step resolvents contract essential suprema. -/
theorem nearby_heat_close_of_resolvent_close (E : Eigenbasis L v κ) (he : ∀ i, e ≤ E.ε i)
    (hg : MemLp G ∞ μcell) (hi : MemLp I ∞ μcell) (hn : ∀ᵐ t ∂μcell, g t ≠ 0)
    (x : H) {δ t : ℝ} (ht : 0 < t)
    (hclose : NearbyBound (nearbyGroundResolvent E e he g hg hi x-x) δ)
    (hcontract : ∀ h : ℝ, ∀ hh : 0 < h, h ≤ 1 → ∀ y a,
      NearbyBound y a → NearbyBound (nearbyEulerStep E he hg hi h hh.le y) a) :
    NearbyBound (nearbyHeat E he hg hi t ht.le x-x) ((2+t)*δ) := by
  let U (n : ℕ) := ((nearbyEulerStep E he hg hi (t/n) (by positivity))^n) x-x
  have hlim : Tendsto U atTop (𝓝 (nearbyHeat E he hg hi t ht.le x-x)) :=
    (nearby_euler_heat_tendsto E he hg hi hn t ht.le x).sub_const x
  obtain ⟨φ,hφ,hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hsmall : ∀ᶠ n : ℕ in atTop, t/(n:ℝ) < 1 :=
    (tendsto_const_div_atTop_nhds_zero_nat t).eventually_lt_const zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hsmall.and (eventually_gt_atTop 0))
  have hb (n : ℕ) (hn' : N ≤ n) : NearbyBound (U n) ((2+t)*δ) := by
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (hN n hn').2
    have hh : 0 < t/n := div_pos ht hn₀
    have h := nearby_euler_telescoping _ x _ hh.le hclose (hcontract _ hh (hN n hn').1.le)
      (nearby_euler_increment E he hg hi hn _ hh.le x) n
    simpa only [show (n:ℝ)*(t/n)=t by field_simp] using h
  have hall : ∀ n : ℕ, ∀ᵐ y ∂μcell, N ≤ n → ‖U n y‖ ≤ (2+t)*δ :=
    fun n => by by_cases hn' : N ≤ n
                · exact (hb n hn').mono fun _ h _ => h
                · exact Eventually.of_forall fun _ h => (hn' h).elim
  filter_upwards [ae_all_iff.2 hall,hseq] with y hy hyt
  exact le_of_tendsto hyt.norm (hφ.tendsto_atTop.eventually_ge_atTop N |>.mono fun k hk => hy (φ k) hk)

end ThermalCrystals.GridMinimizer

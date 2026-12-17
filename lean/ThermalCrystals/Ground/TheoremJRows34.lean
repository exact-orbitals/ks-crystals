import ThermalCrystals.Ground.TheoremJRowsBasic

/-!
# Theorem J: rows 3 and 4

Proofs of `theoremJ_row3_statement` (the potential term `−⟨W_yΞ, a_k⟩`) and
`theoremJ_row4_statement` (lower degrees in the `B` term).

Row 3: the linear, scalar and remainder pieces are `O(T^{17/4})` or `O(T^{9/2})` before
projection; the quadratic piece splits into `y_b y_c σ_{bc}(X, 0)`, even in `y` and killed by
`Π₁`, and `y_b y_c (σ_{bc} − σ_{bc}(X, 0)) = O(T²)·o(T²)`.
Row 4: `Π₁` commutes with `radialTransfer` (which keeps the radius), so the spectator part and
the `p(0)` pair part are Lemma A projected; the `p(y) − p(0)` pair part is `O(s)·O(T^{13/4})`;
the power `≥ 2` part is `r^q·o(r^{3/2}s^{1/2})`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-! ## Helpers -/

theorem chartPi1_zero_fun : chartPi1 (fun _ : Chart d => (0 : ℂ)) = fun _ => 0 := by
  have := chartPi1_mul_left (d := d) (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ))
  simpa using this

/-- Additivity of `Π₁` over a finite sum at a point whose sphere slices are integrable. -/
theorem chartPi1_finsetSum_at {ι : Type*} (s : Finset ι) {F : ι → Chart d → ℂ} {z : Chart d}
    (h : ∀ i ∈ s,
      Integrable (fun ω : sphere (0 : Phys) 1 => F i (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure) :
    chartPi1 (fun z' => ∑ i ∈ s, F i z') z = ∑ i ∈ s, chartPi1 (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chartPi1_zero_fun]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [chartPi1_add_at (h a (Finset.mem_insert_self _ _))
      (integrable_finsetSum _ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem theoremJ_isBigO_rpow_mul {f g : Chart d → ℂ} {p q : ℝ} (hpq : p + q ≠ 0)
    (hf : f =O[𝓝 0] fun z => radius z ^ p) (hg : g =O[𝓝 0] fun z => radius z ^ q) :
    (fun z => f z * g z) =O[𝓝 0] fun z => radius z ^ (p + q) :=
  (hf.mul hg).congr_right fun z => (Real.rpow_add' (radius_nonneg z) hpq).symm

theorem theoremJ_isLittleO_rpow_mul {f g : Chart d → ℂ} {p q : ℝ} (hpq : p + q ≠ 0)
    (hf : f =O[𝓝 0] fun z => radius z ^ p) (hg : g =o[𝓝 0] fun z => radius z ^ q) :
    (fun z => f z * g z) =o[𝓝 0] fun z => radius z ^ (p + q) :=
  (hf.mul_isLittleO hg).congr_right fun z => (Real.rpow_add' (radius_nonneg z) hpq).symm

/-- `O(T^p)` with `p > 4` is `o(T⁴)`. -/
theorem theoremJ_isLittleO_four_of_isBigO {E : Type*} [NormedAddCommGroup E] {f : Chart d → E}
    {p : ℝ} (hp : 4 < p) (h : f =O[𝓝 0] fun z => radius z ^ p) :
    f =o[𝓝 0] fun z => radius z ^ (4 : ℝ) :=
  h.trans_isLittleO (theoremJ_radius_rpow_isLittleO (by norm_num) hp)

/-- A bound by `‖y‖` gives `O(T)`. -/
theorem theoremJ_isBigO_of_snd_bound {f : Chart d → ℂ} {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C * ‖z.2‖) :
    f =O[𝓝 0] fun z => radius z ^ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (max C 0) (Eventually.of_forall fun z => ?_)
  rw [Real.rpow_one, Real.norm_of_nonneg (radius_nonneg z)]
  calc ‖f z‖ ≤ C * ‖z.2‖ := h z
    _ ≤ max C 0 * ‖z.2‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max C 0 * radius z :=
      mul_le_mul_of_nonneg_left (theoremJ_snd_le_radius z) (le_max_right _ _)

theorem theoremJ_coord_isBigO (b : Fin 3) :
    (fun z : Chart d => ((z.2 b : ℝ) : ℂ)) =O[𝓝 0] fun z => radius z ^ (1 : ℝ) :=
  theoremJ_isBigO_of_snd_bound (C := 1) fun z => by
    rw [Complex.norm_real, one_mul]; exact PiLp.norm_apply_le z.2 b

/-- The mixed weight `r^{3/2} s^{1/2}` is `O(T²)`. -/
theorem theoremJ_mixed_isBigO_two :
    (fun z : Chart d => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ)) =O[𝓝 0]
      fun z => radius z ^ (2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
  rw [one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
  have := theoremJ_mixed_le_radius z (a := 3/2) (b := 1/2) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

/-- Points of the product ball keep `X` and drop `y`. -/
theorem theoremJ_fst_zero_mem_ball {L : ℝ} {z : Chart d} (hz : z ∈ ball (0 : Chart d) L) :
    ((z.1, 0) : Chart d) ∈ ball (0 : Chart d) L := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [Prod.norm_def] at hz ⊢
  simp only [norm_zero]
  exact lt_of_le_of_lt (max_le (le_max_left _ _) (le_trans (norm_nonneg _) (le_max_left _ _))) hz

/-- `Π₁` at a point equals `Π₁` of the part that is not even in `y`. -/
theorem chartPi1_eq_of_even_part {F Fe : Chart d → ℂ} {z : Chart d}
    (hF : Integrable (fun ω : sphere (0 : Phys) 1 => (F - Fe) (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure)
    (hFe : Integrable (fun ω : sphere (0 : Phys) 1 => Fe (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure)
    (heven : ∀ y : Phys, Fe (z.1, -y) = Fe (z.1, y)) :
    chartPi1 F z = chartPi1 (F - Fe) z := by
  have h := chartPi1_add_at (f := F - Fe) (g := Fe) hF hFe
  simp only [Pi.sub_apply, sub_add_cancel] at h
  rw [h]
  have : chartPi1 Fe z = 0 := partialWave_one_eq_zero_of_even _ heven _
  rw [this, add_zero]

/-! ## Row 3 -/

theorem theoremJ_row3 : theoremJ_row3_statement := by
  intro k Z ζ L aE gE σ w aΞ gΞ r₃ Cw C₃ hL hE hEc hσc hσ hA hAc hw hwb hr₃c hr₃
  set F : Chart k → ℂ := fun z => -((∑ b : Fin 3, (z.2 b : ℂ) * aE b z) +
        (∑ b : Fin 3, ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * σ b c z) +
        w z.2 * aΞ z + r₃ z) with hFdef
  set Fe : Chart k → ℂ := fun z =>
    -(∑ b : Fin 3, ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * σ b c (z.1, 0)) with hFedef
  -- continuity on the ball
  have hσ0 : ∀ b c, ContinuousOn (fun z : Chart k => σ b c (z.1, 0)) (ball 0 L) := fun b c =>
    (hσc b c).comp (by fun_prop) fun z hz => theoremJ_fst_zero_mem_ball hz
  have hcoord : ∀ b : Fin 3, Continuous fun z : Chart k => ((z.2 b : ℝ) : ℂ) := fun b => by
    fun_prop
  have hwc : Continuous fun z : Chart k => w z.2 := hw.comp continuous_snd
  have hFc : ContinuousOn F (ball 0 L) := by
    refine ContinuousOn.neg (((ContinuousOn.add ?_ ?_).add ?_).add hr₃c)
    · exact continuousOn_finsetSum _ fun b _ => (hcoord b).continuousOn.mul (hEc b)
    · exact continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun c _ =>
        ((hcoord b).continuousOn.mul (hcoord c).continuousOn).mul (hσc b c)
    · exact hwc.continuousOn.mul hAc
  have hFec : ContinuousOn Fe (ball 0 L) := by
    refine ContinuousOn.neg ?_
    exact continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun c _ =>
        ((hcoord b).continuousOn.mul (hcoord c).continuousOn).mul (hσ0 b c)
  -- the non-even part is o(T⁴)
  have hlin : (fun z : Chart k => ∑ b : Fin 3, (z.2 b : ℂ) * aE b z)
      =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
    refine Asymptotics.IsLittleO.fun_sum fun b _ => ?_
    refine theoremJ_isLittleO_four_of_isBigO (p := 1 + 13/4) (by norm_num) ?_
    exact theoremJ_isBigO_rpow_mul (by norm_num) (theoremJ_coord_isBigO b) (hE b).unprojected
  have hquad : (fun z : Chart k => ∑ b : Fin 3, ∑ c : Fin 3,
      (z.2 b : ℂ) * (z.2 c : ℂ) * (σ b c z - σ b c (z.1, 0)))
      =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
    refine Asymptotics.IsLittleO.fun_sum fun b _ => Asymptotics.IsLittleO.fun_sum fun c _ => ?_
    have hbc := theoremJ_isBigO_rpow_mul (p := 1) (q := 1) (by norm_num)
      (theoremJ_coord_isBigO (d := k) b) (theoremJ_coord_isBigO c)
    have hh : (fun z : Chart k => σ b c z - σ b c (z.1, 0)) =o[𝓝 0]
        fun z => radius z ^ (2 : ℝ) := (hσ b c).holder.trans_isBigO theoremJ_mixed_isBigO_two
    have := theoremJ_isLittleO_rpow_mul (by norm_num) hbc hh
    convert this using 3
    norm_num
  have hsc : (fun z : Chart k => w z.2 * aΞ z) =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
    refine theoremJ_isLittleO_four_of_isBigO (p := 1 + 13/4) (by norm_num) ?_
    exact theoremJ_isBigO_rpow_mul (by norm_num) (theoremJ_isBigO_of_snd_bound fun z => hwb z.2) hA.unprojected
  have hrem : r₃ =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
    refine theoremJ_isLittleO_four_of_isBigO (p := 3/2 + 3) (by norm_num) ?_
    refine Asymptotics.IsBigO.of_bound (max C₃ 0)
      (Filter.eventually_of_mem (ball_mem_nhds 0 hL) fun z hz => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
    have hm := theoremJ_mixed_le_radius z (a := 3/2) (b := 3) (by norm_num) (by norm_num)
    rw [show ‖z.2‖ ^ (3 : ℝ) = ‖z.2‖ ^ (3 : ℕ) by norm_cast, mul_comm] at hm
    calc ‖r₃ z‖ ≤ C₃ * ‖z.2‖ ^ 3 * ‖z.1‖ ^ (3/2 : ℝ) := hr₃ z hz
      _ ≤ max C₃ 0 * (‖z.2‖ ^ 3 * ‖z.1‖ ^ (3/2 : ℝ)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₃ 0 * radius z ^ (3/2 + 3 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hm (le_max_right _ _)
  have hFs : (F - Fe) =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
    have hEq : (F - Fe) = fun z => -((∑ b : Fin 3, (z.2 b : ℂ) * aE b z) +
        (∑ b : Fin 3, ∑ c : Fin 3, (z.2 b : ℂ) * (z.2 c : ℂ) * (σ b c z - σ b c (z.1, 0))) +
        w z.2 * aΞ z + r₃ z) := by
      funext z
      simp only [hFdef, hFedef, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hEq]
    exact (((hlin.add hquad).add hsc).add hrem).neg_left
  have hev : ∀ z ∈ ball (0 : Chart k) L, chartPi1 F z = chartPi1 (F - Fe) z := fun z hz =>
    chartPi1_eq_of_even_part (theoremJ_slice_integrable_of_continuousOn (hFc.sub hFec) hz)
      (theoremJ_slice_integrable_of_continuousOn hFec hz) (fun y => by simp [hFedef])
  exact theoremJ_isLittleO_congr_ball hL hev (chartPi1_isLittleO (ySpherical_radius_rpow 4) hFs)

/-! ## Row 4 -/

/-- The point of the degree-`e` chart read off a point of the degree-`k` chart by
`radialTransfer`: `(X, y) ↦ (‖X‖ ê, y)`. -/
def theoremJ_radialMap (e k : ℕ) (z : Chart k) : Chart e := (‖z.1‖ • chartUnit e, z.2)

theorem chartUnit_norm (e : ℕ) : ‖chartUnit e‖ = 1 := by
  unfold chartUnit
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 _

theorem theoremJ_radialMap_fst_norm (e k : ℕ) (z : Chart k) :
    ‖(theoremJ_radialMap e k z).1‖ = ‖z.1‖ := by
  simp [theoremJ_radialMap, norm_smul, chartUnit_norm]

theorem theoremJ_radialMap_norm (e k : ℕ) (z : Chart k) : ‖theoremJ_radialMap e k z‖ = ‖z‖ := by
  rw [Prod.norm_def, Prod.norm_def, theoremJ_radialMap_fst_norm]; rfl

theorem theoremJ_radius_radialMap (e k : ℕ) (z : Chart k) :
    radius (theoremJ_radialMap e k z) = radius z := by
  unfold radius; rw [theoremJ_radialMap_fst_norm]; rfl

theorem theoremJ_continuous_radialMap (e k : ℕ) : Continuous (theoremJ_radialMap e k) := by
  unfold theoremJ_radialMap; fun_prop

theorem theoremJ_tendsto_radialMap (e k : ℕ) :
    Tendsto (theoremJ_radialMap e k) (𝓝 0) (𝓝 0) := by
  have := (theoremJ_continuous_radialMap e k).tendsto 0
  have h0 : theoremJ_radialMap e k 0 = 0 := by simp [theoremJ_radialMap]
  rwa [h0] at this

theorem theoremJ_isLittleO_radialMap {E : Type*} [NormedAddCommGroup E] {e k : ℕ}
    {f : Chart e → E} {p : ℝ} (h : f =o[𝓝 0] fun z => radius z ^ p) :
    (fun z : Chart k => f (theoremJ_radialMap e k z)) =o[𝓝 0] fun z => radius z ^ p :=
  (h.comp_tendsto (theoremJ_tendsto_radialMap e k)).congr_right fun z => by
    simp [Function.comp, theoremJ_radius_radialMap]

theorem theoremJ_isBigO_radialMap {E : Type*} [NormedAddCommGroup E] {e k : ℕ}
    {f : Chart e → E} {p : ℝ} (h : f =O[𝓝 0] fun z => radius z ^ p) :
    (fun z : Chart k => f (theoremJ_radialMap e k z)) =O[𝓝 0] fun z => radius z ^ p :=
  (h.comp_tendsto (theoremJ_tendsto_radialMap e k)).congr_right fun z => by
    simp [Function.comp, theoremJ_radius_radialMap]

theorem chartPi1_radialTransfer (e k : ℕ) (a : Chart e → ℂ) (z : Chart k) :
    chartPi1 (radialTransfer e k a) z = chartPi1 a (theoremJ_radialMap e k z) := rfl

theorem theoremJ_radialTransfer_continuousOn {e k : ℕ} {L : ℝ} {a : Chart e → ℂ}
    (ha : ContinuousOn a (ball 0 L)) : ContinuousOn (radialTransfer e k a) (ball 0 L) :=
  ha.comp (theoremJ_continuous_radialMap e k).continuousOn fun z hz => by
    have := theoremJ_radialMap_norm e k z
    rw [mem_ball_zero_iff]; unfold theoremJ_radialMap at this; rw [this]
    exact mem_ball_zero_iff.mp hz

/-- Lemma A projected, read through `radialTransfer`. -/
theorem theoremJ_pi1_radialTransfer_isLittleO {e k : ℕ} {Z ζ L : ℝ} {a g : Chart e → ℂ}
    (hA : TheoremJLemmaAOutput e Z ζ L a g) :
    chartPi1 (radialTransfer e k a) =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
  have h := theoremJ_isLittleO_radialMap (k := k) hA.projected
  exact h.congr_left fun z => (chartPi1_radialTransfer e k a z).symm

theorem theoremJ_row4 : theoremJ_row4_statement := by
  intro k Z ζ L n₀ n₁ n₂ e₀ c₀ a₀ g₀ e₁ p₁ a₁ g₁ Cp q₂ h₂ hL he₀ hA₀ hc₀ he₁ hA₁ hc₁ hp hpb
    hq hhc hhg
  set T0 : Fin n₀ → Chart k → ℂ := fun i z => c₀ i * radialTransfer (e₀ i) k (a₀ i) z
  set T1 : Fin n₁ → Chart k → ℂ := fun i z => p₁ i z.2 * radialTransfer (e₁ i) k (a₁ i) z
  set T2 : Fin n₂ → Chart k → ℂ := fun i z => ((‖z.1‖ ^ q₂ i : ℝ) : ℂ) * h₂ i z
  have hT0c : ∀ i, ContinuousOn (T0 i) (ball 0 L) := fun i =>
    continuousOn_const.mul (theoremJ_radialTransfer_continuousOn (hc₀ i))
  have hT1c : ∀ i, ContinuousOn (T1 i) (ball 0 L) := fun i =>
    ((hp i).comp continuous_snd).continuousOn.mul (theoremJ_radialTransfer_continuousOn (hc₁ i))
  have hT2c : ∀ i, ContinuousOn (T2 i) (ball 0 L) := fun i => by
    refine ContinuousOn.mul ?_ (hhc i)
    have : 0 < q₂ i := by linarith [hq i]
    exact (Complex.continuous_ofReal.comp
      ((continuous_norm.comp continuous_fst).rpow_const fun _ => Or.inr this.le)).continuousOn
  have si : ∀ {G : Chart k → ℂ}, ContinuousOn G (ball 0 L) → ∀ z ∈ ball (0 : Chart k) L,
      Integrable (fun ω : sphere (0 : Phys) 1 => G (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure :=
    fun hG z hz => theoremJ_slice_integrable_of_continuousOn hG hz
  -- each term
  have h0 : ∀ i, chartPi1 (T0 i) =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := fun i => by
    have h : chartPi1 (T0 i) = fun z => c₀ i * chartPi1 (radialTransfer (e₀ i) k (a₀ i)) z :=
      chartPi1_mul_left (fun _ => c₀ i) _
    rw [h]
    exact (theoremJ_pi1_radialTransfer_isLittleO (hA₀ i)).const_mul_left _
  have h1 : ∀ i, chartPi1 (T1 i) =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := fun i => by
    set R := radialTransfer (e₁ i) k (a₁ i)
    have hRc : ContinuousOn R (ball 0 L) := theoremJ_radialTransfer_continuousOn (hc₁ i)
    set A : Chart k → ℂ := fun z => p₁ i 0 * R z
    set B : Chart k → ℂ := fun z => (p₁ i z.2 - p₁ i 0) * R z
    have hAc : ContinuousOn A (ball 0 L) := continuousOn_const.mul hRc
    have hBc : ContinuousOn B (ball 0 L) :=
      (((hp i).comp continuous_snd).sub continuous_const).continuousOn.mul hRc
    have hsplit : ∀ z ∈ ball (0 : Chart k) L, chartPi1 (T1 i) z = chartPi1 A z + chartPi1 B z :=
      fun z hz => by
        have : T1 i = fun z => A z + B z := by funext z; simp only [T1, A, B]; ring
        rw [this, chartPi1_add_at (si hAc z hz) (si hBc z hz)]
    have hA' : chartPi1 A =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
      have h : chartPi1 A = fun z => p₁ i 0 * chartPi1 R z := chartPi1_mul_left (fun _ => p₁ i 0) _
      rw [h]
      exact (theoremJ_pi1_radialTransfer_isLittleO (hA₁ i)).const_mul_left _
    have hB' : chartPi1 B =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
      refine chartPi1_isLittleO (ySpherical_radius_rpow 4) ?_
      refine theoremJ_isLittleO_four_of_isBigO (p := 1 + 13/4) (by norm_num) ?_
      refine theoremJ_isBigO_rpow_mul (by norm_num) (theoremJ_isBigO_of_snd_bound (C := Cp)
        fun z => hpb i z.2) ?_
      exact theoremJ_isBigO_radialMap (hA₁ i).unprojected
    exact theoremJ_isLittleO_congr_ball hL hsplit (hA'.add hB')
  have h2 : ∀ i, chartPi1 (T2 i) =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := fun i => by
    have h : chartPi1 (T2 i) = fun z => ((‖z.1‖ ^ q₂ i : ℝ) : ℂ) * chartPi1 (h₂ i) z :=
      chartPi1_mul_left (fun X => ((‖X‖ ^ q₂ i : ℝ) : ℂ)) _
    rw [h]
    have hr : (fun z : Chart k => ((‖z.1‖ ^ q₂ i : ℝ) : ℂ)) =O[𝓝 0]
        fun z => radius z ^ (2 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1
        (Filter.eventually_of_mem (ball_mem_nhds (0 : Chart k) one_pos) fun z hz => ?_)
      have hr1 : ‖z.1‖ ≤ 1 := by
        have := mem_ball_zero_iff.mp hz
        exact (norm_fst_le z).trans this.le
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
      calc ‖z.1‖ ^ q₂ i ≤ ‖z.1‖ ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hr1 (by norm_num) (hq i)
        _ ≤ radius z ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) (theoremJ_fst_le_radius z) (by norm_num)
    have hg : chartPi1 (h₂ i) =o[𝓝 0] fun z => radius z ^ (2 : ℝ) :=
      (hhg i).trans_isBigO theoremJ_mixed_isBigO_two
    have := theoremJ_isLittleO_rpow_mul (by norm_num) hr hg
    convert this using 3
    norm_num
  -- assemble
  have hsum : ∀ z ∈ ball (0 : Chart k) L,
      chartPi1 (fun z => (∑ i : Fin n₀, c₀ i * radialTransfer (e₀ i) k (a₀ i) z) +
        (∑ i : Fin n₁, p₁ i z.2 * radialTransfer (e₁ i) k (a₁ i) z) +
        (∑ i : Fin n₂, (‖z.1‖ ^ q₂ i : ℝ) * h₂ i z)) z =
      (∑ i, chartPi1 (T0 i) z) + (∑ i, chartPi1 (T1 i) z) + (∑ i, chartPi1 (T2 i) z) := by
    intro z hz
    have i0 := integrable_finsetSum Finset.univ fun i _ => si (hT0c i) z hz
    have i1 := integrable_finsetSum Finset.univ fun i _ => si (hT1c i) z hz
    have i2 := integrable_finsetSum Finset.univ fun i _ => si (hT2c i) z hz
    have e := chartPi1_add_at (f := fun z => (∑ i, T0 i z) + ∑ i, T1 i z)
      (g := fun z => ∑ i, T2 i z) (z := z) (i0.add i1) i2
    simp only [T0, T1, T2] at e
    rw [e]
    have e' := chartPi1_add_at (f := fun z => ∑ i, T0 i z) (g := fun z => ∑ i, T1 i z) (z := z)
      i0 i1
    simp only [T0, T1] at e'
    rw [e', chartPi1_finsetSum_at Finset.univ fun i _ => si (hT0c i) z hz,
      chartPi1_finsetSum_at Finset.univ fun i _ => si (hT1c i) z hz,
      chartPi1_finsetSum_at Finset.univ fun i _ => si (hT2c i) z hz]
  refine theoremJ_isLittleO_congr_ball hL hsum ?_
  exact ((Asymptotics.IsLittleO.fun_sum fun i _ => h0 i).add
    (Asymptotics.IsLittleO.fun_sum fun i _ => h1 i)).add
    (Asymptotics.IsLittleO.fun_sum fun i _ => h2 i)

end ThermalCrystals.Ground

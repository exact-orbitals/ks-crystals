import ThermalCrystals.Ground.OneHoleJetLiftModeMatrix
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A coordinate line average with all ordered derivatives

Visit the three coordinates in order. On leg i, earlier coordinates
are fixed at their final values and later ones are zero. Each additional
derivative of the line average contributes one diagonal factor in [0,1].
The same construction applies to the first and second Taylor terms.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity

private def diagStep (i j : Fin 3) (t : ℝ) : ℝ :=
  if j < i then 1 else if j = i then t else 0

private theorem diagStep_cont (i j : Fin 3) : Continuous (fun t : ℝ => diagStep i j t) := by
  by_cases lt : j < i
  · simpa only [diagStep, if_pos lt] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  by_cases eq : j = i
  · simp only [diagStep, if_neg lt, if_pos eq]
    change Continuous (id : ℝ → ℝ)
    exact continuous_id
  · simpa only [diagStep, if_neg lt, if_neg eq] using
      (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))

private def leg (i : Fin 3) (x : Phys) (t : ℝ) : Phys :=
  WithLp.toLp 2 (fun j => diagStep i j t * x j)

private def weight (i : Fin 3) (w : List (Fin 3)) (t : ℝ) :=
  (w.map (fun j => diagStep i j t)).prod

private theorem weight_cont (i : Fin 3) (w : List (Fin 3)) : Continuous (weight i w) := by
  induction w with
  | nil => exact continuous_const
  | cons j w ih =>
    change Continuous (fun t => diagStep i j t * weight i w t)
    exact (diagStep_cont i j).mul ih

private theorem weight_cap (i : Fin 3) (w : List (Fin 3)) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    |weight i w t| ≤ 1 := by
  induction w with
  | nil => simp [weight]
  | cons j w ih =>
    change |diagStep i j t * weight i w t| ≤ 1
    have d : |diagStep i j t| ≤ 1 := by
      unfold diagStep
      split_ifs <;> simp [abs_of_pos ht.1,ht.2]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) d).trans ih

private theorem leg_time (i : Fin 3) (x : Phys) : Continuous (leg i x) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
  change Continuous fun t => diagStep i j t * x j
  exact (diagStep_cont i j).mul continuous_const

private theorem leg_space (i : Fin 3) (t : ℝ) : Continuous (fun x => leg i x t) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
  exact continuous_const.mul (PiLp.continuous_apply _ _ j)

private theorem leg_shift (i j : Fin 3) (x : Phys) (s u t : ℝ) :
    let e := EuclideanSpace.single j (1:ℝ)
    leg i (x + u • e) t = leg i (x + s • e) t + ((u-s)*diagStep i j t) • e := by
  intro e
  ext k
  change diagStep i k t * (x k + u * e k) =
    diagStep i k t * (x k + s * e k) + (u-s)*diagStep i j t * e k
  by_cases h : k = j
  · subst k
    ring
  · simp [e,EuclideanSpace.single,PiLp.single_apply,h,Ne.symm h]

private theorem leg_move (i : Fin 3) (x : Phys) (s u : ℝ) :
    leg i x u = leg i x s + ((u-s)*x i) • EuclideanSpace.single i (1:ℝ) := by
  ext k
  change diagStep i k u * x k =
    diagStep i k s * x k + (u-s)*x i * (EuclideanSpace.single i (1:ℝ)) k
  by_cases h : k = i
  · subst k
    simp [diagStep,EuclideanSpace.single,PiLp.single_apply]
    <;> ring
  · simp [diagStep,h,Ne.symm h,EuclideanSpace.single,PiLp.single_apply]

private theorem line_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Phys → V} {p : ℝ → Phys} {b : V} (j : Fin 3) (s c : ℝ)
    (shift : ∀ u, p u = p s + ((u-s)*c) • EuclideanSpace.single j (1:ℝ))
    (line : HasLineDerivAt ℝ f b (p s) (EuclideanSpace.single j (1:ℝ))) :
    HasDerivAt (fun u => f (p u)) (c • b) s := by
  have step : HasDerivAt (fun u : ℝ => (u-s)*c) c s := by
    simpa using ((hasDerivAt_id' s).sub_const s).mul_const c
  change HasDerivAt (fun a : ℝ => f (p s + a • EuclideanSpace.single j (1:ℝ))) b 0 at line
  have eq : (fun u => f (p u)) =
      (fun a : ℝ => f (p s + a • EuclideanSpace.single j (1:ℝ))) ∘ (fun u => (u-s)*c) :=
    funext fun u => congrArg f (shift u)
  rw [eq]
  exact line.scomp_of_eq s step (by simp)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Op" => H →L[ℝ] H
local notation "Word" => List (Fin 3)
local notation "μ₁" => (volume.restrict (Ioc (0:ℝ) 1))

private def legTerm (F : Word → Phys → Op) (i : Fin 3) (w : Word) (x : Phys) (t : ℝ) : Op :=
  weight i w t • F (w++[i]) (leg i x t)

def oneHoleLineAverage (F : Word → Phys → Op) (i : Fin 3) (w : Word) (x : Phys) : Op :=
  ∫ t, legTerm F i w x t ∂μ₁

variable {F : List (Fin 3) → Phys → H →L[ℝ] H} {k : ℕ} {D : ℝ}

private theorem term_time (h : OneHoleMatrixRows (k+1) D F) (i : Fin 3) {w : Word}
    (l : w.length ≤ k) (x : Phys) : Continuous (legTerm F i w x) :=
  (weight_cont i w).smul ((h (w++[i]) (by simpa using l)).1.comp (leg_time i x))

private theorem term_bound (h : OneHoleMatrixRows (k+1) D F) (hD : 0 ≤ D) (i : Fin 3) {w : Word}
    (l : w.length ≤ k) (x : Phys) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : ‖legTerm F i w x t‖ ≤ D := by
  unfold legTerm
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (weight_cap i w ht)).trans ?_
  exact ContinuousLinearMap.opNorm_le_bound _ hD ((h (w++[i]) (by simpa using l)).2.2.1 _)

private theorem line_word (h : OneHoleMatrixRows (k+1) D F) (hD : 0 ≤ D)
    (i : Fin 3) {w : Word} (l : w.length < k) (j : Fin 3) (x : Phys) :
    HasLineDerivAt ℝ (oneHoleLineAverage F i w) (oneHoleLineAverage F i (j::w) x) x
      (EuclideanSpace.single j (1:ℝ)) := by
  let e := EuclideanSpace.single j (1:ℝ)
  let G := fun s : ℝ => legTerm F i w (x + s • e)
  let dG := fun s : ℝ => legTerm F i (j::w) (x + s • e)
  have l' : (j::w).length ≤ k := by simpa using l
  have step (t s : ℝ) : HasDerivAt (fun u => G u t) (dG s t) s := by
    have d := line_at (p := fun u => leg i (x + u • e) t) j s (diagStep i j t)
      (fun u => leg_shift i j x s u t)
      ((h (w++[i]) (by simpa using l.le)).2.2.2 (by simpa using l) j _)
    have a := d.const_smul (weight i w t)
    change HasDerivAt (fun u => weight i w t • F (w++[i]) (leg i (x + u • e) t))
      ((diagStep i j t * weight i w t) • F (j::(w++[i])) (leg i (x + s • e) t)) s
    rw [mul_comm, mul_smul]
    exact a
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ₁)
    (F := G) (F' := dG) (bound := fun _ => D) (x₀ := (0:ℝ)) univ_mem
    (.of_forall fun s => (term_time h i l.le _).aestronglyMeasurable)
    ((term_time h i l.le _).integrableOn_Ioc)
    (term_time h i l' _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht s _ => term_bound h hD i l' _ ht)
    (integrable_const D) (.of_forall fun t s _ => step t s)
  change HasDerivAt (fun s : ℝ => ∫ t, G s t ∂μ₁) _ 0
  simpa only [dG,zero_smul,add_zero,oneHoleLineAverage] using result.2

/-- An ordered table loses one order under the coordinate integral.
The operator bound is unchanged, including every mixed derivative. -/
theorem oneHole_line_average_rows (h : OneHoleMatrixRows (k+1) D F) (hD : 0 ≤ D) (i : Fin 3) :
    OneHoleMatrixRows k D (oneHoleLineAverage F i) := by
  intro w l
  have cont := term_time h i l
  have dom (x : Phys) : ∀ᵐ t ∂μ₁, ‖legTerm F i w x t‖ ≤ D :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => term_bound h hD i l x ht
  refine ⟨?_,?_,?_,fun lt j x => line_word h hD i lt j x⟩
  · have slice (t : ℝ) : Continuous (fun x : Phys => legTerm F i w x t) := by
      change Continuous (fun x : Phys => weight i w t • F (w++[i]) (leg i x t))
      exact ((h (w++[i]) (by simpa using l)).1.comp (leg_space i t)).fun_const_smul
        (weight i w t)
    exact continuous_of_dominated (μ := μ₁) (F := legTerm F i w) (bound := fun _ => D)
      (fun x => (cont x).aestronglyMeasurable) dom (integrable_const D)
      (.of_forall slice)
  · intro x y z
    have intg : Integrable (legTerm F i w x) μ₁ := (cont x).integrableOn_Ioc
    have app (v : H) : Integrable (fun t => legTerm F i w x t v) μ₁ :=
      ((cont x).clm_apply continuous_const).integrableOn_Ioc
    change inner ℝ (oneHoleLineAverage F i w x y) z = inner ℝ y (oneHoleLineAverage F i w x z)
    unfold oneHoleLineAverage
    rw [ContinuousLinearMap.integral_apply intg,ContinuousLinearMap.integral_apply intg,
      real_inner_comm z,← integral_inner (app y),← integral_inner (app z)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change inner ℝ z (legTerm F i w x t y) = inner ℝ y (legTerm F i w x t z)
    rw [real_inner_comm (legTerm F i w x t y) z]
    simp only [legTerm,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
    exact congrArg (weight i w t * ·) ((h (w++[i]) (by simpa using l)).2.1 (leg i x t) y z)
  · intro x y
    have bd : ‖oneHoleLineAverage F i w x‖ ≤ D := by
      simpa [oneHoleLineAverage,Measure.real] using norm_integral_le_of_norm_le_const (dom x)
    exact ((oneHoleLineAverage F i w x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right bd (norm_nonneg _))

private theorem leg_diff (h : OneHoleMatrixRows (k+1) D F) (i : Fin 3) (x : Phys) :
    F [] (leg i x 1) - F [] (leg i x 0) = x i • oneHoleLineAverage F i [] x := by
  let f := fun t => F [i] (leg i x t)
  have c : Continuous f := (h [i] (by simp)).1.comp (leg_time i x)
  have deriv (t : ℝ) : HasDerivAt (fun s => F [] (leg i x s)) (x i • f t) t :=
    line_at i t (x i) (leg_move i x t) ((h [] (by simp)).2.2.2 (by simp) i _)
  have scaled : Continuous (fun t : ℝ => x i • f t) := c.fun_const_smul (x i)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := fun t => F [] (leg i x t)) (f' := fun t => x i • f t)
    (fun t _ => deriv t) (scaled.intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_smul] at ft
  simpa [oneHoleLineAverage,legTerm,weight,f] using ft.symm

/-- Exact telescoping at the given point, without interchanging any
two derivatives or choosing pointwise representatives on spheres. -/
theorem oneHole_line_average_split (h : OneHoleMatrixRows (k+1) D F) (x : Phys) :
    F [] x = F [] 0 + ∑ i, x i • oneHoleLineAverage F i [] x := by
  have a : leg 0 x 0 = 0 := by
    ext i
    fin_cases i <;> simp [leg,diagStep]
  have b : leg 0 x 1 = leg 1 x 0 := by
    ext i
    fin_cases i <;> norm_num [leg,diagStep]
  have c : leg 1 x 1 = leg 2 x 0 := by
    ext i
    fin_cases i <;> norm_num [leg,diagStep]
  have d : leg 2 x 1 = x := by
    ext i
    fin_cases i <;> norm_num [leg,diagStep]
  rw [Fin.sum_univ_three,← leg_diff h 0,← leg_diff h 1,← leg_diff h 2,a,b,c,d]
  abel

end ThermalCrystals.Ground.LiftRegularity

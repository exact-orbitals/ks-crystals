import ThermalCrystals.InteriorOscillation
import Mathlib.MeasureTheory.Covering.DensityTheorem
import ThermalCrystals.QuotientHarmonicDecaySobolev

/-! Mean drift and Campanato iteration for physical gradient fields. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ThermalCrystals.GradientIteration
open CoulombSystems.ProbeFree CoulombSystems

/-- The mean vectors may depend on the harmonic replacement at each scale.
The geometric error includes both coefficient oscillation and forcing. -/
theorem campanato_mean_control {V : Type*} [NormedAddCommGroup V]
    (E : ℕ → V → ℝ) (hE : ∀ n m, 0 ≤ E n m)
    {A H t F : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (ht : 0 ≤ t) (ht' : t < 1) (hF : 0 ≤ F)
    (hstep : ∀ n m, ∃ m',
      E (n+1) m' ≤ E n m / 2 + H*t^n*(E n m + ‖m‖ + F) ∧
      ‖m'-m‖ ≤ E (n+1) m' + A * E n m) :
    ∀ n, ∃ m, ‖m‖ + E n m ≤
      ((2*A+3)*E 0 0+F) * Real.exp ((2*A+4)*H/(1-t)) := by
  let b := 2*A+3
  let S := fun n : ℕ => (b+1)*H*(1-t^n)/(1-t)
  let X := fun n (m : V) => ‖m‖ + b*E n m + F
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hX (n) (m : V) : 0 ≤ X n m := by
    dsimp [X]; exact add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (by linarith) (hE _ _))) hF
  have hs (n : ℕ) : S (n+1) = (b+1)*H*t^n + S n := by
    dsimp [S]; rw [pow_succ]; field_simp [ne_of_gt (sub_pos.mpr ht')]; ring
  have hbound (n : ℕ) : ∃ m : V, X n m ≤ X 0 0 * Real.exp (S n) := by
    induction n with
    | zero => exact ⟨0,by simp [S]⟩
    | succ n ih =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨m',he,hd⟩ := hstep n m
      have hnorm : ‖m'‖ ≤ ‖m'-m‖+‖m‖ := norm_le_norm_sub_add _ _
      have hdom : E n m+‖m‖+F ≤ X n m := by
        dsimp [X]; nlinarith [mul_nonneg (sub_nonneg.mpr hb) (hE n m)]
      have hd' := mul_le_mul_of_nonneg_left hdom (mul_nonneg hH (pow_nonneg ht n))
      have he' : X (n+1) m' ≤ (1+(b+1)*H*t^n)*X n m := by
        have ht1 := mul_le_mul_of_nonneg_left (he.trans (add_le_add_right hd' _))
          (show 0 ≤ b+1 by linarith)
        dsimp [X] at ht1 ⊢
        dsimp [b] at ht1 ⊢
        nlinarith [hE n m]
      refine ⟨m',he'.trans ?_⟩
      calc (1+(b+1)*H*t^n)*X n m
          ≤ Real.exp ((b+1)*H*t^n)*X n m := by
            apply mul_le_mul_of_nonneg_right _ (hX _ _)
            linarith [Real.add_one_le_exp ((b+1)*H*t^n)]
        _ ≤ Real.exp ((b+1)*H*t^n)*(X 0 0*Real.exp (S n)) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
        _ = X 0 0*Real.exp (S (n+1)) := by rw [hs, Real.exp_add]; ring
  intro n
  obtain ⟨m,hm⟩ := hbound n
  refine ⟨m, (show ‖m‖+E n m ≤ X n m by
    dsimp [X]; nlinarith [mul_nonneg (sub_nonneg.mpr hb) (hE n m)]).trans (hm.trans ?_)⟩
  have hs' : S n ≤ (b+1)*H/(1-t) := by
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr ht').le
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ b+1 by linarith) hH) (pow_nonneg ht n)]
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs') (hX 0 0)
  simpa [X,b,show 2*A+3+1=2*A+4 by ring] using h


/-- Square root of the physical ball volume. -/
def size (c : Phys) (r : ℝ) := Real.sqrt ((volume : Measure Phys).real (Metric.ball c r))

theorem size_eq (c : Phys) {r : ℝ} (hr : 0 ≤ r) :
    size c r = Real.sqrt (r^3*(Real.pi*4/3)) := by
  unfold size
  rw [Measure.real,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]

theorem size_pos (c : Phys) {r : ℝ} (hr : 0 < r) : 0 < size c r := by
  rw [size_eq c hr.le]; positivity

theorem size_scale (c : Phys) {r θ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) :
    size c (r*θ) = size c r * (θ*Real.sqrt θ) := by
  rw [size_eq c (mul_nonneg hr hθ),size_eq c hr]
  rw [show (r*θ)^3*(Real.pi*4/3)=(r^3*(Real.pi*4/3))*(θ^2*θ) by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg θ),Real.sqrt_sq hθ]

/-- Root-mean-square deviation of a physical vector field from a constant. -/
def excess (G : Phys → Phys) (c : Phys) (r : ℝ) (m : Phys) :=
  lpNorm (fun x => G x-m) 2 (volume.restrict (Metric.ball c r)) / size c r

private theorem const_norm (c : Phys) (r : ℝ) (m : Phys) :
    lpNorm (fun _ : Phys => m) 2 (volume.restrict (Metric.ball c r)) = ‖m‖*size c r := by
  rw [lpNorm_const' (by norm_num) (by norm_num)]
  congr 1
  rw [size, Real.sqrt_eq_rpow]
  simp [Measure.real]

private theorem lp_mono {μ ν : Measure Phys} {f : Phys → Phys} (h : ν ≤ μ)
    (hf : MemLp f 2 μ) : lpNorm f 2 ν ≤ lpNorm f 2 μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ h)

private theorem excess_add_mean (G : Phys → Phys) (c : Phys) {r : ℝ}
    (hr : 0 < r) (m : Phys) :
    excess G c r 0 ≤ excess G c r m + ‖m‖ := by
  let μ := (volume : Measure Phys).restrict (Metric.ball c r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hc : MemLp (fun _ : Phys => m) 2 μ := memLp_const m
  have h := lpNorm_le_lpNorm_add_lpNorm_sub' (f := G) hc (by norm_num)
  rw [const_norm] at h
  simp only [excess, sub_zero]
  field_simp [(size_pos c hr).ne']
  apply div_le_div_of_nonneg_right _ (size_pos c hr).le
  simpa [μ,Pi.sub_def,add_comm,mul_comm] using h

/-- The change of centre follows from the real nested-ball measure ratio;
no minimizing property of either centre is needed. -/
theorem mean_drift (G : Phys → Phys) (c : Phys) {r θ : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hG : MemLp G 2 (volume.restrict (Metric.ball c r))) (m m' : Phys) :
    ‖m'-m‖ ≤ excess G c (r*θ) m' +
      (θ*Real.sqrt θ)⁻¹ * excess G c r m := by
  let μ := (volume : Measure Phys).restrict (Metric.ball c r)
  let ν := (volume : Measure Phys).restrict (Metric.ball c (r*θ))
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Metric.ball c r)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hsub : ν ≤ μ := Measure.restrict_mono_set _ (Metric.ball_subset_ball
    (show r*θ ≤ r by nlinarith))
  have h := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := fun _ : Phys => m)
    (memLp_const (μ := ν) m') (hG.mono_measure hsub) (by norm_num)
  rw [lpNorm_sub_comm (fun _ : Phys => m') G] at h
  have hh := lp_mono hsub (hG.sub (memLp_const m))
  change lpNorm (fun _ : Phys => m'-m) 2 ν ≤ _ at h
  rw [const_norm] at h
  have hs := size_pos c hr
  have ht : 0 < θ*Real.sqrt θ := by positivity
  simp only [excess,size_scale c hr.le hθ.le]
  rw [size_scale c hr.le hθ.le] at h
  field_simp [hs.ne',ht.ne']
  dsimp [ν,μ] at h hh
  simp only [Pi.sub_def] at h hh
  nlinarith [h,hh]


private abbrev ballMeasure (c : Phys) (r : ℝ) := (volume : Measure Phys).restrict (Metric.ball c r)

/-- A harmonic comparison on a concentric pair controls the normalized
excess at the child's comparison centre. -/
theorem harmonic_step (G H : Phys → Phys) (c : Phys) {r θ C d : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hC : 0 ≤ C)
    (hG : MemLp G 2 (ballMeasure c r)) (hH : MemLp H 2 (ballMeasure c r))
    (hcomp : lpNorm (G-H) 2 (ballMeasure c r) ≤ d*size c r)
    (m m' : Phys)
    (hdec : lpNorm (fun x => H x-m') 2 (ballMeasure c (r*θ)) ≤
      C*θ^2*lpNorm (fun x => H x-m) 2 (ballMeasure c r)) :
    excess G c (r*θ) m' ≤
      C*Real.sqrt θ*excess G c r m + (1+C*θ^2)/(θ*Real.sqrt θ)*d := by
  have hsub : ballMeasure c (r*θ) ≤ ballMeasure c r := Measure.restrict_mono_set _
    (Metric.ball_subset_ball (show r*θ ≤ r by nlinarith))
  have hsm := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := fun _ : Phys => m')
    (hG.mono_measure hsub) (hH.mono_measure hsub) (by norm_num)
  have hlg := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := fun _ : Phys => m) hH hG (by norm_num)
  rw [lpNorm_sub_comm H G] at hlg
  have hraw := hsm.trans (add_le_add (lp_mono hsub (hG.sub hH) |>.trans hcomp)
    (hdec.trans (mul_le_mul_of_nonneg_left (hlg.trans (add_le_add_left hcomp _))
      (mul_nonneg hC (sq_nonneg θ)))))
  have hs := size_pos c hr
  have ht := Real.sqrt_pos.mpr hθ
  have ht' := Real.sq_sqrt hθ.le
  dsimp only [excess]
  rw [size_scale c hr.le hθ.le,div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hraw
       _ = _ := by
         field_simp [hs.ne',ht.ne',hθ.ne']
         ring_nf
         rw [ht']
         simp only [ballMeasure,Pi.sub_def]
         ring

/-- Restrict the frozen-coefficient comparison to the original gradient on
the ball. Both functions in the left side are genuine physical gradients. -/
theorem physical_replacement {c : Phys} {r a δ : ℝ} (hr : 0 < r) (ha : 0 < a) (hδ : 0 ≤ δ)
    {A U F : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (hpartial : ∀ i, HasWeakPartialOn U (D i) (Metric.ball c r) i)
    (hA : MemLp A ∞ (ballMeasure c r)) (hF : MemLp F 2 (ballMeasure c r))
    (hosc : ∀ᵐ x ∂ballMeasure c r, |a-A x| ≤ δ)
    (hw : Interior.WeakBallEquation c r A F D) :
    ∃ (w : InteriorOscillation.ScalarL2) (H : InteriorOscillation.VectorL2),
      (∀ i, HasWeakPartialOn (fun x => U x-w x) (fun x => H x i) (Metric.ball c r) i) ∧
      (∀ η ∈ testFns (Metric.ball c r), (∫ x, inner ℝ (gradient η x) (H x)) = 0) ∧
      a*lpNorm (Interior.derivativeField D - (H : Phys → Phys)) 2 (ballMeasure c r) ≤
        δ*lpNorm (Interior.derivativeField D) 2 (ballMeasure c r) +
          r*(InteriorOscillation.poincareFactor 0 1 : ℝ)*lpNorm F 2 (ballMeasure c r) := by
  let B := Metric.ball c r
  let G := Interior.derivativeField (fun i => B.indicator (D i))
  obtain ⟨w,H,_,hw',hz,he⟩ := InteriorOscillation.ball_harmonic_replacement hr ha hδ
    hpartial hA hF hosc hw
  refine ⟨w,H,hw',hz,?_⟩
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hG : MemLp G 2 volume := Interior.field_mem fun i =>
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr (hpartial i).2.1
  have hid : G = B.indicator (Interior.derivativeField D) := by
    funext x
    by_cases h : x ∈ B <;> ext i <;> simp [G,h,Interior.field_coord]
  have heq : Interior.derivativeField D =ᵐ[ballMeasure c r] G := by
    filter_upwards [ae_restrict_mem hB] with x hx
    rw [hid,indicator_of_mem hx]
  have hres : lpNorm (Interior.derivativeField D - (H : Phys → Phys)) 2 (ballMeasure c r) =
      lpNorm (G - (H : Phys → Phys)) 2 (ballMeasure c r) :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae (heq.sub Filter.EventuallyEq.rfl))
  have hnorm : lpNorm G 2 volume = lpNorm (Interior.derivativeField D) 2 (ballMeasure c r) := by
    rw [hid,← toReal_eLpNorm,← toReal_eLpNorm,eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]
  rw [hres,←hnorm]
  exact (mul_le_mul_of_nonneg_left
    (lp_mono Measure.restrict_le_self (hG.sub (Lp.memLp H))) ha.le).trans he


/-- Any harmonic decay constant permits a common contraction factor. -/
theorem contraction_scale {C : ℝ} (hC : 0 ≤ C) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ C*Real.sqrt θ ≤ 1/2 := by
  let s := (2*(C+1))⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have hhalf : s ≤ 1/2 := by dsimp [s]; rw [inv_eq_one_div]; gcongr; linarith
  refine ⟨s^2,by positivity,by nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) hs.le],?_⟩
  rw [Real.sqrt_sq hs.le]
  dsimp [s]; rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]; linarith

/-- A physical harmonic gradient may be compared to any affine slope. -/
def HarmonicDecayAt (C θ : ℝ) (c : Phys) (r : ℝ) : Prop :=
  ∀ (u : Phys → ℝ) (H : InteriorOscillation.VectorL2),
    (∀ i, HasWeakPartialOn u (fun x => H x i) (Metric.ball c r) i) →
    (∀ η ∈ testFns (Metric.ball c r), (∫ x, inner ℝ (gradient η x) (H x))=0) →
    ∀ m : Phys, ∃ m' : Phys,
      lpNorm (fun x => H x-m') 2 (ballMeasure c (r*θ)) ≤
        C*θ^2*lpNorm (fun x => H x-m) 2 (ballMeasure c r)

/-- Uniform control of all geometric-ball mean square gradients from the
physical weak equation, coefficient oscillation, forcing and harmonic decay.
The constant is independent of the initial radius, forcing and initial energy. -/
theorem physical_gradient_rms {C θ α ell J : ℝ} (hC : 0 ≤ C)
    (hθ : 0 < θ) (hθ' : θ < 1) (hgain : C*Real.sqrt θ ≤ 1/2)
    (hα : 0 < α) (hα' : α ≤ 1) (hell : 0 < ell) (hJ : 0 ≤ J) :
    ∃ M > (0:ℝ), ∀ {c : Phys} {R a K E : ℝ} (_ : 0 < R) (_ : R ≤ 1)
      (_ : ell ≤ a) (_ : 0 ≤ K)
      {A U F : Phys → ℝ} {D : Fin 3 → Phys → ℝ},
      lpNorm (Interior.derivativeField D) 2 (ballMeasure c R) ≤ E*size c R →
      (∀ r, 0 < r → r ≤ R →
        (∀ i, HasWeakPartialOn U (D i) (Metric.ball c r) i) ∧
        MemLp A ∞ (ballMeasure c r) ∧ MemLp F 2 (ballMeasure c r) ∧
        (∀ᵐ x ∂ballMeasure c r, |a-A x| ≤ J*r^α) ∧ Interior.WeakBallEquation c r A F D ∧
        lpNorm F 2 (ballMeasure c r) ≤ K*size c r) →
      (∀ r, 0 < r → r ≤ R → HarmonicDecayAt C θ c r) →
      ∀ n : ℕ, excess (Interior.derivativeField D) c (R*θ^n) 0 ≤ M*(E+K) := by
  let A₀ := (θ*Real.sqrt θ)⁻¹
  let t := θ^α
  let P : ℝ := InteriorOscillation.poincareFactor 0 1
  let Q := (J+P)/ell
  let B := (1+C*θ^2)/(θ*Real.sqrt θ)
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hP : 0 ≤ P := NNReal.coe_nonneg _
  have hQ : 0 ≤ Q := div_nonneg (add_nonneg hJ hP) hell.le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : 0 < t := Real.rpow_pos_of_pos hθ α
  have ht' : t < 1 := Real.rpow_lt_one hθ.le hθ' hα
  let X := Real.exp ((2*A₀+4)*(B*Q)/(1-t))
  refine ⟨(2*A₀+3)*X,mul_pos (by linarith) (Real.exp_pos _),?_⟩
  intro c R a K E hR hR' ha hK A U F D hinit hdata hdec n
  let G := Interior.derivativeField D
  let r := fun n : ℕ => R*θ^n
  let e := fun n m => excess G c (r n) m
  have hr n : 0 < r n := mul_pos hR (pow_pos hθ n)
  have hr' n : r n ≤ R := by
    exact mul_le_of_le_one_right hR.le (pow_le_one₀ hθ.le hθ'.le)
  have hrs n : r (n+1) = r n*θ := by dsimp [r]; rw [pow_succ,mul_assoc]
  have he n m : 0 ≤ e n m := div_nonneg (lpNorm_nonneg) (size_pos c (hr n)).le
  have htθ : θ ≤ t := by
    simpa [t] using Real.rpow_le_rpow_of_exponent_ge hθ hθ'.le hα'
  have hrn n : r n ≤ t^n :=
    (mul_le_of_le_one_left (pow_nonneg hθ.le n) hR').trans (pow_le_pow_left₀ hθ.le htθ n)
  have hrα n : (r n)^α ≤ t^n := by
    have hp : (θ^n)^α = t^n := by
      rw [← Real.rpow_natCast_mul hθ.le, mul_comm,Real.rpow_mul_natCast hθ.le]
    dsimp [r]; rw [Real.mul_rpow hR.le (pow_nonneg hθ.le n),hp]
    exact mul_le_of_le_one_left (pow_nonneg ht.le n) (Real.rpow_le_one hR.le hR' hα.le)
  have hstep (j : ℕ) (m : Phys) : ∃ m', e (j+1) m' ≤ e j m/2 +
      (B*Q)*t^j*(e j m+‖m‖+K) ∧ ‖m'-m‖ ≤ e (j+1) m' + A₀*e j m := by
    obtain ⟨hp,hA,hF,hos,hw,hfs⟩ := hdata (r j) (hr j) (hr' j)
    have hg : MemLp G 2 (ballMeasure c (r j)) := by
      apply memLp_finsetSum Finset.univ
      intro i _
      exact (hp i).2.1.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single i (1:ℝ) : Phys))
    obtain ⟨w,H,hh,hz,herr⟩ := physical_replacement (hr j) (hell.trans_le ha)
      (mul_nonneg hJ (Real.rpow_nonneg (hr j).le _)) hp hA hF hos hw
    obtain ⟨m',hd⟩ := hdec _ (hr j) (hr' j) _ H hh hz m
    let S := size c (r j)
    let T := e j m + ‖m‖ + K
    have hS : 0 < S := size_pos _ (hr _)
    have hT : 0 ≤ T := add_nonneg (add_nonneg (he _ _) (norm_nonneg _)) hK
    have hgS : lpNorm G 2 (ballMeasure c (r j)) ≤ T*S := by
      have h := (excess_add_mean G c (hr j) m).trans
        (le_add_of_nonneg_right (b := K) hK)
      simpa [T,e,excess, S] using (div_le_iff₀ hS).mp h
    have hKS : lpNorm F 2 (ballMeasure c (r j)) ≤ T*S :=
      hfs.trans (mul_le_mul_of_nonneg_right (by dsimp [T]; linarith [he j m,norm_nonneg m]) hS.le)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hrα j) hJ) hgS
      lpNorm_nonneg (mul_nonneg hJ (pow_nonneg ht.le j))
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (hrn j) hP) hKS
      lpNorm_nonneg (mul_nonneg (pow_nonneg ht.le j) hP)
    have hu : lpNorm (G - (H : Phys → Phys)) 2 (ballMeasure c (r j)) ≤ (Q*t^j*T)*S := by
      have h := (mul_le_mul_of_nonneg_right ha lpNorm_nonneg).trans (herr.trans (add_le_add h1 h2))
      calc _ ≤ (J*t^j*(T*S) + t^j*P*(T*S))/ell :=
            (le_div_iff₀ hell).mpr (by simpa [G,mul_comm ell] using h)
           _ = _ := by dsimp [Q]; ring
    have h := harmonic_step G H c (hr j) hθ hθ'.le hC hg
      ((Lp.memLp H).mono_measure Measure.restrict_le_self) hu m m' hd
    refine ⟨m',?_,?_⟩
    · change excess G c (r (j+1)) m' ≤ _
      rw [hrs]
      exact h.trans (by
        change C*Real.sqrt θ*e j m+B*(Q*t^j*T) ≤ _
        nlinarith [mul_le_mul_of_nonneg_right hgain (he j m)])
    · simpa [e,hrs,A₀] using mean_drift G c (hr j) hθ hθ'.le hg m m'
  obtain ⟨m,hm⟩ := campanato_mean_control e he hA₀ (mul_nonneg hB hQ) ht.le ht' hK hstep n
  have h0 : e 0 0 ≤ E := by
    simpa [e,r,excess,G] using (div_le_iff₀ (size_pos c hR)).mpr hinit
  have hm' := (excess_add_mean G c (hr n) m).trans
    ((add_comm (e n m) ‖m‖).le.trans hm)
  apply hm'.trans
  change ((2*A₀+3)*e 0 0+K)*X ≤ _
  have hh := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2*A₀+3 by linarith)
  have hh' : (2*A₀+3)*e 0 0+K ≤ (2*A₀+3)*(E+K) := by
    nlinarith [mul_nonneg hA₀ hK]
  calc _ ≤ ((2*A₀+3)*(E+K))*X := mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le
       _ = _ := by ring


/-- Lebesgue differentiation along the same sequence of concentric physical balls. -/
theorem ae_bound_of_geometric_rms {G : Phys → Phys} {R θ B : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) (hB : 0 ≤ B)
    (hG : ∀ c : Phys, MemLp G 2 (ballMeasure c R))
    (h : ∀ c : Phys, ∀ n : ℕ, excess G c (R*θ^n) 0 ≤ B) :
    ∀ᵐ x ∂(volume : Measure Phys), ‖G x‖ ≤ B := by
  let r := fun n : ℕ => R*θ^n
  have hr n : 0 < r n := mul_pos hR (pow_pos hθ n)
  have hloc : LocallyIntegrable (fun x => ‖G x‖^2) volume := by
    intro c
    exact ⟨Metric.ball c R,Metric.ball_mem_nhds c hR,(hG c).integrable_norm_pow (p:=2) (by decide)⟩
  have ht : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ').const_mul R,
      .of_forall hr⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hloc 1] with x hx
  have hlim := hx (fun _ : ℕ => x) r ht (Eventually.of_forall fun n => by
    simpa [Metric.mem_closedBall] using (hr n).le)
  apply (sq_le_sq₀ (norm_nonneg _) hB).mp
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have hball : Metric.closedBall x (r n) =ᵐ[volume] Metric.ball x (r n) := by
    rw [ae_eq_set,Metric.closedBall_sdiff_ball,Measure.addHaar_sphere,
      Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall,measure_empty]
    exact ⟨rfl,rfl⟩
  have hdom : ballMeasure x (r n) ≤ ballMeasure x R :=
    Measure.restrict_mono_set _ (Metric.ball_subset_ball (mul_le_of_le_one_right hR.le
      (pow_le_one₀ hθ.le hθ'.le)))
  have hsn : 0 < size x (r n) := size_pos _ (hr n)
  have hnorm : lpNorm G 2 (ballMeasure x (r n)) ≤ B * size x (r n) := by
    apply (div_le_iff₀ hsn).mp
    simpa [excess,r] using h x n
  rw [setAverage_eq,Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.restrict_congr_set hball, smul_eq_mul,
    HarmonicDecay.integral_sq_eq_lpNorm_sq ((hG x).mono_measure hdom)]
  have hsize : size x (r n)^2 = (volume : Measure Phys).real (Metric.ball x (r n)) :=
    Real.sq_sqrt measureReal_nonneg
  rw [← hsize,← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos hsn)]
  simpa [mul_pow] using pow_le_pow_left₀ lpNorm_nonneg hnorm 2

end ThermalCrystals.GradientIteration

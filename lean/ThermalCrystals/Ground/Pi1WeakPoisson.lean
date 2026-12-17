import ThermalCrystals.Ground.Pi1Envelope

/-!
# Weak-Poisson transfer through the dipole projection `chartPi1` (KN3L, Layer 1d)
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics InnerProductSpace Pointwise

namespace ThermalCrystals.Ground

open AxisBootstrap

/-! ## 1. The receiver Laplacian of a dipole times an even radial profile -/

/-- The Laplacian in the three receiver coordinates only. -/
def lapY {d : ℕ} (f : Chart d → ℝ) (z : Chart d) : ℝ :=
  ∑ a : Fin 3, fderiv ℝ (fun x => fderiv ℝ f x (axis (Sum.inr a))) z (axis (Sum.inr a))

/-- The Laplacian in the tag coordinates only. -/
def lapX {d : ℕ} (f : Chart d → ℝ) (z : Chart d) : ℝ :=
  ∑ a : Fin (2 * d + 3), fderiv ℝ (fun x => fderiv ℝ f x (axis (Sum.inl a))) z (axis (Sum.inl a))

theorem laplacian_eq_lapX_add_lapY {d : ℕ} (f : Chart d → ℝ) (z : Chart d) :
    laplacian f z = lapX f z + lapY f z := by
  simp only [laplacian, lapX, lapY, Fintype.sum_sum_type]

theorem axis_inr_apply {d : ℕ} (a : Fin 3) :
    axis (Sum.inr a : Coord d) = (0, EuclideanSpace.basisFun (Fin 3) ℝ a) := rfl

theorem evenRadialDeriv_axis {n : ℕ} (H : Dim n × ℝ → ℝ) (z : Dim n × Dim 1) (a : Fin 3) :
    evenRadialDeriv H z (0, EuclideanSpace.basisFun (Fin 3) ℝ a) =
      2 * evenSecond H (z.1, ‖z.2‖) * z.2 a := by
  simp [evenRadialDeriv, EuclideanSpace.inner_single_right]
  rw [Prod.mk_zero_zero]
  exact map_zero _

theorem sum_sq_receiver (y : Dim 1) : ∑ a : Fin 3, y a ^ 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- First derivative of a dipole times an even radial profile. -/
theorem fderiv_dipole_evenRadial_axis {n : ℕ} (H : Dim (2 * n + 1) × ℝ → ℝ) (hH : ContDiff ℝ ∞ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) (j a : Fin 3) (w : Chart n) :
    fderiv ℝ (fun w : Chart n => w.2 j * H (w.1, ‖w.2‖)) w (axis (Sum.inr a)) =
      w.2 j * (2 * evenSecond H (w.1, ‖w.2‖) * w.2 a) +
        H (w.1, ‖w.2‖) * (if a = j then 1 else 0) := by
  have hR : HasFDerivAt (fun w : Chart n => H (w.1, ‖w.2‖)) (evenRadialDeriv H w) w :=
    ((differentiable_evenRadial H hH heven) w).hasFDerivAt.congr_fderiv
      (fderiv_evenRadial H hH heven w)
  have hc : HasFDerivAt (fun w : Chart n => w.2 j)
      ((EuclideanSpace.proj j : Dim 1 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)) w :=
    ((EuclideanSpace.proj j : Dim 1 →L[ℝ] ℝ).hasFDerivAt).comp w
      (ContinuousLinearMap.snd ℝ (Dim (2 * n + 1)) (Dim 1)).hasFDerivAt
  have h : HasFDerivAt (fun w : Chart n => w.2 j * H (w.1, ‖w.2‖)) _ w := hc.mul hR
  rw [h.fderiv]
  simp only [axis_inr_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, evenRadialDeriv_axis, smul_eq_mul]
  simp [EuclideanSpace.basisFun_apply, eq_comm]

theorem hasFDerivAt_evenRadial_chart {n : ℕ} (H : Dim (2 * n + 1) × ℝ → ℝ) (hH : ContDiff ℝ ∞ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) (w : Chart n) :
    HasFDerivAt (fun w : Chart n => H (w.1, ‖w.2‖)) (evenRadialDeriv H w) w :=
  ((differentiable_evenRadial H hH heven) w).hasFDerivAt.congr_fderiv
    (fderiv_evenRadial H hH heven w)

theorem hasFDerivAt_receiver_coord {n : ℕ} (j : Fin 3) (w : Chart n) :
    HasFDerivAt (fun w : Chart n => w.2 j)
      ((EuclideanSpace.proj j : Dim 1 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)) w :=
  ((EuclideanSpace.proj j : Dim 1 →L[ℝ] ℝ).hasFDerivAt).comp w
    (ContinuousLinearMap.snd ℝ (Dim (2 * n + 1)) (Dim 1)).hasFDerivAt

theorem lapY_dipole_evenRadial {n : ℕ} (H : Dim (2 * n + 1) × ℝ → ℝ) (hH : ContDiff ℝ ∞ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) (j : Fin 3) (z : Chart n) :
    lapY (fun w : Chart n => w.2 j * H (w.1, ‖w.2‖)) z =
      z.2 j * (10 * evenSecond H (z.1, ‖z.2‖) +
        4 * ‖z.2‖ ^ 2 * evenSecond (evenSecond H) (z.1, ‖z.2‖)) := by
  have hE1s : ContDiff ℝ ∞ (evenSecond H) := evenSecond_smooth H hH
  have hE1e : ∀ X s, evenSecond H (X, -s) = evenSecond H (X, s) := evenSecond_even H hH heven
  have hR := hasFDerivAt_evenRadial_chart H hH heven z
  have hR1 := hasFDerivAt_evenRadial_chart (evenSecond H) hE1s hE1e z
  have hD (a : Fin 3) : fderiv ℝ (fun x : Chart n => fderiv ℝ (fun w : Chart n => w.2 j * H (w.1, ‖w.2‖)) x
      (axis (Sum.inr a))) z (axis (Sum.inr a)) =
      (if j = a then 2 * evenSecond H (z.1, ‖z.2‖) * z.2 a else 0) +
      z.2 j * (2 * (2 * evenSecond (evenSecond H) (z.1, ‖z.2‖) * z.2 a) * z.2 a +
        2 * evenSecond H (z.1, ‖z.2‖) * 1) +
      (if a = j then 2 * evenSecond H (z.1, ‖z.2‖) * z.2 a else 0) := by
    have hfun : (fun x : Chart n => fderiv ℝ (fun w : Chart n => w.2 j * H (w.1, ‖w.2‖)) x
        (axis (Sum.inr a))) = fun x : Chart n =>
        x.2 j * (2 * evenSecond H (x.1, ‖x.2‖) * x.2 a) + H (x.1, ‖x.2‖) * (if a = j then 1 else 0) :=
      funext fun x => fderiv_dipole_evenRadial_axis H hH heven j a x
    rw [hfun]
    have h : HasFDerivAt (fun x : Chart n =>
        x.2 j * (2 * evenSecond H (x.1, ‖x.2‖) * x.2 a) + H (x.1, ‖x.2‖) * (if a = j then 1 else 0)) _ z :=
      ((hasFDerivAt_receiver_coord j z).mul
        ((hR1.const_mul 2).mul (hasFDerivAt_receiver_coord a z))).add (hR.mul_const _)
    rw [h.fderiv]
    simp only [axis_inr_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, evenRadialDeriv_axis,
      smul_eq_mul]
    have e1 : (EuclideanSpace.proj a : Dim 1 →L[ℝ] ℝ)
        ((ContinuousLinearMap.snd ℝ (Dim (2 * n + 1)) (Dim 1)) (0, EuclideanSpace.basisFun (Fin 3) ℝ a)) = 1 := by
      simp [EuclideanSpace.basisFun_apply]
    have e2 : (EuclideanSpace.proj j : Dim 1 →L[ℝ] ℝ)
        ((ContinuousLinearMap.snd ℝ (Dim (2 * n + 1)) (Dim 1)) (0, EuclideanSpace.basisFun (Fin 3) ℝ a)) =
        if j = a then 1 else 0 := by
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [e1, e2]
    simp only [Pi.mul_apply]
    by_cases hj : j = a
    · subst hj
      simp only [↓reduceIte]
      ring
    · have hj' : a ≠ j := Ne.symm hj
      simp only [hj, hj', ite_false]
      ring
  rw [lapY]
  simp only [hD]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hm : ∑ a : Fin 3, z.2 j * (2 * (2 * evenSecond (evenSecond H) (z.1, ‖z.2‖) * z.2 a) * z.2 a +
      2 * evenSecond H (z.1, ‖z.2‖) * 1) =
      z.2 j * (4 * evenSecond (evenSecond H) (z.1, ‖z.2‖) * ‖z.2‖ ^ 2 + 6 * evenSecond H (z.1, ‖z.2‖)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← sum_sq_receiver z.2]
    have : ∑ a : Fin 3, 2 * (2 * evenSecond (evenSecond H) (z.1, ‖z.2‖) * z.2 a) * z.2 a =
        4 * evenSecond (evenSecond H) (z.1, ‖z.2‖) * ∑ a : Fin 3, z.2 a ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_eq']
  ring

/-! ## 2. The receiver Laplacian as a Laplacian of the receiver slice -/

/-- The Laplacian of a function on the receiver space, as a sum of second directional derivatives
in the standard basis. -/
def lap3 (g : Dim 1 → ℝ) (y : Dim 1) : ℝ :=
  ∑ a : Fin 3, fderiv ℝ (fun x => fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ a)) y
    (EuclideanSpace.basisFun (Fin 3) ℝ a)

theorem fderiv_slice {n : ℕ} {F : Chart n → ℝ} (hF : Differentiable ℝ F) (X : Dim (2 * n + 1))
    (y v : Dim 1) :
    fderiv ℝ (fun y' : Dim 1 => F (X, y')) y v = fderiv ℝ F (X, y) (0, v) := by
  have hι : HasFDerivAt (fun y' : Dim 1 => ((X, y') : Chart n))
      (ContinuousLinearMap.inr ℝ (Dim (2 * n + 1)) (Dim 1)) y :=
    hasFDerivAt_prodMk_right X y
  have h := (hF (X, y)).hasFDerivAt.comp y hι
  have h' : HasFDerivAt (fun y' : Dim 1 => F (X, y')) _ y := h
  rw [h'.fderiv]
  simp

theorem lapY_eq_lap3_slice {n : ℕ} {F : Chart n → ℝ} (hF : ContDiff ℝ ∞ F) (X : Dim (2 * n + 1))
    (y : Dim 1) :
    lapY F (X, y) = lap3 (fun y' : Dim 1 => F (X, y')) y := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hG (a : Fin 3) : Differentiable ℝ (fun x : Chart n =>
      fderiv ℝ F x (axis (Sum.inr a))) :=
    ((smooth_direction hF (axis (Sum.inr a))).differentiable (by simp))
  unfold lapY lap3
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : (fun y' : Dim 1 => fderiv ℝ (fun y'' : Dim 1 => F (X, y'')) y'
      (EuclideanSpace.basisFun (Fin 3) ℝ a)) =
      fun y' : Dim 1 => (fun x : Chart n => fderiv ℝ F x (axis (Sum.inr a))) (X, y') := by
    funext y'
    rw [fderiv_slice hFd]
    rfl
  rw [e1, fderiv_slice (hG a) X y]
  rfl

/-! ## 3. Green's identity on the receiver space -/

theorem contDiff_fderiv_dir {g : Dim 1 → ℝ} (hg : ContDiff ℝ ∞ g) (v : Dim 1) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem integral_mul_fderiv_smooth {f g : Dim 1 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (v : Dim 1) :
    ∫ y, f y * fderiv ℝ g y v = -∫ y, fderiv ℝ f y v * g y := by
  have hdf := contDiff_fderiv_dir hf v
  have hdg := contDiff_fderiv_dir hg v
  have i1 : Integrable (fun x => fderiv ℝ f x v * g x) volume :=
    (hdf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_right
  have i2 : Integrable (fun x => f x * fderiv ℝ g x v) volume :=
    (hf.continuous.mul hdg.continuous).integrable_of_hasCompactSupport hc.mul_right
  have i3 : Integrable (fun x => f x * g x) volume :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hg.differentiable (by simp)) x)

theorem contDiff_lap3 {g : Dim 1 → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lap3 g) := by
  unfold lap3
  refine ContDiff.sum fun a _ => ?_
  exact contDiff_fderiv_dir (contDiff_fderiv_dir hg _) _

theorem hasCompactSupport_lap3 {g : Dim 1 → ℝ} (hc : HasCompactSupport g) :
    HasCompactSupport (lap3 g) := by
  have h : lap3 g = ∑ a : Fin 3, fun y => fderiv ℝ (fun x => fderiv ℝ g x
      (EuclideanSpace.basisFun (Fin 3) ℝ a)) y (EuclideanSpace.basisFun (Fin 3) ℝ a) := by
    funext y
    simp [lap3, Finset.sum_apply]
  rw [h]
  exact Finset.sum_induction _ HasCompactSupport (fun f g hf hg => hf.add hg)
    HasCompactSupport.zero fun a _ => (hc.fderiv_apply ℝ _).fderiv_apply ℝ _

/-- Green's identity for a compactly supported smooth test and a smooth function. -/
theorem green3 {ψ g : Dim 1 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hg : ContDiff ℝ ∞ g) : ∫ y, ψ y * lap3 g y = ∫ y, lap3 ψ y * g y := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdψ (a : Fin 3) := contDiff_fderiv_dir hψ (b a)
  have hdg (a : Fin 3) := contDiff_fderiv_dir hg (b a)
  have hint1 (a : Fin 3) : Integrable (fun y => ψ y * fderiv ℝ (fun x => fderiv ℝ g x (b a)) y (b a)) :=
    (hψ.continuous.mul (contDiff_fderiv_dir (hdg a) (b a)).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  have hint2 (a : Fin 3) : Integrable (fun y => fderiv ℝ (fun x => fderiv ℝ ψ x (b a)) y (b a) * g y) :=
    ((contDiff_fderiv_dir (hdψ a) (b a)).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ (b a)).fderiv_apply ℝ (b a)).mul_right
  simp only [lap3, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun a _ => hint1 a), integral_finsetSum _ (fun a _ => hint2 a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_mul_fderiv_smooth hψ hc (hdg a) (b a),
    integral_mul_fderiv_smooth (hdψ a) (hc.fderiv_apply ℝ (b a)) hg (b a), neg_neg]

/-! ## 4. Polar coordinates for dipole-weighted integrals -/

theorem integral_dipole_radial_polar (j : Fin 3) (Ψ : ℝ → ℝ) {G : Dim 1 → ℝ}
    (hi : Integrable (fun y : Dim 1 => y j * Ψ ‖y‖ * G y)) :
    ∫ y : Dim 1, y j * Ψ ‖y‖ * G y =
      ∫ s in Ioi (0 : ℝ), s ^ 3 * Ψ s *
        ∫ θ : sphere (0 : Dim 1) 1, (θ : Dim 1) j * G (s • (θ : Dim 1)) ∂pi1SphereMeasure := by
  rw [integral_polar hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
  simp only [smul_eq_mul]
  have hnorm (θ : sphere (0 : Dim 1) 1) : ‖s • (θ : Dim 1)‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, norm_eq_of_mem_sphere θ, mul_one]
  have : ∀ θ : sphere (0 : Dim 1) 1, (s • (θ : Dim 1)) j * Ψ ‖s • (θ : Dim 1)‖ * G (s • (θ : Dim 1)) =
      (s * Ψ s) * ((θ : Dim 1) j * G (s • (θ : Dim 1))) := by
    intro θ
    rw [hnorm]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [this]
  rw [integral_const_mul]
  change s ^ 2 * ((s * Ψ s) * _) = _
  ring

/-! ## 5. The dipole coefficient on spheres through the profile -/

theorem sphere_coeff_eq_profile {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ) (j : Fin 3)
    (X : Dim (2 * n + 1)) {s : ℝ} (hs : 0 < s) :
    ∫ θ : sphere (0 : Dim 1) 1, (θ : Dim 1) j * φ (X, s • (θ : Dim 1)) ∂pi1SphereMeasure =
      (4 * Real.pi / 3) * (s * pi1Profile φ j (X, s)) := by
  let e : Dim 1 := EuclideanSpace.basisFun (Fin 3) ℝ j
  let z : Chart n := (X, s • e)
  have hz : z.2 ≠ 0 := by
    have : z.2 j = s := by simp [z, e, EuclideanSpace.basisFun_apply]
    intro h
    rw [h] at this
    simp at this
    exact hs.ne' this.symm
  have hnorm : ‖z.2‖ = s := by
    simp [z, e, norm_smul, Real.norm_of_nonneg hs.le]
  have h1 := pi1_eq_sum_pi1Profile φ hφ z
  have hu : ‖z.2‖⁻¹ • z.2 = e := by
    rw [hnorm]; simp [z, e, smul_smul, hs.ne']
  have key (θ : Dim 1) : inner ℝ (‖z.2‖⁻¹ • z.2) θ = θ j := by
    rw [hu]; simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have h2 : pi1 φ z = (3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1,
      (θ : Dim 1) j * φ (X, s • (θ : Dim 1)) ∂pi1SphereMeasure := by
    unfold pi1
    rw [if_neg hz]
    simp only [key]
    simp only [hnorm, smul_eq_mul]
    rfl
  have h3 : ∑ i : Fin 3, z.2 i * pi1Profile φ i (z.1, ‖z.2‖) = s * pi1Profile φ j (X, s) := by
    rw [Finset.sum_eq_single j]
    · have hzj : z.2 j = s := by simp [z, e, EuclideanSpace.basisFun_apply]
      rw [hzj]
      show s * pi1Profile φ j (z.1, ‖z.2‖) = _
      rw [hnorm]
    · intro i _ hij
      simp [z, e, EuclideanSpace.basisFun_apply, Pi.single_apply, hij]
    · simp
  rw [h3] at h1
  have hpi : (4 * Real.pi / 3) * (3 / (4 * Real.pi)) = 1 := by
    field_simp
  calc _ = (4 * Real.pi / 3) * ((3 / (4 * Real.pi)) * ∫ θ : sphere (0 : Dim 1) 1,
        (θ : Dim 1) j * φ (X, s • (θ : Dim 1)) ∂pi1SphereMeasure) := by
        rw [← mul_assoc, hpi, one_mul]
    _ = _ := by rw [← h2, h1]

/-! ## 6. The radial pairing identity -/

theorem integral_sq_coord_sphere_j (j : Fin 3) :
    ∫ θ : sphere (0 : Dim 1) 1, ((θ : Dim 1) j) ^ 2 ∂pi1SphereMeasure = 4 * Real.pi / 3 := by
  have h := integral_sq_inner_sphere (EuclideanSpace.basisFun (Fin 3) ℝ j) (by simp)
  convert h using 3 with θ
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem polar_dipole_eval (j : Fin 3) (Ψ : ℝ → ℝ) (G : Dim 1 → ℝ) (c : ℝ → ℝ)
    (hc : ∀ s : ℝ, 0 < s → ∫ θ : sphere (0 : Dim 1) 1, (θ : Dim 1) j * G (s • (θ : Dim 1)) ∂pi1SphereMeasure = c s)
    (hi : Integrable (fun y : Dim 1 => y j * Ψ ‖y‖ * G y)) :
    ∫ y : Dim 1, y j * Ψ ‖y‖ * G y = ∫ s in Ioi (0 : ℝ), s ^ 3 * Ψ s * c s := by
  rw [integral_dipole_radial_polar j Ψ hi]
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [hc s hs]

/-- Coefficient of a dipole times a radial profile. -/
theorem sphere_coeff_dipole_radial (j : Fin 3) (P : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ θ : sphere (0 : Dim 1) 1, (θ : Dim 1) j * ((s • (θ : Dim 1)) j * P ‖s • (θ : Dim 1)‖)
      ∂pi1SphereMeasure = (4 * Real.pi / 3) * (s * P s) := by
  have hnorm (θ : sphere (0 : Dim 1) 1) : ‖s • (θ : Dim 1)‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, norm_eq_of_mem_sphere θ, mul_one]
  have : ∀ θ : sphere (0 : Dim 1) 1, (θ : Dim 1) j * ((s • (θ : Dim 1)) j * P ‖s • (θ : Dim 1)‖) =
      (s * P s) * ((θ : Dim 1) j) ^ 2 := by
    intro θ
    rw [hnorm]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [this]
  rw [integral_const_mul, integral_sq_coord_sphere_j]
  ring

theorem radial_pairing_identity (j : Fin 3) {F g ψ : Dim 1 → ℝ} {w H0 K0 P Q : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψdef : ∀ y, ψ y = y j * w ‖y‖) (hgdef : ∀ y, g y = y j * H0 ‖y‖)
    (hlψ : ∀ y, lap3 ψ y = y j * Q ‖y‖) (hlg : ∀ y, lap3 g y = y j * P ‖y‖)
    (hCF : ∀ s : ℝ, 0 < s → ∫ θ : sphere (0 : Dim 1) 1, (θ : Dim 1) j * F (s • (θ : Dim 1))
      ∂pi1SphereMeasure = (4 * Real.pi / 3) * (s * H0 s))
    (hCΔ : ∀ s : ℝ, 0 < s → ∫ θ : sphere (0 : Dim 1) 1, (θ : Dim 1) j * lap3 F (s • (θ : Dim 1))
      ∂pi1SphereMeasure = (4 * Real.pi / 3) * (s * K0 s))
    (hw : Continuous w) (hwc : HasCompactSupport w) (hK0 : Continuous K0) (hP : Continuous P) :
    ∫ s in Ioi (0 : ℝ), s ^ 4 * w s * (K0 s - P s) = 0 := by
  set D : ℝ := 4 * Real.pi / 3 with hD
  have hDne : D ≠ 0 := by positivity
  have hlF := contDiff_lap3 hF
  have hlψs := contDiff_lap3 hψ
  have hlψc := hasCompactSupport_lap3 hψc
  -- the two compact-support integrability facts
  have i1 : Integrable (fun y : Dim 1 => y j * w ‖y‖ * lap3 F y) :=
    ((hψ.continuous.mul hlF.continuous).integrable_of_hasCompactSupport hψc.mul_right).congr
      (Eventually.of_forall fun y => by simp only [Pi.mul_apply, hψdef])
  have i3 : Integrable (fun y : Dim 1 => y j * Q ‖y‖ * F y) :=
    ((hlψs.continuous.mul hF.continuous).integrable_of_hasCompactSupport hlψc.mul_right).congr
      (Eventually.of_forall fun y => by simp only [Pi.mul_apply, hlψ])
  have i4 : Integrable (fun y : Dim 1 => y j * Q ‖y‖ * g y) :=
    ((hlψs.continuous.mul hg.continuous).integrable_of_hasCompactSupport hlψc.mul_right).congr
      (Eventually.of_forall fun y => by simp only [Pi.mul_apply, hlψ])
  have hlgs := contDiff_lap3 hg
  have i6 : Integrable (fun y : Dim 1 => y j * w ‖y‖ * lap3 g y) :=
    ((hψ.continuous.mul hlgs.continuous).integrable_of_hasCompactSupport hψc.mul_right).congr
      (Eventually.of_forall fun y => by simp only [Pi.mul_apply, hψdef])
  have e1 : ∫ y, ψ y * lap3 F y = ∫ s in Ioi (0 : ℝ), s ^ 3 * w s * (D * (s * K0 s)) := by
    rw [← polar_dipole_eval j w (lap3 F) (fun s => D * (s * K0 s)) hCΔ i1]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [Pi.mul_apply, hψdef])
  have e3 : ∫ y, lap3 ψ y * F y = ∫ s in Ioi (0 : ℝ), s ^ 3 * Q s * (D * (s * H0 s)) := by
    rw [← polar_dipole_eval j Q F (fun s => D * (s * H0 s)) hCF i3]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [Pi.mul_apply, hlψ])
  have hCg : ∀ s : ℝ, 0 < s → ∫ θ : sphere (0 : Dim 1) 1, (θ : Dim 1) j * g (s • (θ : Dim 1))
      ∂pi1SphereMeasure = D * (s * H0 s) := by
    intro s hs
    simp only [hgdef]
    exact sphere_coeff_dipole_radial j H0 hs
  have e4 : ∫ y, lap3 ψ y * g y = ∫ s in Ioi (0 : ℝ), s ^ 3 * Q s * (D * (s * H0 s)) := by
    rw [← polar_dipole_eval j Q g (fun s => D * (s * H0 s)) hCg i4]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [Pi.mul_apply, hlψ])
  have hClg : ∀ s : ℝ, 0 < s → ∫ θ : sphere (0 : Dim 1) 1, (θ : Dim 1) j * lap3 g (s • (θ : Dim 1))
      ∂pi1SphereMeasure = D * (s * P s) := by
    intro s hs
    simp only [hlg]
    exact sphere_coeff_dipole_radial j P hs
  have e6 : ∫ y, ψ y * lap3 g y = ∫ s in Ioi (0 : ℝ), s ^ 3 * w s * (D * (s * P s)) := by
    rw [← polar_dipole_eval j w (lap3 g) (fun s => D * (s * P s)) hClg i6]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [Pi.mul_apply, hψdef])
  have g2 := green3 hψ hψc hF
  have g5 := green3 hψ hψc hg
  have key : ∫ s in Ioi (0 : ℝ), s ^ 3 * w s * (D * (s * K0 s)) =
      ∫ s in Ioi (0 : ℝ), s ^ 3 * w s * (D * (s * P s)) := by
    rw [← e1, ← e6, g2, g5, e3, ← e4]
  -- integrability of the one-dimensional integrands
  have hint (Φ : ℝ → ℝ) (hΦ : Continuous Φ) :
      Integrable (fun s : ℝ => s ^ 3 * w s * (D * (s * Φ s))) volume := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (hwc.mono ?_)
    intro s hs
    rw [Function.mem_support] at hs ⊢
    intro h0
    apply hs
    simp [h0]
  have hdiff := integral_sub (hint K0 hK0).integrableOn (hint P hP).integrableOn
    (μ := volume.restrict (Ioi (0 : ℝ)))
  have h0 : ∫ s in Ioi (0 : ℝ), (s ^ 3 * w s * (D * (s * K0 s)) - s ^ 3 * w s * (D * (s * P s))) = 0 := by
    rw [hdiff, key, sub_self]
  have hcalc : ∀ s : ℝ, s ^ 4 * w s * (K0 s - P s) =
      D⁻¹ * (s ^ 3 * w s * (D * (s * K0 s)) - s ^ 3 * w s * (D * (s * P s))) := by
    intro s
    field_simp
  simp_rw [hcalc]
  rw [integral_const_mul, h0, mul_zero]

/-! ## 7. The receiver Laplacian acts on the dipole profile by `10 E₁ + 4 s² E₂` -/

theorem contDiff_lapY {d : ℕ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (lapY φ) := by
  unfold lapY
  exact ContDiff.sum fun a _ => smooth_direction (smooth_direction hφ _) _

theorem contDiff_dipole_evenRadial {n : ℕ} {H : Dim (2 * n + 1) × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (heven : ∀ X s, H (X, -s) = H (X, s)) (j : Fin 3) :
    ContDiff ℝ ∞ (fun w : Chart n => w.2 j * H (w.1, ‖w.2‖)) :=
  (((EuclideanSpace.proj j : Dim 1 →L[ℝ] ℝ).contDiff.comp contDiff_snd)).mul
    (contDiff_evenRadial H hH heven)

theorem contDiff_comp_abs {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ Ioi 0) : ContDiff ℝ ∞ (fun s : ℝ => w |s|) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hz : (fun s : ℝ => w |s|) =ᶠ[𝓝 0] fun _ => 0 := by
      have h0 : w =ᶠ[𝓝 0] fun _ => 0 := by
        have : (0 : ℝ) ∉ tsupport w := fun h => lt_irrefl (0 : ℝ) (mem_Ioi.mp (hs h))
        exact (notMem_tsupport_iff_eventuallyEq.mp this)
      have : Tendsto (fun s : ℝ => |s|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ))
      exact this.eventually h0
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact hw.contDiffAt.comp x (contDiffAt_abs hx)

/-- The key identity: the profile of the receiver Laplacian. -/
theorem pi1Profile_lapY_eq {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ) (j : Fin 3)
    (X : Dim (2 * n + 1)) {s : ℝ} (hs : 0 < s) :
    pi1Profile (lapY φ) j (X, s) =
      10 * evenSecond (pi1Profile φ j) (X, s) +
        4 * s ^ 2 * evenSecond (evenSecond (pi1Profile φ j)) (X, s) := by
  set H := pi1Profile φ j with hHdef
  have hHs : ContDiff ℝ ∞ H := pi1Profile_smooth φ hφ j
  have hHe : ∀ X s, H (X, -s) = H (X, s) := pi1Profile_even φ hφ j
  have hlφ := contDiff_lapY hφ
  set K := pi1Profile (lapY φ) j with hKdef
  let P : ℝ → ℝ := fun s => 10 * evenSecond H (X, s) + 4 * s ^ 2 * evenSecond (evenSecond H) (X, s)
  have hP : Continuous P := by
    have h1 : Continuous (evenSecond H) := (evenSecond_smooth H hHs).continuous
    have h2 : Continuous (evenSecond (evenSecond H)) :=
      (evenSecond_smooth _ (evenSecond_smooth H hHs)).continuous
    have : Continuous (fun s : ℝ => ((X, s) : Dim (2 * n + 1) × ℝ)) := by fun_prop
    exact (continuous_const.mul (h1.comp this)).add
      ((continuous_const.mul (continuous_pow 2)).mul (h2.comp this))
  have hK0 : Continuous (fun s : ℝ => K (X, s)) :=
    ((pi1Profile_smooth _ hlφ j).continuous).comp (by fun_prop)
  have hH0 : Continuous (fun s : ℝ => H (X, s)) := hHs.continuous.comp (by fun_prop)
  -- the weak identity for every smooth test radial profile
  have hmain : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ Ioi 0 →
      ∫ s in Ioi (0 : ℝ), s ^ 4 * w s * (K (X, s) - P s) = 0 := by
    intro w hw hwc hws
    let Ht : Dim (2 * n + 1) × ℝ → ℝ := fun p => w |p.2|
    have hHt : ContDiff ℝ ∞ Ht := (contDiff_comp_abs hw hwc hws).comp contDiff_snd
    have hHte : ∀ X s, Ht (X, -s) = Ht (X, s) := fun X s => by simp [Ht]
    let Q : ℝ → ℝ := fun s =>
      10 * evenSecond Ht (X, s) + 4 * s ^ 2 * evenSecond (evenSecond Ht) (X, s)
    let ψt : Chart n → ℝ := fun z => z.2 j * Ht (z.1, ‖z.2‖)
    let ψ : Dim 1 → ℝ := fun y => y j * w ‖y‖
    have hψeq : ψ = fun y : Dim 1 => ψt (X, y) := by
      funext y
      simp [ψ, ψt, Ht, abs_norm]
    have hψt : ContDiff ℝ ∞ ψt := contDiff_dipole_evenRadial hHt hHte j
    have hψ : ContDiff ℝ ∞ ψ :=
      (((EuclideanSpace.proj j : Dim 1 →L[ℝ] ℝ).contDiff)).mul (contDiff_radial hw hws hwc)
    have hψc : HasCompactSupport ψ := (hasCompactSupport_radial hws hwc).mul_left
    let ft : Chart n → ℝ := fun z => z.2 j * H (z.1, ‖z.2‖)
    let g : Dim 1 → ℝ := fun y => y j * H (X, ‖y‖)
    have hft : ContDiff ℝ ∞ ft := contDiff_dipole_evenRadial hHs hHe j
    have hgeq : g = fun y : Dim 1 => ft (X, y) := rfl
    have hg : ContDiff ℝ ∞ g := by
      rw [hgeq]; exact hft.comp (contDiff_const.prodMk contDiff_id)
    let F : Dim 1 → ℝ := fun y => φ (X, y)
    have hF : ContDiff ℝ ∞ F := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hlFeq : ∀ y, lap3 F y = lapY φ (X, y) := fun y => (lapY_eq_lap3_slice hφ X y).symm
    refine radial_pairing_identity j (F := F) (g := g) (ψ := ψ) (w := w) (H0 := fun s => H (X, s))
      (K0 := fun s => K (X, s)) (P := P) (Q := Q) hF hg hψ hψc (fun y => rfl) (fun y => rfl) ?_ ?_ ?_ ?_
      hw.continuous hwc hK0 hP
    · intro y
      have := lapY_dipole_evenRadial Ht hHt hHte j (X, y)
      rw [hψeq, ← lapY_eq_lap3_slice hψt X y]
      simpa [ψt, Q] using this
    · intro y
      have := lapY_dipole_evenRadial H hHs hHe j (X, y)
      rw [hgeq, ← lapY_eq_lap3_slice hft X y]
      simpa [ft, P] using this
    · intro s hs
      exact sphere_coeff_eq_profile φ hφ j X hs
    · intro s hs
      simp only [hlFeq]
      exact sphere_coeff_eq_profile (lapY φ) hlφ j X hs
  -- fundamental lemma on `(0, ∞)`
  let f : ℝ → ℝ := fun s => s ^ 4 * (K (X, s) - P s)
  have hf : Continuous f := (continuous_pow 4).mul (hK0.sub hP)
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioi (0 : ℝ) → f x = 0 := by
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrable.locallyIntegrableOn _) ?_
    intro g hg hgc hgs
    have hz : ∀ x ∉ Ioi (0 : ℝ), g x • f x = 0 := by
      intro x hx
      have : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hgs h)
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine Eq.trans (setIntegral_congr_fun (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      (g := fun x : ℝ => x ^ 4 * g x * (K (X, x) - P x)) fun x _ => ?_) (hmain g hg hgc hgs)
    simp only [f, smul_eq_mul]
    ring
  have h0 : f =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))] fun _ => 0 :=
    (ae_restrict_iff' (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))).mpr (hae.mono fun x hx hx' => hx hx')
  have hEq := Measure.eqOn_open_of_ae_eq h0 isOpen_Ioi hf.continuousOn continuousOn_const hs
  simp only [f] at hEq
  have h4 : s ^ 4 ≠ 0 := by positivity
  have := (mul_eq_zero.mp hEq).resolve_left h4
  simp only [P] at this ⊢
  linarith

/-! ## 8. Commutation of the receiver Laplacian with `pi1` -/

theorem lapY_finset_sum {d : ℕ} {ι : Type*} (u : Finset ι) {f : ι → Chart d → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (z : Chart d) :
    lapY (fun w => ∑ i ∈ u, f i w) z = ∑ i ∈ u, lapY (f i) z := by
  have h1 (a : Coord d) : (fun x : Chart d => fderiv ℝ (fun w => ∑ i ∈ u, f i w) x (axis a)) =
      fun x => ∑ i ∈ u, fderiv ℝ (f i) x (axis a) := by
    funext x
    rw [fderiv_fun_sum (fun i _ => ((hf i).differentiable (by simp)) x)]
    simp [ContinuousLinearMap.sum_apply]
  unfold lapY
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1]
  rw [fderiv_fun_sum (fun i _ => ((smooth_direction (hf i) (axis (Sum.inr a))).differentiable (by simp)) z)]
  simp [ContinuousLinearMap.sum_apply]

theorem lapY_pi1 {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : Chart n) :
    lapY (pi1 φ) z = pi1 (lapY φ) z := by
  have hlφ := contDiff_lapY hφ
  have hfun : pi1 φ = fun w : Chart n => ∑ j : Fin 3, w.2 j * pi1Profile φ j (w.1, ‖w.2‖) :=
    funext (pi1_eq_sum_pi1Profile φ hφ)
  have hf (j : Fin 3) : ContDiff ℝ ∞ (fun w : Chart n => w.2 j * pi1Profile φ j (w.1, ‖w.2‖)) :=
    contDiff_dipole_evenRadial (pi1Profile_smooth φ hφ j) (pi1Profile_even φ hφ j) j
  by_cases hz : z.2 = 0
  · have h0 : lapY (pi1 φ) z = 0 := by
      rw [hfun, lapY_finset_sum _ hf]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [lapY_dipole_evenRadial _ (pi1Profile_smooth φ hφ j) (pi1Profile_even φ hφ j)]
      simp [hz]
    rw [h0, show z = (z.1, 0) from Prod.ext rfl hz, pi1_axis]
  · have hs : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
    rw [hfun, lapY_finset_sum _ hf, pi1_eq_sum_pi1Profile (lapY φ) hlφ z]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lapY_dipole_evenRadial _ (pi1Profile_smooth φ hφ j) (pi1Profile_even φ hφ j),
      pi1Profile_lapY_eq φ hφ j z.1 hs]

/-! ## 9. Commutation of the tag derivatives with `pi1` -/

theorem fderiv_slice_left {n : ℕ} {F : Chart n → ℝ} (hF : Differentiable ℝ F) (X : Dim (2 * n + 1))
    (y : Dim 1) (v : Dim (2 * n + 1)) :
    fderiv ℝ (fun X' : Dim (2 * n + 1) => F (X', y)) X v = fderiv ℝ F (X, y) (v, 0) := by
  have hι : HasFDerivAt (fun X' : Dim (2 * n + 1) => ((X', y) : Chart n))
      (ContinuousLinearMap.inl ℝ (Dim (2 * n + 1)) (Dim 1)) X :=
    hasFDerivAt_prodMk_left X y
  have h := (hF (X, y)).hasFDerivAt.comp X hι
  have h' : HasFDerivAt (fun X' : Dim (2 * n + 1) => F (X', y)) _ X := h
  rw [h'.fderiv]
  simp

theorem fderiv_pi1_X {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : Dim (2 * n + 1)) (z : Chart n) :
    fderiv ℝ (pi1 φ) z (v, 0) = pi1 (fun w => fderiv ℝ φ w (v, 0)) z := by
  have hdiff : Differentiable ℝ (pi1 φ) := (contDiff_pi1 φ hφ).differentiable (by simp)
  rw [← fderiv_slice_left hdiff z.1 z.2 v]
  by_cases hy : z.2 = 0
  · have h0 : (fun X' : Dim (2 * n + 1) => pi1 φ (X', z.2)) = fun _ => 0 := by
      funext X'; rw [hy]; exact pi1_axis φ X'
    rw [h0, show z = (z.1, 0) from Prod.ext rfl hy, pi1_axis]
    simp
  · have hD : ContDiff ℝ ∞ (fun q => fderiv ℝ φ q) :=
      hφ.fderiv_right (m := ∞) (by simp)
    have hDc : Continuous (fun q => fderiv ℝ φ q) := hD.continuous
    obtain ⟨C, hC⟩ := hDc.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
    let y0 := z.2
    let r := ‖y0‖
    let u : Dim 1 := r⁻¹ • y0
    have hr : 0 < r := norm_pos_iff.mpr hy
    have hu : ‖u‖ = 1 := by
      dsimp [u, r]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    let F : Dim (2 * n + 1) → sphere (0 : Dim 1) 1 → ℝ := fun X θ =>
      inner ℝ u (θ : Dim 1) * φ (X, r • (θ : Dim 1))
    let F' : Dim (2 * n + 1) → sphere (0 : Dim 1) 1 → Dim (2 * n + 1) →L[ℝ] ℝ := fun X θ =>
      inner ℝ u (θ : Dim 1) • (fderiv ℝ φ (X, r • (θ : Dim 1))).comp
        (ContinuousLinearMap.inl ℝ (Dim (2 * n + 1)) (Dim 1))
    have hFd : ∀ θ : sphere (0 : Dim 1) 1, ∀ X, HasFDerivAt (fun X' => F X' θ) (F' X θ) X := by
      intro θ X
      have hι : HasFDerivAt (fun X' : Dim (2 * n + 1) => ((X', r • (θ : Dim 1)) : Chart n))
          (ContinuousLinearMap.inl ℝ (Dim (2 * n + 1)) (Dim 1)) X :=
        hasFDerivAt_prodMk_left X (r • (θ : Dim 1))
      have h := ((hφ.differentiable (by simp)) (X, r • (θ : Dim 1))).hasFDerivAt.comp X hι
      exact h.const_mul (inner ℝ u (θ : Dim 1))
    have hmeas : ∀ X, AEStronglyMeasurable (F X) pi1SphereMeasure := fun X =>
      (by dsimp only [F]; fun_prop : Continuous (F X)).aestronglyMeasurable
    have hcont' : Continuous (F' z.1) := by
      dsimp only [F']
      have : Continuous (fun θ : sphere (0 : Dim 1) 1 => fderiv ℝ φ (z.1, r • (θ : Dim 1))) :=
        hDc.comp (by fun_prop)
      exact (by fun_prop : Continuous (fun θ : sphere (0 : Dim 1) 1 => inner ℝ u (θ : Dim 1))).smul
        (this.clm_comp continuous_const)
    have hmeas' : AEStronglyMeasurable (F' z.1) pi1SphereMeasure := hcont'.aestronglyMeasurable
    have hint : Integrable (F z.1) pi1SphereMeasure :=
      (by dsimp only [F]; fun_prop : Continuous (F z.1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hbound : ∀ᵐ θ ∂pi1SphereMeasure, ∀ X ∈ (Set.univ : Set (Dim (2 * n + 1))),
        ‖F' X θ‖ ≤ C := by
      refine Filter.Eventually.of_forall fun θ X _ => ?_
      dsimp only [F']
      have h1 : ‖inner ℝ u (θ : Dim 1)‖ ≤ 1 := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hu, norm_eq_of_mem_sphere θ]; simp
      calc ‖inner ℝ u (θ : Dim 1) • (fderiv ℝ φ (X, r • (θ : Dim 1))).comp
              (ContinuousLinearMap.inl ℝ (Dim (2 * n + 1)) (Dim 1))‖
          = ‖inner ℝ u (θ : Dim 1)‖ * ‖(fderiv ℝ φ (X, r • (θ : Dim 1))).comp
              (ContinuousLinearMap.inl ℝ (Dim (2 * n + 1)) (Dim 1))‖ := norm_smul _ _
        _ ≤ 1 * (‖fderiv ℝ φ (X, r • (θ : Dim 1))‖ * 1) := by
            refine mul_le_mul h1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
              (norm_nonneg _) zero_le_one
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ..)
              (norm_nonneg _)
        _ ≤ C := by rw [one_mul, mul_one]; exact hC _
    have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := pi1SphereMeasure)
      (s := Set.univ) (F := F) (F' := F') (bound := fun _ => C) (x₀ := z.1)
      Filter.univ_mem (Filter.Eventually.of_forall hmeas) hint hmeas' hbound
      (integrable_const C) (Filter.Eventually.of_forall fun θ X _ => hFd θ X)
    have hF'int : Integrable (F' z.1) pi1SphereMeasure :=
      hcont'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfun : (fun X' : Dim (2 * n + 1) => pi1 φ (X', z.2)) =
        fun X' => (3 / (4 * Real.pi)) * ∫ θ, F X' θ ∂pi1SphereMeasure := by
      funext X'
      simp only [pi1, hy, if_false, F, u, r, smul_eq_mul]
      rfl
    rw [hfun, (hder.const_mul (3 / (4 * Real.pi))).fderiv]
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.integral_apply hF'int]
    simp only [pi1, hy, if_false, smul_eq_mul]
    congr 1

theorem integrable_pi1_integrand {n : ℕ} {f : Chart n → ℝ} (hf : Continuous f) (z : Chart n) :
    Integrable (fun θ : sphere (0 : Dim 1) 1 =>
      inner ℝ (‖z.2‖⁻¹ • z.2) (θ : Dim 1) • f (z.1, ‖z.2‖ • (θ : Dim 1))) pi1SphereMeasure :=
  (by fun_prop : Continuous (fun θ : sphere (0 : Dim 1) 1 =>
      inner ℝ (‖z.2‖⁻¹ • z.2) (θ : Dim 1) • f (z.1, ‖z.2‖ • (θ : Dim 1)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem pi1_add {n : ℕ} {f g : Chart n → ℝ} (hf : Continuous f) (hg : Continuous g) (z : Chart n) :
    pi1 (fun w => f w + g w) z = pi1 f z + pi1 g z := by
  by_cases hz : z.2 = 0
  · simp [pi1, hz]
  · simp only [pi1, hz, if_false, smul_add]
    rw [integral_add (integrable_pi1_integrand hf z) (integrable_pi1_integrand hg z), smul_add]

theorem pi1_finset_sum {n : ℕ} {ι : Type*} (u : Finset ι) {f : ι → Chart n → ℝ}
    (hf : ∀ i, Continuous (f i)) (z : Chart n) :
    pi1 (fun w => ∑ i ∈ u, f i w) z = ∑ i ∈ u, pi1 (f i) z := by
  by_cases hz : z.2 = 0
  · simp [pi1, hz]
  · simp only [pi1, hz, if_false, Finset.smul_sum]
    rw [← Finset.smul_sum, ← MeasureTheory.integral_finsetSum _ (fun i _ => integrable_pi1_integrand (hf i) z)]

theorem lapX_pi1 {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (z : Chart n) : lapX (pi1 φ) z = pi1 (lapX φ) z := by
  have hψ (a : Fin (2 * n + 3)) : ContDiff ℝ ∞ (fun w => fderiv ℝ φ w (axis (Sum.inl a : Coord n))) :=
    smooth_direction hφ _
  have hψc (a : Fin (2 * n + 3)) :
      HasCompactSupport (fun w => fderiv ℝ φ w (axis (Sum.inl a : Coord n))) :=
    hc.fderiv_apply (𝕜 := ℝ) _
  have hax (a : Fin (2 * n + 3)) :
      axis (Sum.inl a : Coord n) = ((EuclideanSpace.basisFun _ ℝ a : Dim (2 * n + 1)), 0) := rfl
  have hterm (a : Fin (2 * n + 3)) :
      fderiv ℝ (fun x => fderiv ℝ (pi1 φ) x (axis (Sum.inl a : Coord n))) z
          (axis (Sum.inl a : Coord n)) =
        pi1 (fun w => fderiv ℝ (fun x => fderiv ℝ φ x (axis (Sum.inl a : Coord n))) w
          (axis (Sum.inl a : Coord n))) z := by
    have h1 : (fun x => fderiv ℝ (pi1 φ) x (axis (Sum.inl a : Coord n))) =
        pi1 (fun w => fderiv ℝ φ w (axis (Sum.inl a : Coord n))) := by
      funext x
      rw [hax a]
      exact fderiv_pi1_X φ hφ hc _ x
    rw [h1, hax a]
    exact fderiv_pi1_X _ (by rw [← hax a]; exact hψ a) (by rw [← hax a]; exact hψc a) _ z
  unfold lapX
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  symm
  exact pi1_finset_sum _ (fun a => (smooth_direction (hψ a) _).continuous) z

theorem laplacian_pi1 {n : ℕ} (φ : Chart n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (z : Chart n) : laplacian (pi1 φ) z = pi1 (laplacian φ) z := by
  have hX : ContDiff ℝ ∞ (lapX φ) :=
    ContDiff.sum fun a _ => smooth_direction (smooth_direction hφ _) _
  have hfun : laplacian φ = fun w => lapX φ w + lapY φ w :=
    funext fun w => laplacian_eq_lapX_add_lapY φ w
  rw [laplacian_eq_lapX_add_lapY, lapX_pi1 φ hφ hc, lapY_pi1 φ hφ, hfun,
    pi1_add hX.continuous (contDiff_lapY hφ).continuous]

/-! ## 10. Self-adjointness of the slice projection against integrable data -/

theorem partialWave_one_pairing {f h : Phys → ℂ} {R : ℝ}
    (hf : StronglyMeasurable f) (hcf : HasCompactSupport f) {Cf : ℝ} (hCf : ∀ x, ‖f x‖ ≤ Cf)
    (hh : StronglyMeasurable h) (hhi : Integrable h)
    (hR : Function.support h ⊆ closedBall (0 : Phys) R) :
    (∫ x, partialWave 1 f x * h x) = ∫ x, f x * partialWave 1 h x := by
  let F : ℕ → Phys → ℂ := fun n => truncateToEnvelope h (fun _ => (n : ℝ))
  have hFm (n : ℕ) : StronglyMeasurable (F n) :=
    (Measurable.ite (measurableSet_le hh.norm.measurable measurable_const)
      hh.measurable measurable_const).stronglyMeasurable
  have hFsupp (n : ℕ) : Function.support (F n) ⊆ closedBall (0 : Phys) R := by
    intro x hx
    apply hR
    by_contra hzero
    apply hx
    have hfx : h x = 0 := Function.notMem_support.mp hzero
    simp [F, truncateToEnvelope, hfx]
  have hFle (n : ℕ) (x : Phys) : ‖F n x‖ ≤ ‖h x‖ := by
    by_cases hx : ‖h x‖ ≤ (n : ℝ)
    · simp [F, truncateToEnvelope, hx]
    · simp [F, truncateToEnvelope, hx, norm_nonneg]
  have hFint (n : ℕ) : Integrable (F n) :=
    hhi.norm.mono' (hFm n).aestronglyMeasurable (Filter.Eventually.of_forall (hFle n))
  have hFc (n : ℕ) : HasCompactSupport (F n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) R) (hFsupp n)
  have hFpoint (x : Phys) : Tendsto (fun n => F n x) atTop (𝓝 (h x)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖h x‖
    apply tendsto_atTop_of_eventually_const
    intro n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    simp [F, truncateToEnvelope, hN.trans hn']
  -- bounded case
  have hP1 (n : ℕ) : (∫ x, partialWave 1 f x * F n x) = ∫ x, f x * partialWave 1 (F n) x :=
    partialWave_one_mul_of_bounded_compact hf (hFm n) hcf (hFc n) hCf
      (fun x => norm_truncateToEnvelope_le (fun _ => Nat.cast_nonneg n) x)
  -- left side converges
  have hPfb (x : Phys) : ‖partialWave 1 f x‖ ≤ partialWaveOneConst * Cf :=
    partialWave_one_norm_le_bound f x (fun θ => hCf _)
  have hPfm : StronglyMeasurable (partialWave 1 f) := stronglyMeasurable_partialWave 1 hf
  have hL : Tendsto (fun n => ∫ x, partialWave 1 f x * F n x) atTop
      (𝓝 (∫ x, partialWave 1 f x * h x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (partialWaveOneConst * Cf) * ‖h x‖) (fun n => (hPfm.mul (hFm n)).aestronglyMeasurable)
      (hhi.norm.const_mul _) (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => (hFpoint x).const_mul _)
    rw [norm_mul]
    exact mul_le_mul (hPfb x) (hFle n x) (norm_nonneg _)
      ((norm_nonneg _).trans (hPfb x))
  -- right side converges
  have hslice : ∀ᵐ x : Phys, Integrable (fun θ : sphere (0 : Phys) 1 =>
      h (‖x‖ • (θ : Phys))) sphMeasure := ae_integrable_sphere_of_integrable hh hhi
  have hFslice : ∀ᵐ x : Phys, ∀ n : ℕ, Integrable (fun θ : sphere (0 : Phys) 1 =>
      F n (‖x‖ • (θ : Phys))) sphMeasure := by
    filter_upwards [hslice] with x hx n
    exact hx.norm.mono' ((hFm n).comp_measurable
      (measurable_subtype_coe.const_smul ‖x‖)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => hFle n _)
  have hsub (n : ℕ) : ∀ᵐ x : Phys,
      partialWave 1 h x - partialWave 1 (F n) x = partialWave 1 (fun y => h y - F n y) x := by
    filter_upwards [hslice, hFslice] with x hx hxF
    exact (partialWave_sub_of_integrable hx (hxF n)).symm
  have hdiffm (n : ℕ) : StronglyMeasurable (fun y => h y - F n y) := hh.sub (hFm n)
  have hdiffi (n : ℕ) : Integrable (fun y => h y - F n y) := hhi.sub (hFint n)
  have hdiffs (n : ℕ) : Function.support (fun y => h y - F n y) ⊆ closedBall (0 : Phys) R := by
    intro x hx
    apply hR
    intro hzero
    apply hx
    have h0 : h x = 0 := hzero
    simp [F, truncateToEnvelope, h0]
  have hl1 : Tendsto (fun n => ∫ x, ‖h x - F n x‖) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Phys))
      (F := fun n x => ‖h x - F n x‖) (f := fun _ => (0 : ℝ)) (fun x => 2 * ‖h x‖)
      (fun n => (hdiffm n).norm.aestronglyMeasurable) (hhi.norm.const_mul 2)
      (fun n => Filter.Eventually.of_forall fun x => by
        rw [norm_norm]
        calc ‖h x - F n x‖ ≤ ‖h x‖ + ‖F n x‖ := norm_sub_le _ _
          _ ≤ ‖h x‖ + ‖h x‖ := by gcongr; exact hFle n x
          _ = 2 * ‖h x‖ := by ring)
      (Filter.Eventually.of_forall fun x => by
        have := ((hFpoint x).const_sub (h x)).norm
        simpa using this)
    simpa using this
  have hPh : Integrable (partialWave 1 h) := (integrable_partialWave_one_and_norm_le hh hhi hR).1
  have hPhm : StronglyMeasurable (partialWave 1 h) := stronglyMeasurable_partialWave 1 hh
  have hfm : AEStronglyMeasurable f := hf.aestronglyMeasurable
  have hbd (n : ℕ) : ‖(∫ x, f x * partialWave 1 (F n) x) - ∫ x, f x * partialWave 1 h x‖ ≤
      Cf * partialWaveOneConst * ∫ x, ‖h x - F n x‖ := by
    have hPF : Integrable (partialWave 1 (F n)) :=
      (integrable_partialWave_one_and_norm_le (hFm n) (hFint n) (hFsupp n)).1
    have hD := integrable_partialWave_one_and_norm_le (hdiffm n) (hdiffi n) (hdiffs n)
    have hi1 : Integrable (fun x => f x * partialWave 1 (F n) x) :=
      hPF.bdd_mul hfm (Filter.Eventually.of_forall hCf)
    have hi2 : Integrable (fun x => f x * partialWave 1 h x) := hPh.bdd_mul hfm (Filter.Eventually.of_forall hCf)
    rw [← integral_sub hi1 hi2]
    have hbound : ∀ᵐ x : Phys, ‖f x * partialWave 1 (F n) x - f x * partialWave 1 h x‖ ≤
        Cf * ‖partialWave 1 (fun y => h y - F n y) x‖ := by
      filter_upwards [hsub n] with x hx
      rw [← mul_sub, norm_mul]
      have : partialWave 1 (F n) x - partialWave 1 h x =
          -partialWave 1 (fun y => h y - F n y) x := by rw [← hx]; ring
      rw [this, norm_neg]
      exact mul_le_mul_of_nonneg_right (hCf x) (norm_nonneg _)
    refine (norm_integral_le_of_norm_le (hD.1.norm.const_mul Cf) hbound).trans ?_
    rw [integral_const_mul]
    calc Cf * ∫ x, ‖partialWave 1 (fun y => h y - F n y) x‖
        ≤ Cf * (partialWaveOneConst * ∫ x, ‖h x - F n x‖) :=
          mul_le_mul_of_nonneg_left hD.2 ((norm_nonneg _).trans (hCf 0))
      _ = _ := by ring
  have hR' : Tendsto (fun n => ∫ x, f x * partialWave 1 (F n) x) atTop
      (𝓝 (∫ x, f x * partialWave 1 h x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hbd ?_
    simpa using hl1.const_mul (Cf * partialWaveOneConst)
  refine tendsto_nhds_unique hL ?_
  simp_rw [hP1]
  exact hR'

/-! ## 11. The pairing on the chart -/

theorem pi1_ofReal {n : ℕ} (φ : Chart n → ℝ) (z : Chart n) :
    pi1 (fun w => (φ w : ℂ)) z = ((pi1 φ z : ℝ) : ℂ) := by
  by_cases hz : z.2 = 0
  · simp [pi1, hz]
  · simp only [pi1, hz, if_false, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    rw [← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp

theorem partialWave_ofReal_slice {n : ℕ} {φ : Chart n → ℝ} (hφ : Continuous φ)
    (X : Dim (2 * n + 1)) (x : Phys) :
    partialWave 1 (fun y : Phys => ((φ (X, y) : ℝ) : ℂ)) x = ((pi1 φ (X, x) : ℝ) : ℂ) := by
  have hint : Integrable (fun θ : sphere (0 : Dim 1) 1 =>
      ((φ ((X, x).1, ‖(X, x).2‖ • (θ : Dim 1)) : ℝ) : ℂ)) pi1SphereMeasure :=
    (by fun_prop : Continuous (fun θ : sphere (0 : Dim 1) 1 =>
      ((φ ((X, x).1, ‖(X, x).2‖ • (θ : Dim 1)) : ℝ) : ℂ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← pi1_ofReal]
  exact (pi1_eq_chartPi1_of_integrable (fun w => (φ w : ℂ)) (X, x) hint).symm

theorem pi1_pairing {d : ℕ} {R : ℝ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφR : ∀ z, R < ‖z‖ → φ z = 0) {h : Chart d → ℂ} (hh : StronglyMeasurable h)
    (hhi : Integrable h) (hR : Function.support h ⊆ closedBall (0 : Chart d) R) :
    (∫ z, pi1 φ z • h z) = ∫ z, φ z • chartPi1 h z := by
  have hPc : Continuous (pi1 φ) := (contDiff_pi1 φ hφ).continuous
  have hPcs : HasCompactSupport (pi1 φ) := pi1_hasCompactSupport hφR
  have hφcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Chart d) R) (by
      intro z hz
      by_contra hout
      exact hz (hφR z (by simpa only [mem_closedBall, dist_zero_right, not_le] using hout)))
  obtain ⟨CP, hCP⟩ := hPc.bounded_above_of_compact_support hPcs
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφcs
  have hPii : Integrable (chartPi1 h) := integrable_chartPi1_of_compact hh hhi hR
  have hint1 : Integrable (fun z => pi1 φ z • h z) :=
    hhi.bdd_smul CP hPc.aestronglyMeasurable (Filter.Eventually.of_forall hCP)
  have hint2 : Integrable (fun z => φ z • chartPi1 h z) :=
    hPii.bdd_smul Cφ hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hCφ)
  rw [MeasureTheory.Measure.volume_eq_prod] at hint1 hint2 hhi ⊢
  rw [integral_prod _ hint1, integral_prod _ hint2]
  refine integral_congr_ae ?_
  filter_upwards [hhi.prod_right_ae] with X hX
  have hfm : StronglyMeasurable (fun y : Phys => ((φ (X, y) : ℝ) : ℂ)) :=
    (by fun_prop : Continuous (fun y : Phys => ((φ (X, y) : ℝ) : ℂ))).stronglyMeasurable
  have hfcs : HasCompactSupport (fun y : Phys => ((φ (X, y) : ℝ) : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) R) ?_
    intro y hy
    by_contra hout
    apply hy
    have hRy : R < ‖y‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hout
    have : φ (X, y) = 0 := hφR _ (lt_of_lt_of_le hRy (by
      rw [Prod.norm_def]; exact le_max_right _ _))
    simp [this]
  have hhm : StronglyMeasurable (fun y : Phys => h (X, y)) :=
    hh.comp_measurable (measurable_const.prodMk measurable_id)
  have hhs : Function.support (fun y : Phys => h (X, y)) ⊆ closedBall (0 : Phys) R := by
    intro y hy
    have hz := hR hy
    rw [mem_closedBall, dist_zero_right, Prod.norm_def] at hz
    exact mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hz)
  have key := partialWave_one_pairing hfm hfcs (Cf := Cφ) (fun y => by
      simpa using hCφ (X, y)) hhm hX hhs
  simp_rw [partialWave_ofReal_slice hφ.continuous X] at key
  simp only [Complex.real_smul]
  exact key

/-! ## 12. Helper facts for the transfer -/

theorem chartPi1_radial_smul {d : ℕ} {q : Chart d → ℝ} {f : Chart d → ℂ} (z : Chart d)
    (hq : ∀ θ : sphere (0 : Dim 1) 1, q (z.1, ‖z.2‖ • (θ : Dim 1)) = q z) :
    chartPi1 (fun w => q w • f w) z = q z • chartPi1 f z := by
  unfold chartPi1 partialWave angCoeff
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (q z) (Yk ⟨1, i⟩ (‖z.2‖⁻¹ • z.2))]
  congr 1
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [hq θ, smul_comm (q z) (Yk ⟨1, i⟩ (θ : Phys))]

theorem chartPi1_physicalPotential {d : ℕ} (Z ζ : ℝ) (f : Chart d → ℂ) (z : Chart d) :
    chartPi1 (fun w => (Z * pole (2 * d + 1) w.1 + ζ * pole 1 w.2) • f w) z =
      (Z * pole (2 * d + 1) z.1 + ζ * pole 1 z.2) • chartPi1 f z := by
  apply chartPi1_radial_smul
  intro θ
  have hs : 0 ≤ ‖z.2‖ := norm_nonneg _
  have hn : ‖(‖z.2‖ • (θ : Dim 1) : Dim 1)‖ = ‖z.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs, norm_eq_of_mem_sphere θ, mul_one]
  simp [pole, hn]

theorem chartPi1_congr_ae {d : ℕ} {f f' : Chart d → ℂ} (h : f =ᵐ[volume] f') :
    chartPi1 f =ᵐ[volume] chartPi1 f' := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  let W : Set (Chart d × sphere (0 : Dim 1) 1) :=
    {p | (p.1.1, ‖p.1.2‖ • (p.2 : Dim 1)) ∈ N}
  have hWm : MeasurableSet W := by
    refine hNm.preimage ?_
    exact (measurable_fst.comp measurable_fst).prodMk
      ((measurable_norm.comp (measurable_snd.comp measurable_fst)).smul
        (measurable_subtype_coe.comp measurable_snd))
  let T : Set (Chart d) := {z | pi1SphereMeasure (Prod.mk z ⁻¹' W : Set (sphere (0 : Dim 1) 1)) ≠ 0}
  have hTm : MeasurableSet T :=
    (measurable_measure_prodMk_left (ν := pi1SphereMeasure) hWm)
      (measurableSet_singleton (0 : ENNReal)).compl
  have hT0 : volume T = 0 := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    refine (Measure.measure_prod_null hTm).2 ?_
    have hN0' : volume N = 0 := hN0
    rw [MeasureTheory.Measure.volume_eq_prod] at hN0'
    have hX := (Measure.measure_prod_null hNm).1 hN0'
    filter_upwards [hX] with X hX0
    have hae : ∀ᵐ y : Phys, (X, y) ∉ N := measure_eq_zero_iff_ae_notMem.1 hX0
    have h2 : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ θ : sphere (0 : Phys) 1 ∂sphMeasure,
        (X, r • (θ : Phys)) ∉ N := ae_sphere_of_ae hae
    have h3 : ∀ᵐ y : Phys, ∀ᵐ θ : sphere (0 : Phys) 1 ∂sphMeasure, (X, ‖y‖ • (θ : Phys)) ∉ N := ae_of_ae_radius h2
    refine measure_eq_zero_iff_ae_notMem.2 (h3.mono fun y hy hyT => ?_)
    apply hyT
    exact measure_eq_zero_iff_ae_notMem.2 (hy.mono fun θ hθ hθW => hθ hθW)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT0] with z hz
  have hz' : pi1SphereMeasure (Prod.mk z ⁻¹' W : Set (sphere (0 : Dim 1) 1)) = 0 := by
    by_contra hne
    exact hz hne
  have hθ : ∀ᵐ θ : sphere (0 : Dim 1) 1 ∂pi1SphereMeasure, f (z.1, ‖z.2‖ • (θ : Dim 1)) = f' (z.1, ‖z.2‖ • (θ : Dim 1)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz'] with θ hθ
    by_contra hne
    exact hθ (hNsub hne)
  unfold chartPi1 partialWave angCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine integral_congr_ae (hθ.mono fun θ hθ => ?_)
  simp only [hθ]

theorem exists_radius_of_tsupport {d : ℕ} {L : ℝ} (hL : 0 < L) {φ : Chart d → ℝ}
    (hφs : tsupport φ ⊆ ball (0 : Chart d) L) :
    ∃ R, 0 < R ∧ R < L ∧ ∀ z, R < ‖z‖ → φ z = 0 := by
  obtain ⟨R, ⟨hR0, hRL⟩, hsub⟩ := exists_pos_lt_subset_ball hL (isClosed_tsupport φ) hφs
  refine ⟨R, hR0, hRL, fun z hz => ?_⟩
  by_contra hne
  have : z ∈ tsupport φ := subset_tsupport _ (Function.mem_support.2 hne)
  have := hsub this
  rw [mem_ball, dist_zero_right] at this
  linarith

theorem laplacian_eq_zero_of_outside {d : ℕ} {R : ℝ} {φ : Chart d → ℝ}
    (hφR : ∀ z, R < ‖z‖ → φ z = 0) (z : Chart d) (hz : R < ‖z‖) : laplacian φ z = 0 := by
  have hU : IsOpen {w : Chart d | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have h1 : ∀ w : Chart d, R < ‖w‖ → fderiv ℝ φ w = 0 := fun w hw => by
    have : φ =ᶠ[𝓝 w] (fun _ => 0) :=
      Filter.eventually_of_mem (hU.mem_nhds hw) fun x hx => hφR x hx
    rw [this.fderiv_eq]; simp
  unfold laplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (fun x => fderiv ℝ φ x (axis i)) =ᶠ[𝓝 z] (fun _ => 0) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun x hx => by simp [h1 x hx]
  rw [this.fderiv_eq]; simp

theorem contDiff_laplacian {d : ℕ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (laplacian φ) := by
  unfold laplacian
  exact ContDiff.sum fun i _ => smooth_direction (smooth_direction hφ _) _

theorem integrableOn_pole_fst (d : ℕ) (R : ℝ) :
    IntegrableOn (fun w : Chart d => pole (2 * d + 1) w.1) (closedBall (0 : Chart d) R) := by
  have hsub : closedBall (0 : Chart d) R ⊆
      ball (0 : Dim (2 * d + 1)) (R + 1) ×ˢ ball (0 : Dim 1) (R + 1) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right, Prod.norm_def] at hw
    refine ⟨?_, ?_⟩ <;> simp only [mem_ball, dist_zero_right] <;>
      linarith [le_max_left ‖w.1‖ ‖w.2‖, le_max_right ‖w.1‖ ‖w.2‖]
  refine IntegrableOn.mono_set ?_ hsub
  unfold IntegrableOn
  rw [MeasureTheory.Measure.volume_eq_prod, ← Measure.prod_restrict]
  have h1 : Integrable (pole (2 * d + 1)) (volume.restrict (ball (0 : Dim (2 * d + 1)) (R + 1))) :=
    pole_integrableOn (2 * d + 1) 0 (R + 1)
  have h2 : Integrable (fun _ : Dim 1 => (1 : ℝ)) (volume.restrict (ball (0 : Dim 1) (R + 1))) :=
    integrableOn_const (by simp [measure_ball_lt_top.ne])
  simpa using Integrable.mul_prod h1 h2

theorem integrableOn_pole_snd (d : ℕ) (R : ℝ) :
    IntegrableOn (fun w : Chart d => pole 1 w.2) (closedBall (0 : Chart d) R) := by
  have hsub : closedBall (0 : Chart d) R ⊆
      ball (0 : Dim (2 * d + 1)) (R + 1) ×ˢ ball (0 : Dim 1) (R + 1) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right, Prod.norm_def] at hw
    refine ⟨?_, ?_⟩ <;> simp only [mem_ball, dist_zero_right] <;>
      linarith [le_max_left ‖w.1‖ ‖w.2‖, le_max_right ‖w.1‖ ‖w.2‖]
  refine IntegrableOn.mono_set ?_ hsub
  unfold IntegrableOn
  rw [MeasureTheory.Measure.volume_eq_prod, ← Measure.prod_restrict]
  have h1 : Integrable (pole 1) (volume.restrict (ball (0 : Dim 1) (R + 1))) :=
    pole_integrableOn 1 0 (R + 1)
  have h2 : Integrable (fun _ : Dim (2 * d + 1) => (1 : ℝ))
      (volume.restrict (ball (0 : Dim (2 * d + 1)) (R + 1))) :=
    integrableOn_const (by simp [measure_ball_lt_top.ne])
  simpa using Integrable.mul_prod h2 h1

theorem integrable_physicalPotential_smul {d : ℕ} (Z ζ R C : ℝ) {A : Chart d → ℂ}
    (hA : StronglyMeasurable A) (hC : ∀ w, ‖A w‖ ≤ C)
    (hs : Function.support A ⊆ closedBall (0 : Chart d) R) :
    Integrable (fun w => (Z * pole (2 * d + 1) w.1 + ζ * pole 1 w.2) • A w) := by
  have hpm : Measurable (fun w : Chart d => Z * pole (2 * d + 1) w.1 + ζ * pole 1 w.2) := by
    simp only [pole]
    fun_prop
  have hb : Integrable ((closedBall (0 : Chart d) R).indicator
      (fun w => C * (|Z| * pole (2 * d + 1) w.1 + |ζ| * pole 1 w.2))) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (((integrableOn_pole_fst d R).const_mul |Z|).add
      ((integrableOn_pole_snd d R).const_mul |ζ|)).const_mul C
  refine hb.mono' (hpm.stronglyMeasurable.smul hA).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ closedBall (0 : Chart d) R
  · rw [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
    have hX := pole_nonneg (2 * d + 1) w.1
    have hY := pole_nonneg 1 w.2
    have h1 : |Z * pole (2 * d + 1) w.1 + ζ * pole 1 w.2| ≤
        |Z| * pole (2 * d + 1) w.1 + |ζ| * pole 1 w.2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hX, abs_of_nonneg hY]
    calc _ ≤ (|Z| * pole (2 * d + 1) w.1 + |ζ| * pole 1 w.2) * C :=
          mul_le_mul h1 (hC w) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have : A w = 0 := by
      by_contra hne
      exact hw (hs (Function.mem_support.2 hne))
    simp [this, indicator_of_notMem hw]

theorem integrable_smul_of_hasCompactSupport {d : ℕ} {P : Chart d → ℝ} (hP : Continuous P)
    (hPc : HasCompactSupport P) {h : Chart d → ℂ} (hhi : Integrable h) :
    Integrable (fun z => P z • h z) := by
  obtain ⟨C, hC⟩ := hP.bounded_above_of_compact_support hPc
  exact hhi.bdd_smul C hP.aestronglyMeasurable (Filter.Eventually.of_forall hC)

theorem integrable_smul_chartPi1 {d : ℕ} {R : ℝ} {φ : Chart d → ℝ} (hφ : Continuous φ)
    (hφR : ∀ z, R < ‖z‖ → φ z = 0) {h : Chart d → ℂ} (hh : StronglyMeasurable h)
    (hhi : Integrable h) (hR : Function.support h ⊆ closedBall (0 : Chart d) R) :
    Integrable (fun z => φ z • chartPi1 h z) := by
  have hφcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Chart d) R) (by
      intro z hz
      by_contra hout
      exact hz (hφR z (by simpa only [mem_closedBall, dist_zero_right, not_le] using hout)))
  exact integrable_smul_of_hasCompactSupport hφ hφcs (integrable_chartPi1_of_compact hh hhi hR)

theorem tsupport_pi1_subset {d : ℕ} {R : ℝ} {φ : Chart d → ℝ}
    (hφR : ∀ z, R < ‖z‖ → φ z = 0) : tsupport (pi1 φ) ⊆ closedBall (0 : Chart d) R := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  by_contra hout
  exact hz (pi1_eq_zero_of_outside_closedBall hφR
    (by simpa only [mem_closedBall, dist_zero_right, not_le] using hout))

/-- **KN3L-L1d.** `Π₁` transfers weak Poisson equations on the chart ball. -/
theorem pi1_weakPoisson : theoremJ_pi1_weakPoisson_statement := by
  intro d Z ζ L a g hL ha hg heq φ hφ hφc hφs
  obtain ⟨R, hR0, hRL, hφR⟩ := exists_radius_of_tsupport hL hφs
  have hcbΩ : closedBall (0 : Chart d) R ⊆ ball 0 L := closedBall_subset_ball hRL
  have hcb : IsCompact (closedBall (0 : Chart d) R) := isCompact_closedBall _ _
  -- measurable representative of `g`
  have hgm : AEStronglyMeasurable g (volume.restrict (ball (0 : Chart d) L)) :=
    hg.aestronglyMeasurable
  let g' : Chart d → ℂ := hgm.mk g
  have hg'm : StronglyMeasurable g' := hgm.stronglyMeasurable_mk
  have hgg' : g =ᵐ[volume.restrict (ball (0 : Chart d) L)] g' := hgm.ae_eq_mk
  have hgg'' : ∀ᵐ z ∂(volume : Measure (Chart d)), z ∈ ball (0 : Chart d) L → g z = g' z :=
    (ae_restrict_iff' measurableSet_ball).1 hgg'
  -- cut-offs
  classical
  let A : Chart d → ℂ := (closedBall (0 : Chart d) R).indicator a
  let G' : Chart d → ℂ := (closedBall (0 : Chart d) R).indicator g'
  let G0 : Chart d → ℂ := (closedBall (0 : Chart d) R).indicator g
  let V : Chart d → ℝ := fun w => Z * pole (2 * d + 1) w.1 + ζ * pole 1 w.2
  have haR : ContinuousOn a (closedBall (0 : Chart d) R) := ha.mono hcbΩ
  have hAm : StronglyMeasurable A := by
    have : Measurable A := by
      have h1 := ContinuousOn.measurable_piecewise (s := closedBall (0 : Chart d) R)
        (g := (0 : Chart d → ℂ)) haR continuousOn_const measurableSet_closedBall
      rwa [Set.piecewise_eq_indicator] at h1
    exact this.stronglyMeasurable
  obtain ⟨C, hC⟩ := hcb.exists_bound_of_continuousOn haR
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self hR0.le))
  have hAb : ∀ w, ‖A w‖ ≤ C := fun w => by
    by_cases hw : w ∈ closedBall (0 : Chart d) R
    · simpa [A, indicator_of_mem hw] using hC w hw
    · simp [A, indicator_of_notMem hw, hC0]
  have hAs : Function.support A ⊆ closedBall (0 : Chart d) R := support_indicator_subset
  have hAi : Integrable A := by
    have hb : Integrable ((closedBall (0 : Chart d) R).indicator (fun _ => C)) := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const (by simp [measure_closedBall_lt_top.ne])
    refine hb.mono' hAm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ closedBall (0 : Chart d) R
    · rw [indicator_of_mem hw]; exact hAb w
    · have : A w = 0 := indicator_of_notMem hw _
      simp [this, indicator_of_notMem hw]
  have hG'm : StronglyMeasurable G' := hg'm.indicator measurableSet_closedBall
  have hG's : Function.support G' ⊆ closedBall (0 : Chart d) R := support_indicator_subset
  have hG'i : Integrable G' := by
    have h1 : IntegrableOn g (closedBall (0 : Chart d) R) :=
      hg.integrableOn_compact_subset hcbΩ hcb
    have h2 : IntegrableOn g' (closedBall (0 : Chart d) R) :=
      h1.congr_fun_ae (ae_restrict_of_ae_restrict_of_subset hcbΩ hgg')
    exact (integrable_indicator_iff measurableSet_closedBall).2 h2
  have hVAm : StronglyMeasurable (fun w => V w • A w) := by
    have hpm : Measurable V := by
      simp only [V, pole]
      fun_prop
    exact hpm.stronglyMeasurable.smul hAm
  have hVAs : Function.support (fun w => V w • A w) ⊆ closedBall (0 : Chart d) R := by
    intro w hw
    apply hAs
    intro h0
    exact hw (by simp [h0])
  have hVAi : Integrable (fun w => V w • A w) :=
    integrable_physicalPotential_smul Z ζ R C hAm hAb hAs
  -- the test functions
  have hφcont : Continuous φ := hφ.continuous
  have hψ : ContDiff ℝ ∞ (laplacian φ) := contDiff_laplacian hφ
  have hψR : ∀ z, R < ‖z‖ → laplacian φ z = 0 := fun z hz => laplacian_eq_zero_of_outside hφR z hz
  have hPφ : ContDiff ℝ ∞ (pi1 φ) := contDiff_pi1 φ hφ
  have hPφR : ∀ z, R < ‖z‖ → pi1 φ z = 0 := fun z hz => pi1_eq_zero_of_outside_closedBall hφR hz
  have hPφcs : HasCompactSupport (pi1 φ) := pi1_hasCompactSupport hφR
  have hPφts : tsupport (pi1 φ) ⊆ ball (0 : Chart d) L :=
    (tsupport_pi1_subset hφR).trans hcbΩ
  have hLPR : ∀ z, R < ‖z‖ → laplacian (pi1 φ) z = 0 := fun z hz =>
    laplacian_eq_zero_of_outside hPφR z hz
  have houtΩ : ∀ z : Chart d, z ∉ ball (0 : Chart d) L → R < ‖z‖ := fun z hz => by
    rw [mem_ball, dist_zero_right, not_lt] at hz
    linarith
  have hEqA : EqOn a A (closedBall (0 : Chart d) R) := fun z hz => (indicator_of_mem hz a).symm
  -- left side
  have hLHS : (∫ z in ball (0 : Chart d) L, laplacian φ z • chartPi1 a z) =
      ∫ z, pi1 (laplacian φ) z • A z := by
    rw [pi1_pairing hψ hψR hAm hAi hAs,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hψR z (houtΩ z hz)])]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ closedBall (0 : Chart d) R
    · simp only [chartPi1_congr_of_eqOn_closedBall hEqA hz]
    · have : R < ‖z‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hz
      simp [hψR z this]
  have hMid : (∫ z, pi1 (laplacian φ) z • A z) =
      ∫ z in ball (0 : Chart d) L, laplacian (pi1 φ) z • a z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      simp [hLPR z (houtΩ z hz)])]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [← laplacian_pi1 φ hφ hφc z]
    by_cases hz : z ∈ closedBall (0 : Chart d) R
    · simp [A, indicator_of_mem hz]
    · have : R < ‖z‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hz
      simp [hLPR z this, pi1_eq_zero_of_outside_closedBall hφR this, laplacian_pi1 φ hφ hφc z]
  have heq' := heq (pi1 φ) hPφ hPφcs hPφts
  -- source side, in terms of the cut-offs
  have hsrc : (∫ z in ball (0 : Chart d) L, pi1 φ z • physicalSource Z ζ a g 0 z) =
      (∫ z, pi1 φ z • (V z • A z)) + ∫ z, pi1 φ z • G' z := by
    have hI1 : Integrable (fun z => pi1 φ z • (V z • A z)) :=
      integrable_smul_of_hasCompactSupport hPφ.continuous hPφcs hVAi
    have hI2 : Integrable (fun z => pi1 φ z • G' z) :=
      integrable_smul_of_hasCompactSupport hPφ.continuous hPφcs hG'i
    have hset := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := ball (0 : Chart d) L)
      (f := fun z => pi1 φ z • (V z • A z) + pi1 φ z • G' z) (fun z hz => by
        simp [hPφR z (houtΩ z hz)])
    rw [← integral_add hI1 hI2, ← hset]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hgg'', ae_restrict_mem measurableSet_ball] with z hz hzΩ
    by_cases hzc : z ∈ closedBall (0 : Chart d) R
    · simp [physicalSource, V, A, G', indicator_of_mem hzc, hz hzΩ, smul_add]
    · have : R < ‖z‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hzc
      simp [hPφR z this]
  have hpair1 : (∫ z, pi1 φ z • (V z • A z)) = ∫ z, φ z • (V z • chartPi1 A z) := by
    rw [pi1_pairing hφ hφR hVAm hVAi hVAs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [V]
    rw [chartPi1_physicalPotential Z ζ A z]
  have hpair2 : (∫ z, pi1 φ z • G' z) = ∫ z, φ z • chartPi1 G' z :=
    pi1_pairing hφ hφR hG'm hG'i hG's
  -- target side
  have hJ1 : Integrable (fun z => φ z • (V z • chartPi1 A z)) := by
    have := integrable_smul_chartPi1 hφcont hφR hVAm hVAi hVAs
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [V]
    rw [chartPi1_physicalPotential Z ζ A z]
  have hJ2 : Integrable (fun z => φ z • chartPi1 G' z) :=
    integrable_smul_chartPi1 hφcont hφR hG'm hG'i hG's
  have hG0G' : G0 =ᵐ[volume] G' := by
    filter_upwards [hgg''] with z hz
    by_cases hzc : z ∈ closedBall (0 : Chart d) R
    · simp [G0, G', indicator_of_mem hzc, hz (hcbΩ hzc)]
    · simp [G0, G', indicator_of_notMem hzc]
  have hPiG := chartPi1_congr_ae hG0G'
  have htarget : (∫ z in ball (0 : Chart d) L,
        φ z • physicalSource Z ζ (chartPi1 a) (chartPi1 g) 0 z) =
      (∫ z, φ z • (V z • chartPi1 A z)) + ∫ z, φ z • chartPi1 G' z := by
    have hset := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      (s := ball (0 : Chart d) L)
      (f := fun z => φ z • (V z • chartPi1 A z) + φ z • chartPi1 G' z) (fun z hz => by
        simp [hφR z (houtΩ z hz)])
    rw [← integral_add hJ1 hJ2, ← hset]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hPiG] with z hz
    by_cases hzc : z ∈ closedBall (0 : Chart d) R
    · have h1 : chartPi1 a z = chartPi1 A z := chartPi1_congr_of_eqOn_closedBall hEqA hzc
      have h2 : chartPi1 g z = chartPi1 G0 z :=
        chartPi1_congr_of_eqOn_closedBall (fun w hw => (indicator_of_mem hw g).symm) hzc
      simp [physicalSource, V, h1, h2, hz, smul_add]
    · have : R < ‖z‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hzc
      simp [hφR z this]
  rw [hLHS, hMid, heq', hsrc, hpair1, hpair2, htarget]

end ThermalCrystals.Ground

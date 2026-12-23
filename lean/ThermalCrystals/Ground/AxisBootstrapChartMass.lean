module

public import ThermalCrystals.Ground.AxisBootstrapPoleMass

/-! # Local source mass on the joint tag-spectator chart -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The lifted tag space and three-dimensional spectator space. -/
abbrev Chart (d : ℕ) := Dim (2*d+1) × Dim 1
/-- The total Euclidean dimension of the chart. -/
def dimension (d : ℕ) := 2*d+6
/-- The Euclidean radius in the joint coordinates. -/
def radius {d : ℕ} (z : Chart d) := Real.sqrt (‖z.1‖^2+‖z.2‖^2)
/-- The sum of the two inverse-distance potentials. -/
def poles {d : ℕ} (z : Chart d) := pole (2*d+1) z.1 + pole 1 z.2

/-- The volume of the product of the two unit balls. -/
def volumeConstant (d : ℕ) := unitVolume (2*d+1)*unitVolume 1
/-- The constant in the translated-ball estimate for the two pole integrals. -/
def chartPoleConstant (d : ℕ) := poleConstant (2*d+1)*unitVolume 1 +
  unitVolume (2*d+1)*poleConstant 1

theorem poles_nonneg {d : ℕ} (z : Chart d) : 0≤poles z :=
  add_nonneg (pole_nonneg ..) (pole_nonneg ..)

private theorem local_fst {k m : ℕ} (w : Dim k × Dim m) (r : ℝ) :
    IntegrableOn (fun z : Dim k × Dim m => pole k z.1) (ball w r) := by
  rw [← ball_prod_same,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hb : IntegrableOn (fun _ : Dim m => (1:ℝ)) (ball w.2 r) :=
    integrableOn_const measure_ball_lt_top.ne
  simpa only [mul_one] using (pole_integrableOn k w.1 r).mul_prod hb

private theorem local_snd {k m : ℕ} (w : Dim k × Dim m) (r : ℝ) :
    IntegrableOn (fun z : Dim k × Dim m => pole m z.2) (ball w r) := by
  rw [← ball_prod_same,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hb : IntegrableOn (fun _ : Dim k => (1:ℝ)) (ball w.1 r) :=
    integrableOn_const measure_ball_lt_top.ne
  simpa only [one_mul] using hb.mul_prod (pole_integrableOn m w.2 r)

theorem poles_integrableOn {d : ℕ} (w : Chart d) (r : ℝ) :
    IntegrableOn poles (ball w r) := (local_fst w r).add (local_snd w r)

theorem chart_volume {d : ℕ} (w : Chart d) {r : ℝ} (hr : 0<r) :
    volume.real (ball w r) = volumeConstant d * r^(dimension d) := by
  rw [← ball_prod_same,Measure.volume_eq_prod,show (volume.prod volume).real (ball w.1 r ×ˢ ball w.2 r) =
      volume.real (ball w.1 r)*volume.real (ball w.2 r) from by
        simp only [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul],
    unitVolume_scale _ _ hr,unitVolume_scale _ _ hr]
  unfold volumeConstant dimension
  ring

private theorem mass_fst {k m : ℕ} (w : Dim k × Dim m) {r : ℝ} (hr : 0<r) :
    (∫ z in ball w r, pole k z.1) ≤ poleConstant k * unitVolume m * r^(k+m+3) := by
  have eqn := setIntegral_prod_mul (μ := volume) (ν := volume) (pole k)
    (fun _ : Dim m => (1:ℝ)) (ball w.1 r) (ball w.2 r)
  simp only [mul_one,setIntegral_const,smul_eq_mul,ball_prod_same] at eqn
  rw [Measure.volume_eq_prod,eqn,unitVolume_scale _ _ hr]
  have hu : 0≤unitVolume m := measureReal_nonneg
  convert mul_le_mul_of_nonneg_right (translated_pole_mass k w.1 hr)
    (show 0≤r^(m+2)*unitVolume m by positivity) using 1
  ring

private theorem mass_snd {k m : ℕ} (w : Dim k × Dim m) {r : ℝ} (hr : 0<r) :
    (∫ z in ball w r, pole m z.2) ≤ unitVolume k * poleConstant m * r^(k+m+3) := by
  have eqn := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun _ : Dim k => (1:ℝ)) (pole m) (ball w.1 r) (ball w.2 r)
  simp only [one_mul,setIntegral_const,smul_eq_mul,mul_one,ball_prod_same] at eqn
  rw [Measure.volume_eq_prod,eqn,unitVolume_scale _ _ hr]
  have hu : 0≤unitVolume k := measureReal_nonneg
  convert mul_le_mul_of_nonneg_left (translated_pole_mass m w.2 hr)
    (show 0≤r^(k+2)*unitVolume k by positivity) using 1
  ring

/-- The pole integral over a translated ball is bounded by a constant times its radius to the
dimension minus one. -/
theorem chart_pole_mass {d : ℕ} (w : Chart d) {r : ℝ} (hr : 0<r) :
    (∫ z in ball w r, poles z) ≤ chartPoleConstant d * r^(2*d+5) := by
  rw [show (fun z : Chart d => poles z) =
    fun z => pole (2*d+1) z.1 + pole 1 z.2 from rfl,integral_add (local_fst w r) (local_snd w r)]
  convert add_le_add (mass_fst w hr) (mass_snd w hr) using 1
  unfold chartPoleConstant
  ring

/-- The smooth source and both Coulomb poles have different scale exponents.
The centre need not coincide with either pole. -/
theorem source_mass {E : Type*} [NormedAddCommGroup E] {d : ℕ} (w : Chart d) {r A B : ℝ} (hr : 0<r) (hA : 0≤A)
    {f : Chart d → E} (hf : AEStronglyMeasurable f (volume.restrict (ball w r)))
    (hbound : ∀ᵐ z ∂volume.restrict (ball w r), ‖f z‖ ≤ A*poles z+B) :
    IntegrableOn f (ball w r) ∧
      (∫ z in ball w r, ‖f z‖) ≤ A*chartPoleConstant d*r^(2*d+5) +
        B*volumeConstant d*r^(dimension d) := by
  have hb : IntegrableOn (fun _ : Chart d => B) (ball w r) := integrableOn_const measure_ball_lt_top.ne
  have hi := ((poles_integrableOn w r).const_mul A).add hb
  have hf' := hi.mono' hf hbound
  refine ⟨hf',?_⟩
  calc (∫ z in ball w r, ‖f z‖) ≤ ∫ z in ball w r, A*poles z+B :=
        integral_mono_ae hf'.norm hi hbound
       _ = A*(∫ z in ball w r, poles z) + B*volume.real (ball w r) := by
         rw [integral_add ((poles_integrableOn w r).const_mul A) hb,
           integral_const_mul,setIntegral_const,smul_eq_mul,mul_comm B]
       _ ≤ _ := by rw [chart_volume w hr]; nlinarith [mul_le_mul_of_nonneg_left (chart_pole_mass w hr) hA]

theorem radius_nonneg {d : ℕ} (z : Chart d) : 0≤radius z := Real.sqrt_nonneg _

theorem radius_le_of_mem_ball {d : ℕ} {w z : Chart d} {t R : ℝ} (hw : ‖w‖≤R)
    (ht : t≤R) (hz : z∈ball w t) : radius z ≤ 4*R := by
  have hdist : ‖z-w‖<t := by simpa only [mem_ball,dist_eq_norm] using hz
  have hnorm : ‖z‖≤2*R := by linarith [norm_le_norm_sub_add z w]
  have hX : ‖z.1‖≤2*R := (norm_fst_le z).trans hnorm
  have hY : ‖z.2‖≤2*R := (norm_snd_le z).trans hnorm
  have hR : 0≤R := (norm_nonneg _).trans hw
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_self_le_mul_self (norm_nonneg z.1) hX,
    mul_self_le_mul_self (norm_nonneg z.2) hY]

/-- In the two-scale estimate, R controls the size of the coefficients and t the integration
ball. In particular the singular term of order h costs exactly one power of t. -/
theorem weighted_source_mass {E : Type*} [NormedAddCommGroup E] {d : ℕ} {w : Chart d}
    {t R q p h a b c : ℝ} (ht : 0<t) (htR : t≤R) (hw : ‖w‖≤R)
    (hq : 0≤q) (hp : 0≤p) (hh : 0≤h) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    {f : Chart d → E} (hf : AEStronglyMeasurable f (volume.restrict (ball w t)))
    (hsource : ∀ᵐ z ∂volume.restrict (ball w t),
      ‖f z‖ ≤ a*radius z^q*poles z + b*radius z^p + c*radius z^h*poles z) :
    IntegrableOn f (ball w t) ∧
      (∫ z in ball w t, ‖f z‖) ≤
        (a*(4*R)^q+c*(4*R)^h)*chartPoleConstant d*t^(2*d+5) +
        (b*(4*R)^p)*volumeConstant d*t^(dimension d) := by
  have hR : 0≤R := (norm_nonneg w).trans hw
  apply source_mass w ht (by positivity) hf
  filter_upwards [ae_restrict_mem measurableSet_ball,hsource] with z hz hbound
  have hm (e : ℝ) (he : 0≤e) := Real.rpow_le_rpow (radius_nonneg z)
    (radius_le_of_mem_ball hw htR hz) he
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm q hq) ha) (poles_nonneg z)
  have h₂ := mul_le_mul_of_nonneg_left (hm p hp) hb
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm h hh) hc) (poles_nonneg z)
  linarith [add_le_add (add_le_add h₁ h₂) h₃, add_mul (a*(4*R)^q) (c*(4*R)^h) (poles z)]

end ThermalCrystals.Ground.AxisBootstrap

module

public import ThermalCrystals.Ground.AxisRescalingWeakChart
public import ThermalCrystals.Ground.AxisBootstrapSource

/-! A.e. source smallness on every fixed ball of the expanding chart. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.AxisBootstrap

private theorem ae_positive_dilate_ball {d : ℕ} {P : Chart d → Prop}
    {r R t : ℝ} (ht : 0 < t) (hfit : t*R ≤ r)
    (h : ∀ᵐ x ∂volume.restrict (ball 0 r), P x) :
    ∀ᵐ z ∂volume.restrict (ball 0 R), P (t • z) := by
  let : (volume : Measure (Chart d)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hwhole : ∀ᵐ x : Chart d, x ∈ ball (0 : Chart d) r → P x :=
    (ae_restrict_iff' measurableSet_ball).mp h
  have hpre := (Measure.quasiMeasurePreserving_smul (volume : Measure (Chart d)) ht.ne').ae hwhole
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hpre] with z hz hzR
  apply hz
  rw [mem_ball_zero_iff] at hzR ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  exact (mul_lt_mul_of_pos_left hzR ht).trans_le hfit

private theorem radius_positive_dilate {d : ℕ} (z : Chart d) {t : ℝ} (ht : 0 < t) :
    radius (t • z) = t*radius z := by
  simp only [radius, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg ht.le]
  rw [show (t*‖z.1‖)^2+(t*‖z.2‖)^2 = t^2*(‖z.1‖^2+‖z.2‖^2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

set_option maxHeartbeats 1000000 in
/-- The little-o regular source and weighted-pole O remainder become arbitrarily small on every
fixed ball, provided the normalized profiles are bounded there and the denominator is no smaller
than t^b. Haar dilation transports the almost-everywhere source bounds. -/
theorem eventually_rescaled_two_pole_source_small {ι : Type*} {l : Filter ι}
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u g W : Chart d → E} {Z ζ b R : ℝ} (hb : 2 ≤ b) (hR : 0 < R)
    {t c : ι → ℝ} (ht : Tendsto t l (𝓝[>] 0))
    (hnorm : ∀ᶠ i in l, (t i)^b ≤ c i)
    {M : ℝ}
    (hu : ∀ᶠ i in l, ∀ z ∈ ball (0 : Chart d) R, ‖(c i)⁻¹ • u (t i•z)‖ ≤ M)
    (hg : ∀ δ > (0:ℝ), ∃ r > (0:ℝ),
      ∀ᵐ z ∂volume.restrict (ball 0 r), ‖g z‖ ≤ δ*radius z^(b-2))
    {C : ℝ} (hC : 0 ≤ C)
    (hW : ∃ r > (0:ℝ), ∀ᵐ z ∂volume.restrict (ball 0 r), ‖W z‖ ≤ C*radius z^b*poles z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᵐ z ∂volume.restrict (ball 0 R),
      ‖combinedSource (t i*Z) (t i*ζ) (fun x => (c i)⁻¹ • u (t i•x))
        (fun x => ((t i)^2*(c i)⁻¹) • g (t i•x))
        (fun x => ((t i)^2*(c i)⁻¹) • W (t i•x)) z‖ ≤ ε*(1+poles z) := by
  let B := 4*R
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := (ε/2)/B^(b-2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨rg, hrg, hgg⟩ := hg δ hδ
  obtain ⟨rW, hrW, hWW⟩ := hW
  let K := (|Z|+|ζ|)*M + C*B^b
  have ht0 : Tendsto t l (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have htpos : ∀ᶠ i in l, 0 < t i := ht.eventually self_mem_nhdsWithin
  have hsR : Tendsto (fun i => t i*R) l (𝓝 0) := by simpa using ht0.mul_const R
  have hsK : Tendsto (fun i => t i*K) l (𝓝 0) := by simpa using ht0.mul_const K
  filter_upwards [htpos, hnorm, hu, hsR.eventually_lt_const hrg, hsR.eventually_lt_const hrW,
    hsK.eventually_lt_const (half_pos hε)] with i hi hci hui hirg hirW hiK
  let a := t i
  let n := c i
  have ha : 0 < a := hi
  have hn : 0 < n := (Real.rpow_pos_of_pos ha _).trans_le hci
  have α0 : 0 ≤ a^b*n⁻¹ := by positivity
  have α1 : a^b*n⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hn]
    exact hci
  have hb0 : 0 ≤ b := by linarith
  have hb2 : 0 ≤ b-2 := by linarith
  have a₂ : 0 ≤ a^2*n⁻¹ := by positivity
  have hpow : a^2*a^(b-2) = a^b := by
    rw [← Real.rpow_two a, ← Real.rpow_add ha, show 2+(b-2)=b by ring]
  have haInv : a^2*a⁻¹ = a := by rw [pow_two, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  have hδB : δ * B^(b-2) = ε/2 := by
    dsimp only [δ]
    field_simp [(Real.rpow_pos_of_pos hB (b-2)).ne']
  have hg' : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) R),
      ‖(a^2*n⁻¹) • g (a•z)‖ ≤ (ε/2)*radius z^(0:ℝ) := by
    have hs := ae_positive_dilate_ball ha hirg.le hgg
    filter_upwards [hs,ae_restrict_mem measurableSet_ball] with z hz hzR
    rw [norm_smul, Real.norm_of_nonneg a₂, Real.rpow_zero, mul_one]
    have hrad : radius z ≤ B := radius_le_of_mem_ball (by simpa using hR.le) le_rfl hzR
    calc
      _ ≤ (a^2*n⁻¹)*(δ*(a*radius z)^(b-2)) :=
        mul_le_mul_of_nonneg_left (by simpa only [radius_positive_dilate z ha] using hz) a₂
      _ = (a^b*n⁻¹)*(δ*radius z^(b-2)) := by
        rw [Real.mul_rpow ha.le (radius_nonneg z), ← hpow]; ring
      _ ≤ δ*radius z^(b-2) := mul_le_of_le_one_left
        (mul_nonneg hδ.le (Real.rpow_nonneg (radius_nonneg z) _)) α1
      _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_nonneg z) hrad hb2)
        hδ.le).trans_eq hδB
  have hW' : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) R),
      ‖(a^2*n⁻¹) • W (a•z)‖ ≤ (a*C*B^b)*(radius z^(0:ℝ)*poles z) := by
    have hs := ae_positive_dilate_ball ha hirW.le hWW
    filter_upwards [hs,ae_restrict_mem measurableSet_ball] with z hz hzR
    rw [norm_smul, Real.norm_of_nonneg a₂, Real.rpow_zero, one_mul]
    have hrad : radius z ≤ B := radius_le_of_mem_ball (by simpa using hR.le) le_rfl hzR
    calc
      _ ≤ (a^2*n⁻¹)*(C*(a*radius z)^b*(a⁻¹*poles z)) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [radius_positive_dilate z ha, poles_positive_dilate z ha] using hz) a₂
      _ = (a^b*n⁻¹)*((a^2*a⁻¹)*C*radius z^b*poles z) := by
        rw [Real.mul_rpow ha.le (radius_nonneg z)]
        ring
      _ = (a^b*n⁻¹)*(a*C*radius z^b*poles z) := by rw [haInv]
      _ ≤ a*C*radius z^b*poles z := mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (mul_nonneg ha.le hC)
          (Real.rpow_nonneg (radius_nonneg z) _)) (poles_nonneg z)) α1
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_nonneg z) hrad hb0)
          (mul_nonneg ha.le hC)) (poles_nonneg z)
  have hu' : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) R),
      ‖n⁻¹ • u (a•z)‖ ≤ M*radius z^(0:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    simpa only [Real.rpow_zero, mul_one] using hui z hz
  let U : Chart d → E := fun x => n⁻¹ • u (a•x)
  let G : Chart d → E := fun x => (a^2*n⁻¹) • g (a•x)
  let Wn : Chart d → E := fun x => (a^2*n⁻¹) • W (a•x)
  have H : SourceOn (combinedSource (a*Z) (a*ζ) U G Wn)
      0 0 0 ((|a*Z|+|a*ζ|)*M) (ε/2) (a*C*B^b) R :=
    combinedSource_on (a*Z) (a*ζ) U G Wn hu' hg' (by simpa only [Wn, mul_assoc] using hW')
  unfold SourceOn at H
  filter_upwards [H] with z hz
  have hK : a*K ≤ ε/2 := hiK.le
  have hnz : 0 ≤ poles z := poles_nonneg z
  change ‖combinedSource (a*Z) (a*ζ) (fun x => n⁻¹ • u (a•x))
      (fun x => (a^2*n⁻¹) • g (a•x)) (fun x => (a^2*n⁻¹) • W (a•x)) z‖ ≤ _
  apply hz.trans
  simp only [Real.rpow_zero, mul_one, abs_mul, abs_of_nonneg ha.le]
  have hcoef : (a*|Z|+a*|ζ|)*M + a*C*B^b ≤ ε/2 := by
    have heq : (a*|Z|+a*|ζ|)*M+a*C*B^b = a*K := by dsimp only [K]; ring
    exact heq.trans_le hK
  calc
    _ = ε/2 + ((a*|Z|+a*|ζ|)*M+a*C*B^b)*poles z := by ring
    _ ≤ ε/2 + (ε/2)*poles z := add_le_add_right (mul_le_mul_of_nonneg_right hcoef hnz) _
    _ ≤ ε*(1+poles z) := by
      rw [mul_add, mul_one]
      have hh : ε/2 ≤ ε := (half_lt_self hε).le
      exact add_le_add hh (mul_le_mul_of_nonneg_right hh hnz)

end ThermalCrystals.Ground.AxisBootstrap

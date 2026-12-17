import ThermalCrystals.Ground.GenericAngularRegularization

/-! # Removal of both regularizations and the normalized shell estimate -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.ColumnEngine

private theorem angularWeight_sq_tendsto {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Tendsto (fun n : ℕ => (angularWeight a (1/((n:ℝ)+1)) r)^2) atTop (𝓝 (r^(-2*a))) := by
  have h : Tendsto (fun n : ℕ => r^2+(1/((n:ℝ)+1))^2) atTop (𝓝 (r^2)) := by
    simpa using (tendsto_const_nhds (x := r^2)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.pow 2)
  have hp := (h.rpow_const (p := -a/2) (Or.inl (pow_ne_zero 2 hr.ne'))).pow 2
  change Tendsto _ _ (𝓝 (((r^2)^(-a/2 : ℝ))^2)) at hp
  have heq : ((r^2)^(-a/2 : ℝ))^2 = r^(-2*a) := by
    rw [←Real.rpow_natCast (x := (r^2)^(-a/2 : ℝ)), ←Real.rpow_mul (sq_nonneg _),
    ←Real.rpow_natCast, ←Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  rw [←heq]
  exact hp

/-- Removing the field/count truncation and the radial regularization along the same
sequence. The truncated integrand agrees with the original density eventually at each
point, as holds on the exhausting bounded field/count cores. -/
theorem angularTail_unregularize {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : Ω → ℝ)
    (a : ℝ) (F : Ω → ℝ) (trunc : ℕ → Ω → ℝ) {C : ℝ≥0∞}
    (hpos : ∀ᵐ x ∂μ, 0 < r x)
    (hcore : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, trunc n x = F x)
    (hm : ∀ n : ℕ, AEMeasurable (fun x => ENNReal.ofReal
      ((angularWeight a (1/((n:ℝ)+1)) (r x))^2*trunc n x)) μ)
    (hbound : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal
      ((angularWeight a (1/((n:ℝ)+1)) (r x))^2*trunc n x) ∂μ) ≤ C) :
    (∫⁻ x, ENNReal.ofReal ((r x)^(-2*a)*F x) ∂μ) ≤ C := by
  let U (n : ℕ) (x : Ω) := ENNReal.ofReal ((angularWeight a (1/((n:ℝ)+1)) (r x))^2*trunc n x)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => U n x) atTop (𝓝 (ENNReal.ofReal ((r x)^(-2*a)*F x))) := by
    filter_upwards [hpos,hcore] with x hx hf
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((angularWeight_sq_tendsto hx a).mul (tendsto_const_nhds.congr' (hf.mono fun n hn => hn.symm)))
  calc _ = ∫⁻ x, liminf (fun n => U n x) atTop ∂μ :=
           lintegral_congr_ae (ht.mono fun x hx => hx.liminf_eq.symm)
       _ ≤ liminf (fun n => ∫⁻ x, U n x ∂μ) atTop := lintegral_liminf_le' hm
       _ ≤ C := liminf_le_of_frequently_le' (.of_forall hbound)

private theorem shell_density_le {r t a P Q : ℝ} (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ 2*t)
    (ha : 0 ≤ a) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (P+t^2*Q)/t^3 ≤ 4*2^(2*a)*t^(2*a-1)*(r^(-2*a)*(P/r^2+Q)) := by
  have hsq : r^2 ≤ 4*t^2 := by nlinarith [sq_nonneg (2*t-r),mul_nonneg (sub_nonneg.mpr hrt) (show 0 ≤ 2*t+r by linarith)]
  have hf : P+t^2*Q ≤ 4*t^2*(P/r^2+Q) := by
    have h := mul_le_mul_of_nonneg_right hsq (div_nonneg hP (sq_nonneg r))
    have he : r^2*(P/r^2) = P := by field_simp
    nlinarith [he, mul_nonneg (sq_nonneg t) hQ]
  have hpow := Real.rpow_le_rpow hr.le hrt (show 0 ≤ 2*a by linarith)
  have hone : 1 ≤ (2*t)^(2*a)*r^(-2*a) := by
    rw [show -2*a = -(2*a) by ring, Real.rpow_neg hr.le, ←div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hr _)).mpr hpow
  have hm := mul_le_mul_of_nonneg_right hone (show 0 ≤ 4*t^2*(P/r^2+Q) by positivity)
  rw [one_mul] at hm
  apply (div_le_iff₀ (by positivity : 0 < t^3)).mpr
  refine (hf.trans hm).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) ht.le, Real.rpow_sub_one ht.ne']
  field_simp

/-- The physical annulus t/2 ≤ |x| ≤ 2t with its normalized t⁻³ volume. P is the square
of the ambient norm and Q the square of the form norm. Their shell bound has exponent
2k−2ε, with the form norm carrying the additional factor t². -/
theorem angularTail_normalized_shell {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r P Q : Ω → ℝ) (hr : Measurable r) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (k : ℕ) (ε : ℝ) (ha : 0 ≤ angularExponent k ε) {t : ℝ} (ht : 0 < t) {C : ℝ≥0∞}
    (henergy : (∫⁻ x, ENNReal.ofReal ((r x)^(-2*angularExponent k ε)*(P x/(r x)^2+Q x)) ∂μ) ≤ C) :
    (∫⁻ x in {x | t/2 ≤ r x ∧ r x ≤ 2*t}, ENNReal.ofReal ((P x+t^2*Q x)/t^3) ∂μ) ≤
      ENNReal.ofReal (4*2^(2*angularExponent k ε)*t^(2*(k:ℝ)-2*ε))*C := by
  let s := {x | t/2 ≤ r x ∧ r x ≤ 2*t}
  have hs : MeasurableSet s := (measurableSet_le measurable_const hr).inter (measurableSet_le hr measurable_const)
  let a := angularExponent k ε
  have he : 2*a-1 = 2*(k:ℝ)-2*ε := by dsimp [a,angularExponent]; ring
  let c := 4*2^(2*a)*t^(2*(k:ℝ)-2*ε)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let F := fun x => ENNReal.ofReal ((r x)^(-2*a)*(P x/(r x)^2+Q x))
  calc _ ≤ ∫⁻ x in s, ENNReal.ofReal c*F x ∂μ := by
         apply lintegral_mono_ae
         filter_upwards [ae_restrict_mem hs] with x hx
         have h0 : 0 < r x := lt_of_lt_of_le (by linarith : 0 < t/2) hx.1
         rw [show F x = ENNReal.ofReal _ from rfl, ←ENNReal.ofReal_mul hc]
         apply ENNReal.ofReal_le_ofReal
         change _ ≤ 4*2^(2*a)*t^(2*(k:ℝ)-2*ε)*_
         rw [←he]
         exact shell_density_le ht h0 hx.2 ha (hP x) (hQ x)
       _ ≤ ∫⁻ x, ENNReal.ofReal c*F x ∂μ := setLIntegral_le_lintegral _ _
       _ = ENNReal.ofReal c * ∫⁻ x, F x ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
       _ ≤ _ := mul_le_mul_right henergy _

end ThermalCrystals.Ground.ColumnEngine

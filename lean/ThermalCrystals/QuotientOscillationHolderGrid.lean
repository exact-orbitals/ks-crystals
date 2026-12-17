import ThermalCrystals.QuotientOscillationHolder
import ThermalCrystals.QuotientOscillationHolderDescent
import ThermalCrystals.InteriorDensityClosure
import ThermalCrystals.QuotientGridComponents

/-! Characteristic-radius oscillation of gauged real components gives a uniform
polynomial Hölder bound on the reduced quotient and its FD coefficient. -/
noncomputable section
open MeasureTheory Filter Set Metric Topology Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient QuotientRegularity QuotientThermal GridMinimizer

/-- A positive exponent below the Fourier endpoint can always be chosen for a
strict oscillation contraction, regardless of its proximity to one. -/
theorem exists_oscillation_exponent {θ q : ℝ} (hθ : 0 < θ) (hq : q < 1) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/4 ∧ q < θ^α := by
  have ht : ContinuousAt (fun s : ℝ => θ^s) 0 := (Real.continuous_const_rpow hθ.ne').continuousAt
  have he : ∀ᶠ s : ℝ in 𝓝 0, q < θ^s := ht.eventually_const_lt (by simpa using hq)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  let α := min (r/2) (1/4:ℝ)
  have ha : 0 < α := lt_min (half_pos hr) (by norm_num)
  refine ⟨α,ha,min_le_right _ _,hball ?_⟩
  simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha] using (min_le_left (r/2) (1/4:ℝ)).trans_lt (half_lt_self hr)

/-- The precise residual local input, on the actual physical lifts of the real
and imaginary parts rather than on a postulated regular representative. -/
def GaugedOscillation (L : Lattice) (κ : Fin 3 → ℝ) (f : Cell → ℂ) (d θ q F : ℝ) : Prop :=
  let U := fun x => gaugePhase (L.momentum κ 0) x * L.lift f x
  BallOscillationReduction (fun x => (U x).re) (2*energyRadius L d) θ q (F*(1+|d|)^5) ∧
    BallOscillationReduction (fun x => (U x).im) (2*energyRadius L d) θ q (F*(1+|d|)^5)

private theorem phase_holder (L : Lattice) {κ : Fin 3 → ℝ} (hk : κ ∈ BZ) {α : ℝ}
    (ha : 0 < α) (ha1 : α ≤ 1) (x y : Phys) :
    ‖gaugePhase (L.momentum κ 0) x-gaugePhase (L.momentum κ 0) y‖ ≤
      (2+6*Real.pi*invCoordLip L)*dist x y^α := by
  have hI : 0 ≤ invCoordLip L := by unfold invCoordLip; positivity
  have hC : 0 ≤ 6*Real.pi*invCoordLip L := by positivity
  by_cases h : dist x y ≤ 1
  · rw [gaugePhase_eq_phaseAngle,gaugePhase_eq_phaseAngle]
    apply (phase_lipschitz L hk x y).trans
    have hh := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h ha.le ha1
    rw [Real.rpow_one] at hh
    exact mul_le_mul (by linarith) hh dist_nonneg (by positivity)
  · have hbd := norm_sub_le (gaugePhase (L.momentum κ 0) x) (gaugePhase (L.momentum κ 0) y)
    simp only [norm_gaugePhase] at hbd
    have h1 := Real.one_le_rpow (le_of_not_ge h) ha.le
    nlinarith only [hbd,h1,hC,mul_nonneg hC (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) α)]

/-- Removal of the phase is uniform over the Brillouin zone. -/
private theorem ungauge {L : Lattice} {κ : Fin 3 → ℝ} (hk : κ ∈ BZ) {α A K : ℝ}
    (ha : 0 < α) (ha1 : α ≤ 1) {f : Cell → ℂ} {u : Phys → ℂ} (hu : Continuous u)
    (he : (fun x => gaugePhase (L.momentum κ 0) x * L.lift f x) =ᵐ[volume] u)
    (hs : ∀ x, ‖u x‖ ≤ A) (hh : ∀ x y, ‖u x-u y‖ ≤ K*dist x y^α) :
    ∃ v : Phys → ℂ, L.lift f =ᵐ[volume] v ∧ Continuous v ∧ (∀ x, ‖v x‖ ≤ A) ∧
      ∀ x y, ‖v x-v y‖ ≤ (K+(2+6*Real.pi*invCoordLip L)*A)*dist x y^α := by
  let p := gaugePhase (L.momentum κ 0)
  let v := fun x => conj (p x) * u x
  have hn (x) : ‖p x‖ = 1 := norm_gaugePhase _ _
  refine ⟨v,?_,(Complex.continuous_conj.comp (gaugePhase_smooth _).continuous).mul hu,?_,?_⟩
  · filter_upwards [he] with x hx
    change L.lift f x = conj (p x)*u x
    rw [← hx,← mul_assoc,Complex.conj_mul']
    simp [show ‖gaugePhase (L.momentum κ 0) x‖ = 1 from hn x,p]
  · intro x
    simpa only [v,norm_mul,Complex.norm_conj,hn,one_mul] using hs x
  · intro x y
    have hid : v x-v y = conj (p x)*(u x-u y)+(conj (p x)-conj (p y))*u y := by dsimp [v]; ring
    rw [hid]
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_conj,← map_sub,hn,one_mul]
    have hI : 0 ≤ invCoordLip L := by unfold invCoordLip; positivity
    have hz := mul_le_mul (phase_holder L hk ha ha1 x y) (hs y) (norm_nonneg _)
      (mul_nonneg (by positivity)
        (Real.rpow_nonneg dist_nonneg _))
    nlinarith only [hh x y,hz]

private theorem scale_power (L : Lattice) {θ α : ℝ} (hθ : 0 < θ) (ha2 : α ≤ 2) (d : ℝ) :
    (2/(θ*(2*energyRadius L d)))^α ≤ (1/(θ*chartRadius L))^α*(1+|d|) := by
  have ht : 1 ≤ 1+|d| := by linarith [abs_nonneg d]
  have hr := (chartRadius_bounds L).1
  have hs : 0 < √(1+|d|) := by positivity
  rw [show 2/(θ*(2*energyRadius L d)) = 1/(θ*chartRadius L)*√(1+|d|) by
    unfold energyRadius; field_simp,Real.mul_rpow (by positivity) hs.le]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  have h1 : 1 ≤ √(1+|d|) := by simp
  simpa [Real.sq_sqrt (by positivity : 0 ≤ 1+|d|)] using Real.rpow_le_rpow_of_exponent_le h1 ha2

/-- At the characteristic radius, recovering the representatives costs one
additional power of the shifted energy. -/
theorem quotient_holder_from_oscillation (L : Lattice) {θ q α A F : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hq : 0 ≤ q) (ha : 0 < α) (ha1 : α ≤ 1)
    (hgap : q < θ^α) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    ∃ H ≥ (0:ℝ), ∀ {κ : Fin 3 → ℝ}, κ ∈ BZ → ∀ (d : ℝ) (f : Cell → ℂ),
      AEStronglyMeasurable f μcell → (∀ᵐ x ∂μcell, ‖f x‖ ≤ A*(1+|d|)^5) →
      GaugedOscillation L κ f d θ q F →
      ∃ χ : Cell → ℂ, χ =ᵐ[μcell] f ∧ Continuous χ ∧
        (∀ x, ‖χ x‖ ≤ H*(1+|d|)^6) ∧
        ∀ x y, ‖χ x-χ y‖ ≤ H*(1+|d|)^6*dist x y^α := by
  have hr := (chartRadius_bounds L).1
  have hden : 0 < θ^α-q := sub_pos.mpr hgap
  let W := (4*A+F/(θ^α-q))*(1/(θ*chartRadius L))^α
  let P := 2+6*Real.pi*invCoordLip L
  have hI : 0 ≤ invCoordLip L := by unfold invCoordLip; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let N := (2*W+P*A)*(directCoordNorm L)^α
  have hn : 0 ≤ directCoordNorm L := norm_nonneg _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨A+N,by positivity,?_⟩
  intro κ hk d f hf hsup ho
  let t := 1+|d|
  let p := gaugePhase (L.momentum κ 0)
  let V := fun x => p x * L.lift f x
  have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg d]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h5 : t^5 ≤ t^6 := pow_le_pow_right₀ ht (by decide)
  have hsup' : ∀ᵐ x ∂volume, ‖V x‖ ≤ A*t^5 := by
    have hh : (fun x => ‖f x‖) =ᵐ[μcell] (fun x => min (‖f x‖) (A*t^5)) :=
      hsup.mono fun _ hx => (min_eq_left hx).symm
    filter_upwards [ae_lift_eq_of_ae L hh] with x hx
    change ‖L.lift f x‖ = min ‖L.lift f x‖ (A*t^5) at hx
    simpa only [V,p,norm_mul,norm_gaugePhase,one_mul] using hx.le.trans (min_le_right _ _)
  let k := ((2*(A*t^5)+(F*t^5)/(θ^α-q))+2*(A*t^5))*(2/(θ*(2*energyRadius L d)))^α
  have hk' : k ≤ W*t^6 := by
    have ht6 : t^6 = t^5*t := pow_succ ..
    rw [ht6]
    dsimp [k,W]
    have hterm : 2*(A*t^5)+F*t^5/(θ^α-q)+2*(A*t^5) = (4*A+F/(θ^α-q))*t^5 := by ring
    rw [hterm]
    have h := mul_le_mul_of_nonneg_left (scale_power L hθ (by linarith : α ≤ 2) d)
      (show 0 ≤ (4*A+F/(θ^α-q))*t^5 by positivity)
    change _ ≤ (_*_)*_ at h
    exact h.trans_eq (by dsimp [t]; ring)
  have hR : 0 < 2*energyRadius L d := mul_pos (by norm_num) (energyRadius_bounds L d).1
  obtain ⟨v,hev,hv,hvs,hvh⟩ := real_holder_of_reduction hR hθ hθ1 hq ha (by linarith) (mul_nonneg hF (pow_nonneg ht0.le 5))
    (mul_nonneg hA (pow_nonneg ht0.le 5)) hgap (hsup'.mono fun x hx => (Complex.abs_re_le_norm (V x)).trans hx)
    ho.1
  obtain ⟨w,hew,hw,hws,hwh⟩ := real_holder_of_reduction hR hθ hθ1 hq ha (by linarith) (mul_nonneg hF (pow_nonneg ht0.le 5))
    (mul_nonneg hA (pow_nonneg ht0.le 5)) hgap (hsup'.mono fun x hx => (Complex.abs_im_le_norm (V x)).trans hx)
    ho.2
  let Z (x : Phys) := Complex.mk (v x) (w x)
  have hZ : Continuous Z := by
    simpa only [Z,Complex.mk_eq_add_mul_I,Function.comp_def,Pi.add_def,Pi.mul_def] using (Complex.continuous_ofReal.comp hv).add ((Complex.continuous_ofReal.comp hw).mul continuous_const)
  have hZe : V =ᵐ[volume] Z := by filter_upwards [hev,hew] with x h₁ h₂; exact Complex.ext h₁ h₂
  have hZa : ∀ᵐ x ∂volume, ‖Z x‖ ≤ A*t^5 := by filter_upwards [hZe,hsup'] with x hx hs; rwa [← hx]
  have hZs (x) : ‖Z x‖ ≤ A*t^5 := by
    have hc := isClosed_le hZ.norm (continuous_const (y := A*t^5))
    have hmem := (volume.dense_of_ae hZa).closure_eq
    have hx : x ∈ closure {y | ‖Z y‖ ≤ A*t^5} := hmem ▸ Set.mem_univ x
    rwa [hc.closure_eq] at hx
  have hZh (x y) : ‖Z x - Z y‖ ≤ (2*W*t^6)*dist x y^α := by
    have h := Complex.norm_le_abs_re_add_abs_im (Z x-Z y)
    have h₁ : |v x-v y| ≤ k*dist x y^α := hvh x y
    have h₂ : |w x-w y| ≤ k*dist x y^α := hwh x y
    simp only [Z,Complex.sub_re,Complex.sub_im] at h
    nlinarith only [h,h₁,h₂,mul_le_mul_of_nonneg_right hk' (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) α)]
  obtain ⟨u,heu,hu,hus,huh⟩ := ungauge hk ha ha1 hZ hZe hZs hZh
  obtain ⟨χ,hχ,hc,hs,hh⟩ := descend_holder_lift L hf hu heu
    (show 0 ≤ 2*W*t^6+P*(A*t^5) by positivity) ha hus huh
  refine ⟨χ,hχ,hc,fun x => (hs x).trans (mul_le_mul (by linarith) h5 (pow_nonneg ht0.le _) (by positivity)),?_⟩
  intro x y
  apply (hh x y).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
  change (2*W*t^6+P*(A*t^5))*(directCoordNorm L)^α ≤ (A+N)*t^6
  dsimp [N]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (mul_nonneg hP hA))
    (Real.rpow_nonneg hn α),mul_nonneg hA (pow_nonneg ht0.le 6)]

end ThermalCrystals.Interior

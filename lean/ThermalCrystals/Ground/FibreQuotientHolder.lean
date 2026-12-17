import ThermalCrystals.Ground.FibreQuotientCampanato
import ThermalCrystals.QuotientSelectedOscillation

/-!
# Hölder representatives of the quotients of an arbitrary Bloch fibre

Fibre versions of the warm De Giorgi oscillation chain. The grid lemmas use their mesh only for
the essential boundedness of the orbital; here that comes from the hypotheses.

* `fibre_ball_level_energy`, `fibre_gauged_oscillation`: fibre copies of
  `Interior.selected_ball_level_energy` and `Interior.selected_grid_oscillation`.
* `fibre_holder_quotient`: for ellipticity bounds `d ≤ g² ≤ b`, one exponent `α ∈ (0,1/4]` and
  one constant `H` such that every quotient `φ/g` of a bounded normalized weak eigenfunction in
  any zone fibre has a continuous representative with `‖χ‖ ≤ H (1+λ)^6` and
  `‖χ x - χ y‖ ≤ H (1+λ)^6 dist(x,y)^α`, `λ = ε - ε₀`.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Ground
open ThermalCrystals.Quotient QuotientRegularity Interior

/-- Fibre version of `Interior.selected_ball_level_energy`: the level energy inequality on
every physical ball for the real components of one fibre quotient. -/
theorem fibre_ball_level_energy {L : Lattice} {v g : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ}
    {ε ε₀ d b : ℝ} (hφ : IsWeakEigen L v κ φ ε) (hφB : MemLp φ ∞ μcell)
    (hunit : (∫ x, ‖φ x‖^2 ∂μcell) = 1)
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀) (hpos : ∀ x, 0 ≤ g x)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (hgap' : ε₀ ≤ ε)
    (hd : 0 < d) (hb : 0 < b) (hbox : ∀ᵐ t ∂μcell, d ≤ g t^2 ∧ g t^2 ≤ b) (c : Phys) :
    let gap := ε - ε₀
    let r := 2*QuotientRegularity.energyRadius L gap
    let χ := fun t => φ t/(g t:ℂ)
    let phase := gaugePhase (L.momentum κ 0)
    let U := fun x => phase x*L.lift χ x
    ∃ hχ : ThermalCrystals.MemH1 χ, ∀ T : ℂ →L[ℝ] ℝ,
      let S := fun x => T (U x)
      let D := fun i x => T (phase x*L.lift (Quotient.covGrad L κ hχ i) x)
      (∀ i, HasWeakPartialOn S (D i) (ball c r) i) ∧
        BallLevelEnergy c r S D d b (2*gap*b*‖T‖*(orbitalBoundConst L d b*(1+gap)^5)) := by
  intro gap r χ phase U
  have hf : ∀ᵐ t ∂μcell, Real.sqrt d ≤ g t := hbox.mono fun t ht => Real.sqrt_le_iff.mpr ⟨hpos t,ht.1⟩
  have hu : ∀ᵐ t ∂μcell, g t ≤ Real.sqrt b := hbox.mono fun t ht => Real.le_sqrt_of_sq_le ht.2
  let a := L.lift (fun t => g t^2)
  have hel : ∀ᵐ x ∂(volume : Measure Phys), d ≤ a x ∧ a x ≤ b := by
    simpa only [Real.sq_sqrt hd.le,Real.sq_sqrt hb.le] using lifted_ground_ellipticity L
      (Real.sqrt_nonneg d) (hf.and hu)
  obtain ⟨hχ,ha,hT⟩ := fibre_quotient_real_components hφ hφB hg hgB (Real.sqrt_pos.mpr hd) hf c
  refine ⟨hχ,?_⟩
  intro T S D
  obtain ⟨hD,hw⟩ := hT T
  refine ⟨hD,?_⟩
  let F := fun x => (2*gap)*(a x*S x)
  have hweak : WeakBallEquation c r a F D := by
    intro η hη
    have hw' := (hw η hη.1 hη.2.1 hη.2.2).2.2
    refine hw'.trans ?_
    rw [← integral_const_mul]
    apply integral_congr_ae; filter_upwards with x
    change (2*gap)*(a x*(S x*η x)) = (2*gap)*(a x*S x)*η x
    ring
  have hF : MemLp F 2 (volume.restrict (ball c r)) := (ha.fun_mul (r:=2) (hD 0).1).const_mul _
  apply ball_level_energy_of_bounded_source hD hweak ha hF hd.le (ae_restrict_of_ae hel)
  let C := orbitalBoundConst L d b*(1+gap)^5
  have hgap : 0 ≤ gap := sub_nonneg.mpr hgap'
  have hχcap : ∀ᵐ t ∂μcell, ‖χ t‖ ≤ C := fibre_quotient_sup hφ hφB hunit hg hpos hgB hd hb hbox hgap'
  have hl := ae_lift_eq_of_ae L (hχcap.mono fun t ht => (min_eq_left ht).symm)
  apply ae_restrict_of_ae
  filter_upwards [hel,hl] with x ha' hbound
  change ‖L.lift χ x‖ = min ‖L.lift χ x‖ C at hbound
  have hU : ‖U x‖ ≤ C := by simpa only [U,phase,norm_mul,norm_gaugePhase,one_mul] using hbound.le.trans (min_le_right _ _)
  have hS : |S x| ≤ ‖T‖*C := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg T))
  simp only [F,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hgap),abs_of_nonneg (hd.le.trans ha'.1)]
  calc
    _ ≤ (2*gap)*(b*(‖T‖*C)) := mul_le_mul_of_nonneg_left (mul_le_mul ha'.2 hS (abs_nonneg _) hb.le) (by positivity)
    _ = _ := by ring


/-- Fibre version of `Interior.selected_grid_oscillation`: one contraction and one forcing
prefactor, fixed by the ellipticity bounds alone, for every fibre quotient. -/
theorem fibre_gauged_oscillation (L : Lattice) {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    ∃ q ∈ Set.Ioo (0:ℝ) 1, ∃ F ≥ (0:ℝ), ∀ {v g : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ}
      {ε ε₀ : ℝ}, IsWeakEigen L v κ φ ε → MemLp φ ∞ μcell → (∫ x, ‖φ x‖^2 ∂μcell) = 1 →
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀ → (∀ x, 0 ≤ g x) →
      MemLp (fun x => (g x : ℂ)) ∞ μcell → ε₀ ≤ ε →
      (∀ᵐ t ∂μcell, d ≤ g t^2 ∧ g t^2 ≤ b) →
      GaugedOscillation L κ (fun t => φ t/(g t:ℂ)) (ε - ε₀) (1/4) q F := by
  obtain ⟨q,hq,hq1,hred⟩ := oscillation_of_signed_levels hd hb.le
  let C := orbitalBoundConst L d b
  let F := 2*b*C/d*(chartRadius L)^2
  have hCs : 0 ≤ C := by
    have := Nearby.gradientSobolevConst_pos L
    dsimp [C,orbitalBoundConst]; positivity
  refine ⟨q,⟨hq,hq1⟩,F,by dsimp [F]; positivity,?_⟩
  intro v g κ φ ε ε₀ hφ hφB hunit hg hpos hgB hgap' hbox
  let Hg := fun c => fibre_ball_level_energy hφ hφB hunit hg hpos hgB hgap' hd hb hbox c
  let e := ε - ε₀
  let A := C*(1+e)^5
  let Kf := 2*e*b*A
  let χ := fun t => φ t/(g t:ℂ)
  let phase := gaugePhase (L.momentum κ 0)
  let U := fun x => phase x*L.lift χ x
  let r := 2*energyRadius L e
  have hgap : 0 ≤ e := sub_nonneg.mpr hgap'
  have hr := (energyRadius_bounds L e).1
  have hAf : 0 ≤ A := by dsimp [A]; positivity
  have hk : 0 ≤ Kf := by dsimp [Kf]; positivity
  have hf : (Kf/d)*(r/2)^2 ≤ F*(1+|e|)^5 := by
    have hrad := (energyRadius_bounds L e).2.2
    rw [abs_of_nonneg hgap] at hrad ⊢
    have hs : (energyRadius L e)^2*e ≤ (chartRadius L)^2 := by nlinarith only [hrad,sq_nonneg (energyRadius L e)]
    dsimp [F,Kf,r,A]
    rw [show 2*energyRadius L e/2 = energyRadius L e by ring]
    calc _ = (2*b*C/d*(1+e)^5)*((energyRadius L e)^2*e) := by ring
         _ ≤ (2*b*C/d*(1+e)^5)*(chartRadius L)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
         _ = _ := by ring
  have hh (T : ℂ →L[ℝ] ℝ) (hT : ‖T‖=1) :
      BallOscillationReduction (fun x => T (U x)) r (1/4) q (F*(1+|e|)^5) := by
    apply Interior.forcing_mono _ hf
    apply hred (by dsimp [r]; positivity) hk
    · intro c
      obtain ⟨hχ,HT⟩ := Hg c
      have h := HT T
      refine ⟨_,h.1,?_⟩
      simpa only [r,e,U,phase,χ,Kf,A,C,hT,mul_one] using h.2
    · intro c
      obtain ⟨hχ,HT⟩ := Hg c
      have h := HT (-T)
      change ∃ D, (∀ i, HasWeakPartialOn (fun x => (-T) (U x)) (D i) (ball c r) i) ∧ BallLevelEnergy c r (fun x => (-T) (U x)) D d b Kf
      refine ⟨_,h.1,?_⟩
      simpa only [r,e,U,phase,χ,Kf,A,C,Pi.neg_apply,neg_apply,norm_neg,hT,mul_one] using h.2
  exact ⟨hh Complex.reCLM Complex.reCLM_norm,hh Complex.imCLM Complex.imCLM_norm⟩

/-- **Fibre Hölder quotients.** -/
theorem fibre_holder_quotient (L : Lattice) {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    ∃ α > (0:ℝ), α ≤ 1/4 ∧ ∃ H ≥ (0:ℝ), ∀ {v g : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ}
      {ε ε₀ : ℝ}, κ ∈ BZ → IsWeakEigen L v κ φ ε → MemLp φ ∞ μcell →
      (∫ x, ‖φ x‖^2 ∂μcell) = 1 →
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀ → (∀ x, 0 ≤ g x) →
      MemLp (fun x => (g x : ℂ)) ∞ μcell → ε₀ ≤ ε →
      (∀ᵐ t ∂μcell, d ≤ g t^2 ∧ g t^2 ≤ b) →
      ∃ χ : Cell → ℂ, χ =ᵐ[μcell] (fun t => φ t/(g t:ℂ)) ∧ Continuous χ ∧
        (∀ x, ‖χ x‖ ≤ H*(1+(ε - ε₀))^6) ∧
        ∀ x y, ‖χ x-χ y‖ ≤ H*(1+(ε - ε₀))^6*dist x y^α := by
  obtain ⟨q,⟨hq,hq1⟩,F,hF,hosc⟩ := fibre_gauged_oscillation L hd hb
  obtain ⟨α,ha,ha4,hgap⟩ := exists_oscillation_exponent (by norm_num : (0:ℝ) < 1/4) hq1
  let A := max 0 (orbitalBoundConst L d b)
  obtain ⟨H,hH,hrep⟩ := quotient_holder_from_oscillation L (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) hq.le ha (by linarith) hgap (le_max_left 0 _) hF (A := A)
  refine ⟨α,ha,ha4,H,hH,?_⟩
  intro v g κ φ ε ε₀ hκ hφ hφB hunit hg hpos hgB hgap' hbox
  have he : 0 ≤ ε - ε₀ := sub_nonneg.mpr hgap'
  have hsup : ∀ᵐ x ∂μcell, ‖φ x/(g x:ℂ)‖ ≤ A*(1+|ε - ε₀|)^5 := by
    rw [abs_of_nonneg he]
    exact (fibre_quotient_sup hφ hφB hunit hg hpos hgB hd hb hbox hgap').mono fun x hx =>
      hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hm : AEStronglyMeasurable (fun x => φ x/(g x:ℂ)) μcell :=
    hφ.1.1.1.aestronglyMeasurable.div₀ hg.1.1.1.aestronglyMeasurable
  obtain ⟨χ,hχ,hc,hs,hh⟩ := hrep hκ (ε - ε₀) _ hm hsup (hosc hφ hφB hunit hg hpos hgB hgap' hbox)
  rw [abs_of_nonneg he] at hs hh
  exact ⟨χ,hχ,hc,hs,hh⟩

end ThermalCrystals.Ground

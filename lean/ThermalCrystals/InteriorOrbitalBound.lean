import ThermalCrystals.NearbyCanonicalBox
import ThermalCrystals.NearbyResolventLevels

/-! A uniform polynomial essential bound for the divided orbitals of the selected grid ground. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped ENNReal InnerProductSpace ComplexConjugate Topology
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient Nearby NearbyTruncation GridMinimizer

private def wp (g : Cell → ℝ) (f h : Cell → ℂ) :=
  ∫ x, (g x:ℂ)^2 * (conj (f x) * h x) ∂μcell

private lemma pair_real {g : Cell → ℝ} {f h : Cell → ℂ}
    (hg : MemLp (fun x => g x^2) ∞ μcell) (hf : MemLp f 2 μcell) (hh : MemLp h 2 μcell) :
    Integrable (fun x => g x^2 * (conj (f x)*h x).re) μcell ∧
    (wp g f h).re = ∫ x, g x^2 * (conj (f x)*h x).re ∂μcell := by
  have hc : MemLp (fun x => (g x:ℂ)^2) ∞ μcell := by
    simpa only [Complex.ofReal_pow] using (show MemLp (fun x => ((g x^2:ℝ):ℂ)) ∞ μcell from hg.ofReal)
  have hi : Integrable (fun x => (g x:ℂ)^2 * (conj (f x)*h x)) μcell :=
    (Uniqueness.inner2_pair_integrable hf hh).mul_of_top_right hc
  have hz (x : Cell) : ((g x:ℂ)^2 * (conj (f x)*h x)).re = g x^2 * (conj (f x)*h x).re := by
    rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]
  refine ⟨hi.re.congr (.of_forall hz),?_⟩
  rw [wp,← RCLike.re_to_complex,← integral_re hi]
  exact integral_congr_ae (.of_forall fun x => by simpa only [RCLike.re_to_complex] using hz x)

private lemma orbital_level_energy (L : Lattice) (κ : Fin 3 → ℝ) {g : Cell → ℝ} {w : Cell → ℂ}
    {gap B : ℝ} (hg : MemLp (fun x => g x^2) ∞ μcell) (hw : MemH1 w)
    (hB : 0 ≤ B) (hbound : ∀ᵐ x ∂μcell, ‖w x‖ ≤ B) (hgap : 0 ≤ gap)
    (he : ∀ η : Cell → ℂ, ∀ hη : MemH1 η, MemLp η ∞ μcell →
      (∑ i, wp g (covGrad L κ hw i) (covGrad L κ hη i)) = (2*(gap:ℂ)) * wp g w η)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, g x^2 * gradientEnergy L (height_memH1 ha hw) x ∂μcell ≤
      (1+2*gap)*B^2 * activeMass g w a := by
  let η := fun x => radial a (w x)
  let z := fun x => height a (w x)
  let hη := radial_memH1 ha hw
  let hz := height_memH1 ha hw
  let m := fun x => g x^2 * (conj (w x) * η x).re
  let grad := fun i x => g x^2 * (conj (covGrad L κ hw i x) * covGrad L κ hη i x).re
  have hzle (x) : height a (w x) ≤ ‖w x‖ := max_le (by linarith) (norm_nonneg _)
  have hηB : MemLp η ∞ μcell := by
    apply memLp_top_of_bound hη.1.aestronglyMeasurable B
    exact hbound.mono fun x hx => (norm_radial ha _).le.trans ((hzle x).trans hx)
  have hmi : Integrable m μcell := (pair_real hg hw.1 hη.1).1
  have hgi (i) : Integrable (grad i) μcell := (pair_real hg (Lp.memLp _) (Lp.memLp _)).1
  have hweak := congrArg Complex.re (he η hη hηB)
  rw [Complex.re_sum,show 2*(gap:ℂ) = ((2*gap:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,
    (pair_real hg hw.1 hη.1).2] at hweak
  simp_rw [(pair_real hg (Lp.memLp _) (Lp.memLp _)).2] at hweak
  have hgrad : (∫ x, g x^2*gradientEnergy L hz x ∂μcell) ≤ (1+2*gap)*∫ x, m x ∂μcell := by
    calc
      _ ≤ ∫ x, (∑ i, grad i x)+m x ∂μcell := by
        apply integral_mono_ae (weighted_gradientEnergy_integrable L hz hg)
          ((integrable_finsetSum _ fun i _ => hgi i).add hmi)
        filter_upwards [ae_all_iff.mpr (covGrad_truncation L κ hw ha)] with x hx
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hx i).1.trans (hx i).2.1
        have h2 := mass_pair_exact ha (w x)
        have hz0 : 0 ≤ height a (w x) := le_max_right _ _
        simp only [gradientEnergy, mul_add,Finset.mul_sum,grad,m,Complex.norm_real,Real.norm_eq_abs,sq_abs]
        apply add_le_add
        · simpa only [Finset.mul_sum] using mul_le_mul_of_nonneg_left h1 (sq_nonneg (g x))
        · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          change (height a (w x))^2 ≤ (conj (w x) * radial a (w x)).re
          linarith [mul_nonneg ha hz0]
      _ = _ := by
        rw [integral_add (integrable_finsetSum _ fun i _ => hgi i) hmi,integral_finsetSum _ fun i _ => hgi i]
        change (∑ i, ∫ x, grad i x ∂μcell) = _ at hweak
        linarith only [hweak]
  let A := {x | a ≤ ‖w x‖}
  have hs : NullMeasurableSet A μcell := nullMeasurableSet_le aemeasurable_const hw.1.aestronglyMeasurable.norm.aemeasurable
  have hweight := (hg.mono_exponent (show (1:ℝ≥0∞) ≤ ∞ from le_top)).integrable (by norm_num)
  have htop : (∫ x, m x ∂μcell) ≤ B^2*activeMass g w a := by
    rw [activeMass,←integral_const_mul]
    change _ ≤ ∫ x in A, B^2*g x^2 ∂μcell
    rw [←integral_indicator₀ hs]
    apply integral_mono_ae hmi ((hweight.const_mul _).indicator₀ hs)
    filter_upwards [hbound] with x hx
    by_cases hA : x ∈ A
    · rw [Set.indicator_of_mem hA,mul_comm (B^2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h := Complex.re_le_norm (conj (w x)*η x)
      rw [norm_mul,norm_conj,norm_radial ha] at h
      exact h.trans ((mul_le_mul hx ((hzle x).trans hx) (le_max_right _ _) hB).trans_eq (sq B).symm)
    · have hax : ¬ a < ‖w x‖ := not_lt.mpr (le_of_not_ge hA)
      simp [m,η,radial,hax,hA]
  exact hgrad.trans ((mul_le_mul_of_nonneg_left htop (by positivity)).trans_eq (mul_assoc ..).symm)

private lemma orbital_level_bound {g : Cell → ℝ} {w : Cell → ℂ} {B r : ℝ}
    (hg : Integrable (fun x => g x^2) μcell) (hw : MemLp w 2 μcell)
    (hmin : ∃ d > (0:ℝ), ∀ᵐ x ∂μcell, d ≤ g x^2)
    (hnorm : (∫ x, g x^2*‖w x‖^2 ∂μcell) ≤ 1)
    (hi : Integrable (fun x => g x^2*‖w x‖^2) μcell)
    (hB : 0 < B) (hr : 0 < r)
    (hstep : ∀ a b : ℝ, 0 ≤ a → a < b →
      (b-a)^2*(activeMass g w b)^(8/9:ℝ) ≤ (r/2048)^2*B^2*activeMass g w a) :
    ∀ᵐ x ∂μcell, ‖w x‖ ≤ r^9 + B/2 := by
  let t := r^9
  let A := fun y => activeMass g w y
  have hA y : 0 ≤ A y := integral_nonneg fun _ => sq_nonneg _
  have ht : 0 < t := by dsimp [t]; positivity
  have hlim : t^2*A t ≤ 1 := by
    apply le_trans _ hnorm
    rw [show t^2*A t = ∫ x in {x | t ≤ ‖w x‖}, t^2*g x^2 ∂μcell by rw [integral_const_mul]; rfl]
    have hset : NullMeasurableSet {x | t ≤ ‖w x‖} μcell :=
      nullMeasurableSet_le aemeasurable_const hw.aestronglyMeasurable.norm.aemeasurable
    apply le_trans _ (setIntegral_le_integral (s := {x | t ≤ ‖w x‖}) hi (.of_forall fun _ => by positivity))
    apply integral_mono_ae ((hg.const_mul _).integrableOn) hi.integrableOn
    filter_upwards [ae_restrict_mem₀ hset] with x hx
    rw [mul_comm (t^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hx 2) (sq_nonneg _)
  let F := fun y => t^2*A (t+y)
  have hanti : Antitone F := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact setIntegral_mono_set hg.integrableOn (.of_forall fun _ => sq_nonneg _)
      (.of_forall fun x hx => (add_le_add_right hab t).trans hx)
  have hpow (b) : F b^(8/9:ℝ) = r^16*(A (t+b))^(8/9:ℝ) := by
    rw [show F b = r^18*A (t+b) by dsimp [F,t]; ring,
      Real.mul_rpow (by positivity) (hA _),←Real.rpow_natCast r 18,←Real.rpow_mul hr.le]
    norm_num
  have hrange a b (ha : 0 ≤ a) (hab : a < b) :
      (b-a)^2*(F b)^(8/9:ℝ) ≤ (B/2048)^2*F a := by
    have hs := hstep (t+a) (t+b) (by positivity) (by linarith)
    rw [show t+b-(t+a) = b-a by ring] at hs
    rw [hpow]
    change _ ≤ (B/2048)^2*(t^2*A (t+a))
    dsimp only [t]
    nlinarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg hr.le 16)]
  have hzero := zero_mass_of_level_recurrence hanti (fun y => mul_nonneg (sq_nonneg t) (hA _))
    (by simpa only [F,add_zero] using hlim) (show 0 ≤ B/2048 by positivity) hrange
    (b := B/2) (by linarith)
  have hz : A (t+B/2) = 0 := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 ht.ne')
  obtain ⟨d,hd,hfloor⟩ := hmin
  let E := {x | t+B/2 ≤ ‖w x‖}
  have hmass : μcell.real E * d ≤ A (t+B/2) := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact integral_mono_ae (integrable_const _) hg.integrableOn (ae_restrict_of_ae hfloor)
  have hnull : μcell E = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μcell _)).mp
    nlinarith [measureReal_nonneg (μ := μcell) (s := E)]
  have hn : ∀ᵐ x ∂μcell, x ∉ E := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hnull
  exact hn.mono fun x hx => (lt_of_not_ge hx).le

/-- The constant is independent of the orbital, fibre, ground, and mesh. -/
def orbitalBoundConst (L : Lattice) (d b : ℝ) : ℝ :=
  2*(2048*(1+b^(8/9:ℝ)*gradientSobolevConst L/d))^9

/-- A normalized divided orbital satisfying the global weak magnetic eigen-equation has
essential norm at most a common constant times the fifth power of one plus its gap. -/
theorem orbital_bound (L : Lattice) (κ : Fin 3 → ℝ) {g : Cell → ℝ} {w : Cell → ℂ}
    {gap d b : ℝ} (hd : 0 < d) (hb : 0 < b) (hg : MemLp (fun x => g x^2) ∞ μcell)
    (hbox : ∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b)
    (hw : MemH1 w) (hfinite : MemLp w ∞ μcell) (hgap : 0 ≤ gap)
    (hunit : (∫ x, g x^2*‖w x‖^2 ∂μcell) ≤ 1)
    (he : ∀ η : Cell → ℂ, ∀ hη : MemH1 η, MemLp η ∞ μcell →
      (∑ i, ∫ x, (g x:ℂ)^2*(conj (covGrad L κ hw i x)*covGrad L κ hη i x) ∂μcell) =
        (2*(gap:ℂ)) * ∫ x, (g x:ℂ)^2*(conj (w x)*η x) ∂μcell) :
    ∀ᵐ x ∂μcell, ‖w x‖ ≤ orbitalBoundConst L d b * (1+gap)^5 := by
  let S := b^(8/9:ℝ)*gradientSobolevConst L/d
  have hS : 0 ≤ S := by dsimp [S]; positivity [gradientSobolevConst_pos L]
  let D := 2048*(1+S)
  let r := D*Real.sqrt (1+gap)
  have hD : 0 < D := by dsimp [D]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  let B := lpNorm w ∞ μcell
  have hB : 0 ≤ B := lpNorm_nonneg
  have hBbound := ae_le_lpNorm_exponent_top hfinite
  have hconstant : 0 ≤ orbitalBoundConst L d b := by change 0 ≤ 2*D^9; positivity
  by_cases hb0 : B = 0
  · exact hBbound.mono fun x hx => (show ‖w x‖ ≤ 0 from hb0 ▸ hx).trans (by positivity)
  have hwgt : eLpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal b := by
    simpa using eLpNorm_le_of_ae_bound (p := ENNReal.ofReal (8/5:ℝ)) hg.aestronglyMeasurable
      (hbox.mono fun x hx => by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hx.2)
  have hi : Integrable (fun x => g x^2*‖w x‖^2) μcell :=
    (hw.1.integrable_norm_pow (p := 2) (by decide)).mul_of_top_right hg
  have hgeq : S*(1+2*gap) ≤ (r/2048)^2 := by
    dsimp only [r,D]
    rw [show (2048*(1+S)*Real.sqrt (1+gap)/2048) = (1+S)*Real.sqrt (1+gap) by ring,
      mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg S,mul_nonneg (sq_nonneg S) hgap]
  have hcut := orbital_level_bound (hg.integrable (by norm_num)) hw.1
    ⟨d,hd,hbox.mono fun _ hx => hx.1⟩ hunit hi (lt_of_le_of_ne hB (Ne.symm hb0)) hr (fun a v ha hav => by
      have hz := height_memH1 ha hw
      have ht := (weighted_sobolev L hd hb.le (hbox.mono fun _ hx => hx.1) hwgt hz).1
      have hs := weighted_sobolev_of_integrable L hd hb.le (hbox.mono fun _ hx => hx.1) hwgt hz
        (weighted_gradientEnergy_integrable L hz hg)
      have he' := orbital_level_energy L κ hg hw hB hBbound hgap he ha
      refine (activeMass_le_truncation (hg.integrable (by norm_num)) hw.1.aestronglyMeasurable hav ht).trans (hs.trans ?_)
      change S*_ ≤ _
      have hm : 0 ≤ activeMass g w a := integral_nonneg fun x => sq_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left he' hS,
        mul_le_mul_of_nonneg_right hgeq (mul_nonneg (sq_nonneg B) hm)])
  have hupper : B ≤ r^9+B/2 := by
    have hreal := eLpNorm_le_of_ae_bound (p := ∞) hfinite.aestronglyMeasurable hcut
    rw [← ofReal_lpNorm hfinite] at hreal
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using hreal)
  have hroot := Real.sqrt_nonneg (1+gap)
  have hroot2 := Real.sq_sqrt (show 0 ≤ 1+gap by positivity)
  have hsqrt : Real.sqrt (1+gap) ≤ 1+gap := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hroot2]
    nlinarith [sq_nonneg gap]
  have hpower : (Real.sqrt (1+gap))^9 ≤ (1+gap)^5 := by
    calc
      _ = ((Real.sqrt (1+gap))^2)^4*Real.sqrt (1+gap) := by ring
      _ = (1+gap)^4*Real.sqrt (1+gap) := by rw [hroot2]
      _ ≤ (1+gap)^4*(1+gap) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = _ := by ring
  have hlim : B ≤ 2*r^9 := by linarith
  refine hBbound.mono fun x hx => hx.trans (hlim.trans ?_)
  change 2*(D*Real.sqrt (1+gap))^9 ≤ 2*D^9*(1+gap)^5
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_left hpower (by positivity)

/-- Applies to any prescribed canonical ground with the ellipticity bounds, so its witness
can also be used in same-ground regularity and thermal estimates. -/
theorem canonical_orbital_bound {L : Lattice} {β d b M : ℝ} {g v ρ : Cell → ℝ} {G i₀ : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hG : 0 < G) (hcap : ∀ᵐ x ∂μcell, ρ x ≤ M)
    (hg : IsCanonicalGridGround R i₀ g) (hd : 0 < d) (hb : 0 < b)
    (hbnd : ∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) (j : Fin 3 → Fin G) (n : ℕ) :
    let κ := gridPoint G j
    ∀ᵐ x ∂μcell, ‖(R.E κ).φ n x/(g x:ℂ)‖ ≤ orbitalBoundConst L d b*(1+((R.E κ).ε n-(R.E 0).ε i₀))^5 := by
  let κ := gridPoint G j
  let E := R.E κ
  let χ := fun x => E.φ n x/(g x:ℂ)
  have hgB := canonicalGround_memLp_top R hG hcap hg
  have hgb : MemLp (fun x => g x^2) ∞ μcell := by
    simpa only [pow_two,Pi.mul_def] using (hgB.mul hgB : MemLp (g*g) ∞ μcell)
  have hfloor : ∀ᵐ x ∂μcell, Real.sqrt d ≤ g x :=
    hbnd.mono fun x hx => (Real.sqrt_le_iff.mpr ⟨hg.2.1 x,hx.1⟩)
  obtain ⟨hχ,he⟩ := strict_ground_weak_quotient R hG hcap hg (Real.sqrt_pos.mpr hd) hfloor j n
  have hinv := memLp_top_inv_of_floor hg.2.2.2.1.1.1 (Real.sqrt_pos.mpr hd) hfloor
  have hφ := grid_orbital_memLp_top R hG hcap j n
  have hχB : MemLp χ ∞ μcell := by
    simpa only [χ,E,κ,div_eq_mul_inv] using hφ.fun_mul (r := ∞) hinv
  have hunit : (∫ x, g x^2*‖χ x‖^2 ∂μcell) = 1 := by
    apply Eq.trans _ (Uniqueness.eigenbasis_integral_norm_sq E n)
    apply integral_congr_ae
    filter_upwards [hfloor] with x hx
    have hne := ((Real.sqrt_pos.mpr hd).trans_le hx).ne'
    simp only [χ,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]
    field_simp [hne]
  exact orbital_bound L κ hd hb hgb hbnd hχ hχB (sub_nonneg.mpr (hg.2.2.2.2.2 j n)) hunit.le he


/-- One normalized Γ ground for every orbital in every sampled fibre, with uniform ellipticity
and a mesh-independent polynomial spectral-gap estimate. -/
theorem selected_uniform_orbital_bound (L : Lattice) {β m M K p : ℝ} {P : (Cell → ℝ) → Prop}
    (hbox : SelectedGroundBox L β m M K p P) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∀ ρ lap : Cell → ℝ, IsLaplacian L ρ lap →
    (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
    ∀ {G}, 0 < G → ∀ v, P v → ∀ R : GridFDRep L β 0 v ρ G, ∃ i₀ g,
    IsCanonicalGridGround R i₀ g ∧ (∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) ∧
    ∀ j n,
      let κ := gridPoint G j
      let χ := fun x => (R.E κ).φ n x/(g x:ℂ)
      ∀ᵐ x ∂μcell, ‖χ x‖ ≤ orbitalBoundConst L d b*(1+((R.E κ).ε n-(R.E 0).ε i₀))^5 := by
  obtain ⟨d,hd,b,hb,H⟩ := selected_uniform_quotient L hbox
  refine ⟨d,hd,b,hb,?_⟩
  intro ρ lap hΔ hρ hK G hG v hv R
  obtain ⟨i₀,g,hg,hbnd,_⟩ := H ρ lap hΔ hρ hK hG v hv R
  refine ⟨i₀,g,hg,hbnd,fun j n => ?_⟩
  exact canonical_orbital_bound R hG (.of_forall fun x => (hρ x).2) hg hd hb hbnd j n

end ThermalCrystals.Interior

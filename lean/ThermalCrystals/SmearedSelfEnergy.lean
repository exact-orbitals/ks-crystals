module

public import ThermalCrystals.NeutralField
public import ThermalCrystals.Uniqueness.FourierModesCartesian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The self-energy of a smeared charge

The interaction of a smeared unit charge with a copy of it displaced by `v` decreases at most
quadratically in `v`, uniformly in the size of the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped NNReal ENNReal ContDiff ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Interacting

theorem summable_smear_translates (Λ : Lattice) (η : NeutralSmear) (u : Fin 3 → ℝ) :
    Summable (fun m : Fin 3 → ℤ => η.profile (fromCoord Λ (u + fun i => (m i : ℝ)))) := by
  let e : CoordVector ≃ₜ Phys := {
    toFun := fromCoord Λ, invFun := toCoord Λ
    left_inv := toCoord_fromCoord Λ, right_inv := fromCoord_toCoord Λ
    continuous_toFun := continuous_fromCoord Λ
    continuous_invFun := (Matrix.toLin' Λ.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous }
  have emb : IsClosedEmbedding (fun m : FourierMode => fun i => (m i : ℝ)) :=
    IsClosedEmbedding.piMap fun _ => Real.isClosedEmbedding_intCast
  have h := ((η.compact.comp_homeomorph e).comp_homeomorph (Homeomorph.addLeft u)).comp_isClosedEmbedding emb
  exact summable_of_hasFiniteSupport (h.isCompact.finite_of_discrete.subset (subset_tsupport _))

/-- The periodic sums of a smeared charge are bounded in `L²`, uniformly in the size of the
supercell. -/
theorem uniform_smear_square (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l), let S := Λ.supercell l hl
      (∫ θ, (periodizedSmear S η.profile θ)^2 ∂cellMeasure S) ≤ C := by
  have cont S := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  let f : C(Cell, ℝ) := ⟨periodizedSmear Λ η.profile, cont Λ⟩
  refine ⟨‖f‖, norm_nonneg _, fun l hl => ?_⟩
  let S := Λ.supercell l hl
  let p := periodizedSmear S η.profile
  have point (θ : Cell) : 0 ≤ p θ ∧ p θ ≤ ‖f‖ := by
    have onto : Function.Surjective toCell :=
      (IsOpenQuotientMap.piMap (fun _ : Fin 3 =>
        (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle))))).surjective
    obtain ⟨u, rfl⟩ := onto θ
    let v := fun i => (l : ℝ) * u i
    let g := fun m : FourierMode => η.profile (fromCoord Λ (v + fun i => (m i : ℝ)))
    let k := fun (m : FourierMode) i => (l : ℤ) * m i
    have inj : Function.Injective k := by
      intro m n h; funext i
      exact mul_left_cancel₀ (show (l : ℤ) ≠ 0 by omega) (congrFun h i)
    have eqn (m : FourierMode) : fromCoord S (u + fun i => (m i : ℝ)) =
        fromCoord Λ (v + fun i => ((k m i : ℤ) : ℝ)) := by
      ext i
      simp [fromCoord, S, Lattice.supercell, Matrix.mulVec, dotProduct, v, k,
        Fin.sum_univ_three]
      ring
    have ps : p (toCell u) = ∑' m, (g ∘ k) m := by
      rw [show p = periodizedSmear S η.profile from rfl, periodizedSmear_toCell]
      exact tsum_congr fun m => congrArg η.profile (eqn m)
    rw [ps]
    refine ⟨tsum_nonneg (fun _ => η.nonneg _), ?_⟩
    calc
      _ ≤ ∑' m, g m := tsum_comp_le_tsum_of_inj (summable_smear_translates Λ η v) (fun _ => η.nonneg _) inj
      _ = f (toCell v) := (periodizedSmear_toCell Λ η.profile v).symm
      _ ≤ ‖f‖ := (le_abs_self _).trans (f.norm_coe_le_norm _)
  have hp : Continuous p := cont S
  have hi : Integrable p (cellMeasure S) := hp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : (∫ θ, p θ ∂cellMeasure S) = 1 := (periodizedSmear_mass S η.smooth η.compact).trans η.mass
  calc
    _ ≤ ∫ θ, p θ * ‖f‖ ∂cellMeasure S := integral_mono
      ((hp.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) (hi.mul_const _)
      (fun θ => by rw [pow_two]; exact mul_le_mul_of_nonneg_left (point θ).2 (point θ).1)
    _ = ‖f‖ := by rw [integral_mul_const, hm, one_mul]

/-- The scalar product of the momentum of the mode `n` and `v`. -/
def momentumPhase (S : Lattice) (n : FourierMode) (v : Phys) := ∑ i, S.momentum 0 n i * v i

private theorem phase_sq (S : Lattice) (n : FourierMode) (v : Phys) :
    (momentumPhase S n v)^2 ≤ (-S.lapSymbol n)*‖v‖^2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S.momentum 0 n) (fun i => v i)
  have nv : (∑ i, (v i)^2) = ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  simpa [momentumPhase, Lattice.lapSymbol, Lattice.kin, nv] using cs

private theorem cosine_deficit (t : ℝ) : 1 - Real.cos t ≤ t^2 / 2 := by
  have he := Real.cos_two_mul_eq_one_sub (t/2)
  rw [show 2*(t/2) = t by ring] at he
  nlinarith [Real.sin_sq_le_sq (x := t/2)]

/-- The decrease of the self-interaction under the displacement `v`, as a Fourier series. -/
def selfInteractionDifference (S : Lattice) (η : NeutralSmear) (v : Phys) : ℝ :=
  let a := coeff (fun θ => (periodizedSmear S η.profile θ : ℂ))
  ∑' n : FourierMode, 4 * Real.pi * S.vol * ‖a n‖^2 * ((1-Real.cos (momentumPhase S n v)) / (-S.lapSymbol n))

theorem selfInteractionDifference_bounds (S : Lattice) (η : NeutralSmear) (v : Phys) :
    0 ≤ selfInteractionDifference S η v ∧ selfInteractionDifference S η v ≤
      2*Real.pi*‖v‖^2 * ∫ θ, (periodizedSmear S η.profile θ)^2 ∂cellMeasure S := by
  let p := periodizedSmear S η.profile
  let a := coeff (fun θ => (p θ : ℂ))
  have hc : Continuous (fun θ => (p θ : ℂ)) := Complex.continuous_ofReal.comp
    (continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact))
  have hp := parseval (hc.memLp_of_hasCompactSupport (p := 2) (μ := μcell) (.of_compactSpace _))
  let K := 2*Real.pi*S.vol*‖v‖^2
  have hv : 0 ≤ S.vol := abs_nonneg _
  have hn n : 0 ≤ -S.lapSymbol n := by unfold Lattice.lapSymbol; linarith [kin_nonneg S 0 n]
  let w := fun n : FourierMode => 4*Real.pi*S.vol*‖a n‖^2*((1-Real.cos (momentumPhase S n v))/(-S.lapSymbol n))
  have pos n : 0 ≤ w n := mul_nonneg (by positivity)
    (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hn n))
  have le n : w n ≤ K*‖a n‖^2 := by
    have h : (1-Real.cos (momentumPhase S n v))/(-S.lapSymbol n) ≤ ‖v‖^2/2 := by
      rcases (hn n).eq_or_lt with he|he
      · rw [← he, div_zero]; positivity
      · apply (div_le_iff₀ he).2
        linarith [cosine_deficit (momentumPhase S n v), phase_sq S n v]
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*Real.pi*S.vol*‖a n‖^2 by positivity)
    dsimp only [w, K]; linarith only [this]
  have major : Summable (fun n => K*‖a n‖^2) := hp.summable.mul_left K
  have mass : (∫ θ, p θ ^ 2 ∂cellMeasure S) = S.vol * (∫ θ, ‖(p θ : ℂ)‖^2 ∂μcell) := by
    rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal hv]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  refine ⟨tsum_nonneg pos, ((Summable.of_nonneg_of_le pos le major).tsum_le_tsum le major).trans_eq ?_⟩
  change (∑' n, K*‖a n‖^2) = 2*Real.pi*‖v‖^2*(∫ θ, p θ^2 ∂cellMeasure S)
  rw [tsum_mul_left, mass, ← hp.tsum_eq]
  dsimp [a, K]; ring

private theorem weighted_prod_integrable (G : Cell → ℝ) (hG : Integrable G μcell)
    (B : Cell × Cell → ℂ) (hB : Continuous B) :
    Integrable (fun p : Cell × Cell => (G p.2 : ℂ) * B p) (μcell.prod μcell) := by
  let _ : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have hg : Integrable (fun x => (G x : ℂ)) μcell := hG.ofReal
  have hg' : Integrable (fun p : Cell × Cell => (G p.2 : ℂ)) (μcell.prod μcell) :=
    hg.comp_snd μcell
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hB.continuousOn
  exact hg'.mul_bdd (g := B) (c := C) hB.aestronglyMeasurable
    (ae_of_all _ fun p => hC p (mem_univ p))

private theorem coeff_conv (G : Cell → ℝ) (hG : Integrable G μcell) (f : Cell → ℝ)
    (hf : Continuous f) (n : FourierMode) :
    coeff (fun x => ((∫ y, G y * f (x-y) ∂μcell : ℝ) : ℂ)) n =
      coeff (fun x => (G x : ℂ)) n * coeff (fun x => (f x : ℂ)) n := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let χ := UnitAddTorus.mFourier (-n)
  let P := fun (x y : Cell) => (G y : ℂ) * (χ x * (f (x-y) : ℂ))
  have hC : Continuous (fun p : Cell × Cell => χ p.1 * (f (p.1-p.2) : ℂ)) :=
    (χ.continuous.comp continuous_fst).mul (Complex.continuous_ofReal.comp (hf.comp (continuous_fst.sub continuous_snd)))
  have hi := weighted_prod_integrable G hG _ hC
  have hfub : (∫ x, ∫ y, P x y ∂μcell ∂μcell) = ∫ y, ∫ x, P x y ∂μcell ∂μcell :=
    integral_integral_swap (f := P) hi
  have inner_eq (x : Cell) : χ x * ((∫ y, G y * f (x-y) ∂μcell : ℝ) : ℂ) =
      ∫ y, P x y ∂μcell := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    congr 1; funext y; simp [P]; ring
  change (∫ x, χ x * _ ∂μcell) = _
  simp_rw [inner_eq]
  rw [hfub]
  have inn (y : Cell) : (∫ x, P x y ∂μcell) =
      (χ y * (G y : ℂ)) * coeff (fun x => (f x : ℂ)) n := by
    dsimp only [P]
    rw [integral_const_mul]
    change (G y : ℂ) * coeff (fun x => ((fun a : Cell => (f a : ℂ)) (x-y))) n = _
    rw [coeff_translate (fun a => (f a : ℂ)) y n]
    dsimp only [χ]
    ring
  simp_rw [inn, integral_mul_const]
  rfl

theorem pair_modes (f g : Cell → ℂ) (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell) :
    HasSum (fun n => conj (coeff f n) * coeff g n) (∫ x, conj (f x) * g x ∂μcell) := by
  have h := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin 3) (cellToLp hf) (cellToLp hg)
  have cv (F : Cell → ℂ) (hF : MemLp F 2 μcell) (n : FourierMode) :
      UnitAddTorus.mFourierCoeff (cellToLp hF : Cell → ℂ) n = coeff F n :=
    (mFourierCoeff_eq_coeff _ _).trans (coeff_congr_ae hF.coeFn_toLp n)
  change HasSum (fun n => conj (UnitAddTorus.mFourierCoeff (cellToLp hf : Cell → ℂ) n) *
    UnitAddTorus.mFourierCoeff (cellToLp hg : Cell → ℂ) n)
    (∫ x, conj (cellToLp hf x) * cellToLp hg x ∂μcell) at h
  simp only [cv] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [cellToLp, hx, hy]

/-- The interaction of a smeared unit charge with the same charge displaced by `v`. -/
def selfInteraction (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (v : Phys) : ℝ :=
  ∫ θ, periodizedSmear S η.profile (θ - toCell (toCoord S v)) *
    smearedPotential S G η [(1,0)] θ ∂cellMeasure S

private theorem phase_char (S : Lattice) (n : FourierMode) (v : Phys) :
    (UnitAddTorus.mFourier n (toCell (toCoord S v))).re = Real.cos (momentumPhase S n v) := by
  change (S.lift (fun θ => UnitAddTorus.mFourier n θ) v).re = _
  rw [Uniqueness.lift_mFourier_exp]
  have eqn : (∑ i, I * (S.momentum 0 n i : ℂ) * (v i : ℂ)) = (momentumPhase S n v : ℂ)*I := by
    simp [momentumPhase, Fin.sum_univ_three]; ring
  rw [eqn, Complex.exp_mul_I]; simp [← Complex.ofReal_cos]

/-- The Fourier coefficients of the potential of smeared charges are those of the charge density
times `4π/|p|²`, with the coefficient at zero removed. -/
theorem smearedPotential_fourier (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (n : Fin 3 → ℤ) :
    coeff (fun x => (smearedPotential S G η X x : ℂ)) n =
      ((if n = 0 then 0 else 4*Real.pi/(-S.lapSymbol n) : ℝ) : ℂ) *
        coeff (fun x => (smearedCharge S η X x : ℂ)) n := by
  let f := smearedCharge S η X
  have hf : Continuous f := continuous_of_isSmoothCell (smearedCharge_smooth S η X)
  have hv : 0 < S.vol := abs_pos.mpr S.det_ne_zero
  have prep (x : Cell) : smearedPotential S G η X x = S.vol * ∫ y, G y * f (x-y) ∂μcell := by
    rw [smearedPotential, cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal hv.le, smul_eq_mul]
  simp_rw [prep, Complex.ofReal_mul]
  have scalar (b : Cell → ℂ) : coeff (fun x => (S.vol : ℂ)*b x) n = (S.vol : ℂ)*coeff b n := by
    unfold coeff; rw [← integral_const_mul]; congr 1; funext x; ring
  rw [scalar, coeff_conv G hG.1 f hf, periodicGreen_coeff hG]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ite_false, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp [hv.ne']

private theorem self_modes (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (v : Phys) :
    let a := coeff (fun θ => (periodizedSmear S η.profile θ : ℂ))
    HasSum (fun n => S.vol * (if n = 0 then 0 else 4*Real.pi/(-S.lapSymbol n)) *
      ‖a n‖^2 * Real.cos (momentumPhase S n v)) (selfInteraction S G η v) := by
  let f := periodizedSmear S η.profile
  let p := smearedPotential S G η [(1,0)]
  let u := toCell (toCoord S v)
  let a := coeff (fun θ => (f θ : ℂ))
  have hf : Continuous f := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have hp : Continuous p := continuous_of_isSmoothCell (smearedPotential_contDiff S hG η [(1,0)])
  have hvol : 0 < S.vol := abs_pos.mpr S.det_ne_zero
  have phys (H : Cell → ℝ) : (∫ x, H x ∂cellMeasure S) = S.vol * ∫ x, H x ∂μcell := by
    rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal hvol.le, smul_eq_mul]
  have cp (n : FourierMode) : coeff (fun x => (p x : ℂ)) n =
      ((if n = 0 then 0 else 4*Real.pi/(-S.lapSymbol n) : ℝ) : ℂ) * a n := by
    simpa [p, a, f, smearedCharge] using smearedPotential_fourier S hG η [(1,0)] n
  have h := pair_modes (fun x => (f (x-u) : ℂ)) (fun x => (p x : ℂ))
    ((Complex.continuous_ofReal.comp (hf.comp (continuous_id.sub continuous_const))).memLp_of_hasCompactSupport (.of_compactSpace _))
    ((Complex.continuous_ofReal.comp hp).memLp_of_hasCompactSupport (.of_compactSpace _))
  have shifted (n : FourierMode) : coeff (fun x => (f (x-u) : ℂ)) n = UnitAddTorus.mFourier (-n) u * a n :=
    coeff_translate (fun x => (f x : ℂ)) u n
  simp only [shifted, cp, map_mul, UnitAddTorus.mFourier_neg, conj_conj] at h
  have hr := (Complex.hasSum_re h).mul_left S.vol
  have realpair : S.vol * (∫ x, conj ((f (x-u) : ℝ) : ℂ) * (p x : ℂ) ∂μcell).re =
      selfInteraction S G η v := by
    unfold selfInteraction
    rw [phys]
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]
    rfl
  rw [← realpair]
  apply hr.congr_fun
  intro n
  let q : ℝ := if n = 0 then 0 else 4*Real.pi/(-S.lapSymbol n)
  have he : UnitAddTorus.mFourier n u * conj (a n) * ((q : ℂ) * a n) =
      (((q * ‖a n‖^2 : ℝ) : ℂ)) * UnitAddTorus.mFourier n u := by
    rw [Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    ring
  change S.vol * q * ‖a n‖^2 * Real.cos (momentumPhase S n v) =
    S.vol * (UnitAddTorus.mFourier n u * conj (a n) * ((q : ℂ)*a n)).re
  rw [he, Complex.re_ofReal_mul, phase_char]; ring

theorem selfInteraction_drop (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (v : Phys) :
    selfInteraction S G η 0 - selfInteraction S G η v = selfInteractionDifference S η v := by
  symm
  apply HasSum.tsum_eq
  apply ((self_modes S hG η 0).sub (self_modes S hG η v)).congr_fun
  intro n
  by_cases hn : n = 0
  · subst n; simp [momentumPhase, Lattice.lapSymbol, Lattice.kin, Lattice.momentum, Matrix.mulVec, dotProduct]
  · simp only [hn, ite_false, momentumPhase, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, Real.cos_zero, mul_one]
    ring

/-- The self-interaction changes by at most `C |v|²` under the displacement `v`, with one constant
for all supercells. -/
theorem uniform_restoredSelf_drop (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l) G, IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ v, |selfInteraction (Λ.supercell l hl) G η 0 - selfInteraction (Λ.supercell l hl) G η v| ≤ C*‖v‖^2 := by
  obtain ⟨A, hA, hbound⟩ := uniform_smear_square Λ η
  refine ⟨2*Real.pi*A, by positivity, fun l hl G hG v => ?_⟩
  rw [selfInteraction_drop _ hG]
  obtain ⟨hn, hb⟩ := selfInteractionDifference_bounds (Λ.supercell l hl) η v
  rw [abs_of_nonneg hn]
  calc
    _ ≤ _ := hb
    _ ≤ 2*Real.pi*‖v‖^2*A := mul_le_mul_of_nonneg_left (hbound l hl) (by positivity)
    _ = _ := by ring

end ThermalCrystals.Interacting

import ThermalCrystals.RestoredWardField
import ThermalCrystals.UniformSelfSource
import ThermalCrystals.CutoffCalculus

/-! # Dirichlet energy of the actual neutral Gibbs configuration -/
noncomputable section
open MeasureTheory Set Complex
open scoped ContDiff Laplacian InnerProductSpace ENNReal
namespace ThermalCrystals.PhysicalBoundary

private theorem lift_smooth (S : Lattice) {p : Cell → ℝ} (hp : IsSmoothCell p) :
    ContDiff ℝ ∞ (S.lift p) := by
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  exact hp.comp T.contDiff

private theorem physical_onto (S : Lattice) :
    Function.Surjective (fun v => toCell (toCoord S v)) := by
  have onto : Function.Surjective toCell :=
    (IsOpenQuotientMap.piMap fun _ : Fin 3 =>
      (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective
  intro θ
  obtain ⟨a,rfl⟩ := onto θ
  exact ⟨fromCoord S a, congrArg toCell (toCoord_fromCoord S a)⟩

private theorem smooth_negLap (S : Lattice) (f : Cell → ℝ) (hf : IsSmoothCell f) :
    ∃ g : C(Cell, ℂ), (∀ v, S.lift g v = ((-Δ (S.lift f) v : ℝ) : ℂ)) ∧
    ∀ n, coeff g n = ((-S.lapSymbol n : ℝ) : ℂ) * coeff (fun θ => (f θ : ℂ)) n := by
  let F : C(Cell, ℂ) := ⟨fun θ => (f θ : ℂ), Complex.continuous_ofReal.comp (continuous_of_isSmoothCell hf)⟩
  obtain ⟨g,hg,hm⟩ := periodicGreen_smooth_laplacian S F (Complex.ofRealCLM.contDiff.comp hf)
  refine ⟨g,fun v => ?_,hm⟩
  rw [hg]
  have hs : ContDiffAt ℝ 2 (S.lift f) v := ((lift_smooth S hf).of_le (by simp)).contDiffAt
  change -(Δ (Complex.ofRealCLM ∘ S.lift f) v) = _
  rw [hs.laplacian_CLM_comp_left]
  simp

private theorem multiplier_ne (S : Lattice) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    S.lapSymbol n ≠ 0 := by
  intro hz
  have hs : (∑ i, (S.momentum 0 n i)^2) = 0 := by
    unfold Lattice.lapSymbol Lattice.kin at hz
    linarith
  have hn' : (Matrix.transpose S.A⁻¹).mulVec (fun i => (n i : ℝ)) = 0 := by
    funext i
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (S.momentum 0 n j))).mp hs i
      (Finset.mem_univ _)
    simpa [Lattice.momentum, Real.pi_ne_zero] using sq_eq_zero_iff.mp hm
  have h := congrArg (Matrix.transpose S.A).mulVec hn'
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ S.det_ne_zero.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  apply hn
  funext i
  have hi : (n i : ℝ) = 0 := congrFun h i
  exact_mod_cast hi

private theorem cell_integral_eq (S : Lattice) (f : Cell → ℝ) :
    (∫ θ, f θ ∂cellMeasure S) = S.vol * ∫ θ, f θ ∂μcell := by
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ S.vol from abs_nonneg _), smul_eq_mul]

private theorem continuous_eq_of_coeff {f g : Cell → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n, coeff f n = coeff g n) : f = g := by
  have hf2 := hf.memLp_of_hasCompactSupport (p := 2) (μ := μcell) (.of_compactSpace _)
  have hg2 := hg.memLp_of_hasCompactSupport (p := 2) (μ := μcell) (.of_compactSpace _)
  have lp : cellToLp hf2 = cellToLp hg2 := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext n
    simpa only [← coeff_eq_repr] using h n
  have ae := hf2.coeFn_toLp.symm.trans (lp ▸ hg2.coeFn_toLp : (cellToLp hf2 : Cell → ℂ) =ᵐ[μcell] g)
  let _ : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  exact Measure.eq_of_ae_eq ae hf hg

/-- Two smooth periodic potentials with the same mean and physical Laplacian coincide. -/
theorem smooth_poisson_unique (S : Lattice) {f g : Cell → ℝ} (hf : IsSmoothCell f)
    (hg : IsSmoothCell g) (hm : (∫ θ, f θ ∂μcell) = ∫ θ, g θ ∂μcell)
    (he : ∀ v, -(Δ (S.lift f) v) = -(Δ (S.lift g) v)) : f = g := by
  obtain ⟨F, hF, mF⟩ := smooth_negLap S f hf
  obtain ⟨G, hG, mG⟩ := smooth_negLap S g hg
  have eqn : F = G := by
    ext θ
    obtain ⟨v,rfl⟩ := physical_onto S θ
    exact (hF v).trans ((congrArg Complex.ofReal (he v)).trans (hG v).symm)
  have eqc := continuous_eq_of_coeff (Complex.continuous_ofReal.comp (continuous_of_isSmoothCell hf))
    (Complex.continuous_ofReal.comp (continuous_of_isSmoothCell hg)) (fun n => by
      by_cases h : n = 0
      · subst n
        simpa [coeff, UnitAddTorus.mFourier_zero, integral_complex_ofReal] using congrArg Complex.ofReal hm
      · have k := (mF n).symm.trans ((congrArg (fun u : C(Cell, ℂ) => coeff u n) eqn).trans (mG n))
        exact mul_left_cancel₀ (by exact_mod_cast neg_ne_zero.mpr (multiplier_ne S h)) k)
  funext θ
  exact Complex.ofReal_injective (congrFun eqc θ)

/-- Poisson removes exactly the constant background, including for the clamped nuclear list alone. -/
theorem smearedPoisson_centered {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (v : Phys) :
    -(Δ (S.lift (smearedPotential S G η X)) v) =
      4*Real.pi*(S.lift (smearedCharge S η X) v - ∫ θ, smearedCharge S η X θ ∂μcell) := by
  let ρ := smearedCharge S η X
  let p := smearedPotential S G η X
  have hρ := continuous_of_isSmoothCell (smearedCharge_smooth S η X)
  obtain ⟨g,physical,modes⟩ := smooth_negLap S p (smearedPotential_contDiff S hG η X)
  let m := ∫ θ, ρ θ ∂μcell
  let q := fun θ => ((4*Real.pi*(ρ θ-m) : ℝ) : ℂ)
  have hq : Continuous q := Complex.continuous_ofReal.comp (continuous_const.mul (hρ.sub continuous_const))
  have h₀ : coeff (fun θ => (ρ θ : ℂ)) 0 = (m : ℂ) := by
    simp [coeff, UnitAddTorus.mFourier_zero, integral_complex_ofReal, m]
  have equal (n) : coeff g n = coeff q n := by
    let χ := UnitAddTorus.mFourier (-n)
    have hi : Integrable (fun θ => χ θ * (ρ θ : ℂ)) μcell :=
      (χ.continuous.mul (Complex.continuous_ofReal.comp hρ)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hj := (χ.continuous.integrable_of_hasCompactSupport (μ := μcell) (.of_compactSpace _)).mul_const (m : ℂ)
    have mass : (∫ θ, χ θ ∂μcell) = if n = 0 then 1 else 0 := by
      simpa [χ, coeff, UnitAddTorus.mFourier_zero] using coeff_mFourier 0 n
    have scalar : coeff q n = ((4*Real.pi : ℝ) : ℂ) *
        (coeff (fun θ => (ρ θ : ℂ)) n - (if n = 0 then 1 else 0)*(m : ℂ)) := by
      have point θ : χ θ * q θ = ((4*Real.pi : ℝ) : ℂ) *
          (χ θ*(ρ θ : ℂ) - χ θ*(m : ℂ)) := by dsimp [q]; push_cast; ring
      change (∫ θ, χ θ*q θ ∂μcell) = _
      simp_rw [point]
      rw [integral_const_mul, integral_sub hi hj, integral_mul_const, mass]
      rfl
    rw [scalar, modes, smearedPotential_fourier S hG η X]
    by_cases hn : n = 0
    · subst n
      simp [h₀]
    · simp only [hn, ite_false, zero_mul, sub_zero, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      field_simp [multiplier_ne S hn]
  have h := congrFun (continuous_eq_of_coeff g.continuous hq equal) (toCell (toCoord S v))
  change S.lift g v = _ at h
  rw [physical] at h
  exact Complex.ofReal_injective h

/-- For a neutral configuration the physical background is zero. -/
theorem smearedPoisson {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (neutral : (X.map Prod.fst).sum = 0) (v : Phys) :
    -(Δ (S.lift (smearedPotential S G η X)) v) =
      4*Real.pi*S.lift (smearedCharge S η X) v := by
  have h := smearedCharge_integral_eq_zero S η X neutral
  rw [cell_integral_eq] at h
  have hm := (mul_eq_zero.mp h).resolve_left (abs_ne_zero.mpr S.det_ne_zero)
  simpa only [hm, sub_zero] using smearedPoisson_centered hG η X v

/-- A charged list has the same Dirichlet pairing as a neutral one. The
constant background from the periodic Poisson equation pairs to zero against
the mean-zero physical potential. -/
theorem dirichletFieldEnergy_list (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) :
    (∫ θ, ‖neutralField S G η X θ‖^2 ∂cellMeasure S) =
      4 * Real.pi * ∫ θ, smearedCharge S η X θ * smearedPotential S G η X θ ∂cellMeasure S := by
  let p := smearedPotential S G η X
  let ρ := smearedCharge S η X
  let e := fun θ => ‖neutralField S G η X θ‖^2
  have hp := smearedPotential_contDiff S hG η X
  have hρ := continuous_of_isSmoothCell (smearedCharge_smooth S η X)
  have hi : Integrable (fun θ => ρ θ * p θ) μcell :=
    (hρ.mul (continuous_of_isSmoothCell hp)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hei : Integrable e μcell :=
    ((neutralField_continuous S hG η X).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨g,physical,modes⟩ := smooth_negLap S (p*p) (hp.mul hp)
  have mean := congrArg Complex.re (modes 0)
  have hz : (∫ θ, (g θ).re ∂μcell) = 0 := by
    change (∫ θ, RCLike.re (g θ) ∂μcell) = _
    rw [integral_re (μ := μcell) (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simpa [coeff, UnitAddTorus.mFourier_zero, Lattice.lapSymbol, Lattice.kin, Lattice.momentum,
      Matrix.mulVec, dotProduct] using mean
  let m := ∫ θ, ρ θ ∂μcell
  have hpi : Integrable p μcell := (continuous_of_isSmoothCell hp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have pmean := smearedPotential_mean_zero S hG η X
  rw [cell_integral_eq] at pmean
  have zeroMean : (∫ θ, p θ ∂μcell) = 0 := (mul_eq_zero.mp pmean).resolve_left (abs_ne_zero.mpr S.det_ne_zero)
  have hcent : Integrable (fun θ => ρ θ*p θ-m*p θ) μcell := hi.sub (hpi.const_mul m)
  have point (θ : Cell) : (g θ).re = (8*Real.pi)*(ρ θ*p θ-m*p θ) - 2*e θ := by
    obtain ⟨v,rfl⟩ := physical_onto S θ
    have grad := smeared_chart_gradient S hG η X 0 v
    simp only [zero_add] at grad
    change gradient (S.lift p) v = _ at grad
    have normEq := congrArg (fun w : Phys => ‖w‖^2) grad
    simp only [norm_neg] at normEq
    have poisson := smearedPoisson_centered hG η X v
    have test := congrArg Complex.re (physical v)
    change (g (toCell (toCoord S v))).re = -(Δ (S.lift p * S.lift p) v) at test
    rw [AdjointCoulomb.laplacian_mul (lift_smooth S hp) (lift_smooth S hp), real_inner_self_eq_norm_sq, normEq] at test
    change -(Δ (S.lift p) v) = 4*Real.pi*(ρ (toCell (toCoord S v))-m) at poisson
    change _ = 8*Real.pi*(ρ _ * S.lift p v-m*S.lift p v) - 2*e _
    dsimp only [e]
    linear_combination test + 2 * S.lift p v * poisson
  simp_rw [point] at hz
  rw [integral_sub (hcent.const_mul _) (hei.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub hi (hpi.const_mul m),integral_const_mul,zeroMean,mul_zero,sub_zero] at hz
  rw [cell_integral_eq,cell_integral_eq]
  change S.vol * (∫ θ, e θ ∂μcell) = 4*Real.pi*(S.vol * ∫ θ, ρ θ*p θ ∂μcell)
  linear_combination -(S.vol/2)*hz

/-- The electrostatic field in the Gibbs chart has precisely its physical
Dirichlet energy; the charge-potential pairing includes the self terms. -/
theorem GibbsCell.dirichletFieldEnergy {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear) (x : SectorConfig (M.q*l^3)) :
    let S := Λ.supercell l hl
    let X := chargeList M hl x
    (∫ θ, ‖neutralField S B.green η X θ‖^2 ∂cellMeasure S) =
      4 * Real.pi * ∫ θ, smearedCharge S η X θ * smearedPotential S B.green η X θ ∂cellMeasure S :=
  dirichletFieldEnergy_list _ B.green_eq η _

/-- The intensive thermal estimate used by the count-shell
bound. The physical collar, temperature, motif and smear are fixed before
choosing the constant; the bound covers every supercell and chart center. -/
def UniformGibbsCollarEnergy (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ)
    (η : NeutralSmear) (O : Set Phys) : Prop :=
  ∃ D : NNReal, ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl) (a : Fin 3 → ℝ),
    (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy O (fullSmearChart B η x a))
      ∂B.configurationLaw) ≤ (D : ℝ≥0∞)

end ThermalCrystals.PhysicalBoundary

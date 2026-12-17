import ThermalCrystals.Ground.OneHoleP4DensityMoment
import ThermalCrystals.Ground.OneHoleP4GaussAbsorption
import ThermalCrystals.Ground.LocalNeutralityGauss
import ThermalCrystals.GibbsFieldProfile

/-! # Spatial fourth moment of the electronic field, conditional on its quartic tests -/

noncomputable section

open MeasureTheory
open scoped Laplacian ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport
open private continuous_electron_field from ThermalCrystals.GibbsFieldProfile
open private smearedCharge_mean from ThermalCrystals.Ground.LocalNeutralityGauss
open private descend_derivative from ThermalCrystals.PeriodicGreenSymbol

/-- The actual electronic jellium equation has uniform positive
background (M.q / Λ.vol) after the zero mode is removed. -/
theorem p4_electron_poisson_centered {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) (q : SectorConfig (M.q*l^3)) (z : Phys) :
    let S := Λ.supercell l hl;
    -(Δ (S.lift (smearedPotential S E.cell.green η (electronCharges q))) z) =
      4*Real.pi * ((M.q : ℝ)/Λ.vol - p4ElectronDensity S η z q) := by
  intro S
  have H := smearedPoisson_centered E.cell.green_eq η (electronCharges q) z
  have hm : (∫ θ, smearedCharge S η (electronCharges q) θ ∂μcell) = -(M.q : ℝ)/Λ.vol := by
    rw [smearedCharge_mean]
    have hsum : ((electronCharges q).map Prod.fst).sum = -((M.q*l^3 : ℕ) : ℝ) := by
      simp [electronCharges, List.map_ofFn, List.sum_ofFn]
    rw [hsum, supercell_volume]
    push_cast
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    field_simp
  change -(Δ (S.lift (smearedPotential S E.cell.green η (electronCharges q))) z) =
    4*Real.pi * (smearedCharge S η (electronCharges q) (greenProjection S z) - _) at H
  rw [hm, p4_electron_density_neg_charge] at H
  exact H.trans (by ring)

/-- Each physical directional derivative of a smooth periodic real
test descends to a smooth periodic test with zero Haar mean. -/
theorem p4_periodic_test_partial (S : Lattice) (v : Phys) (f : C(Cell, ℝ))
    (hf : ContDiff ℝ ∞ (S.lift f)) :
    ∃ d : C(Cell, ℝ), ContDiff ℝ ∞ (S.lift d) ∧
      (∀ x, S.lift d x = fderiv ℝ (S.lift f) x v) ∧ (∫ θ, d θ ∂μcell) = 0 := by
  let fc : C(Cell, ℂ) := ⟨fun θ => (f θ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hfc : ContDiff ℝ ∞ (S.lift fc) := Complex.ofRealCLM.contDiff.comp hf
  obtain ⟨dc, hdc, hread⟩ := descend_derivative S v fc hfc
  have hzero := mean_derivative_zero S v fc dc (hfc.differentiable (by simp)) (fun x => (hread x).symm)
  let d : C(Cell, ℝ) := ⟨fun θ => (dc θ).re, Complex.continuous_re.comp dc.continuous⟩
  refine ⟨d, Complex.reCLM.contDiff.comp hdc, ?_, ?_⟩
  · intro x
    have hcast : fderiv ℝ (S.lift fc) x v = ((fderiv ℝ (S.lift f) x v : ℝ) : ℂ) :=
      congrArg (fun L : Phys →L[ℝ] ℂ => L v)
        ((Complex.ofRealCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv)
    change (S.lift dc x).re = _
    rw [hread, hcast, Complex.ofReal_re]
  · change (∫ θ, RCLike.re (dc θ) ∂μcell) = 0
    rw [integral_re (dc.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
      hzero]
    rfl

/-- Cartesian integration by parts with no boundary term on the reduced
torus, in exactly the Haar normalization used by the quartic tests. -/
theorem p4_periodic_test_ibp (S : Lattice) (v : Phys) (f g df dg : C(Cell, ℝ))
    (hf : ContDiff ℝ ∞ (S.lift f)) (hg : ContDiff ℝ ∞ (S.lift g))
    (hdf : ∀ x, S.lift df x = fderiv ℝ (S.lift f) x v)
    (hdg : ∀ x, S.lift dg x = fderiv ℝ (S.lift g) x v) :
    (∫ θ, f θ * dg θ ∂μcell) = -(∫ θ, df θ * g θ ∂μcell) := by
  let fg : C(Cell, ℝ) := ⟨fun θ => f θ * g θ, f.continuous.mul g.continuous⟩
  obtain ⟨d, _, hd, hzero⟩ := p4_periodic_test_partial S v fg (hf.mul hg)
  have he (θ : Cell) : d θ = df θ * g θ + f θ * dg θ := by
    obtain ⟨x, rfl⟩ := green_proj_surj S θ
    change S.lift d x = S.lift df x * S.lift g x + S.lift f x * S.lift dg x
    rw [hd, hdf, hdg]
    change fderiv ℝ (fun y => S.lift f y * S.lift g y) x v = _
    rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [he] at hzero
  have hdfg : Integrable (fun θ => df θ * g θ) μcell :=
    (df.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfdg : Integrable (fun θ => f θ * dg θ) μcell :=
    (f.continuous.mul dg.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add hdfg hfdg] at hzero
  linarith

/-- Actual spatial and ground-law fourth moment, conditional only on the
configuration-wise quartic spatial Gauss inequality. The hypothesis is
for the electronic field and density in the same fixed small smear. -/
theorem oneHole_even_electron_integrated_of_gauss (pwr : ℕ) {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {δ b : ℝ} (hη : GreenSmear b η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hbδ : 2*b ≤ δ) (G : ℝ) (hG : 0 ≤ G) (Lg : ℕ)
    (hGauss : ∀ l (hl : 1 ≤ l), Lg ≤ l → ∀ (E : GroundCell M l hl) (q : SectorConfig (M.q*l^3)),
      let S := Λ.supercell l hl;
      let F := fun θ => ‖neutralField S E.cell.green η (electronCharges q) θ‖^(2*pwr+4);
      let n := fun θ => ∑ i, periodizedSmear S η.profile (θ - (q i).1);
      (∫ θ, F θ ∂μcell) ≤ G * ∫ θ, n θ ^ 2 * F θ ∂μcell) :
    ∃ C ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl),
      (∫ θ, ∫ q, ‖neutralField (Λ.supercell l hl) E.cell.green η
        (electronCharges q) θ‖^(2*pwr+4) ∂E.configurationLaw ∂μcell) ≤ C := by
  let ε : ℝ := 1/(2*(1+G))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨H, hH, L, hY⟩ := oneHole_even_ground_density_young pwr M η hη hδ hsep hbδ ε hε
  refine ⟨2*G*H, by positivity, max L Lg, ?_⟩
  intro l hl hL E
  let S := Λ.supercell l hl
  let Q := SectorConfig (M.q*l^3)
  let F (θ : Cell) (q : Q) := ‖neutralField S E.cell.green η (electronCharges q) θ‖^(2*pwr+4)
  let n (θ : Cell) (q : Q) := ∑ i, periodizedSmear S η.profile (θ - (q i).1)
  let N (θ : Cell) (q : Q) := n θ q ^ 2 * F θ q
  have hfield : Continuous (fun p : Cell × Q =>
      neutralField S E.cell.green η (electronCharges p.2) p.1) := by
    simpa only [electronCharges, List.map_ofFn, Function.comp_def, id_eq] using
      continuous_electron_field S E.cell.green_eq η (List.ofFn (id : Fin (M.q*l^3) → _))
  have hF : Continuous (Function.uncurry F) := hfield.norm.pow (2*pwr+4)
  have hn : Continuous (Function.uncurry n) := continuous_finsetSum _ fun i _ =>
    (continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)).comp
      (continuous_fst.sub (continuous_fst.comp ((continuous_apply i).comp continuous_snd)))
  have hN : Continuous (Function.uncurry N) := (hn.pow 2).mul hF
  refine p4_gauss_absorb_mixture μcell E.configurationLaw F N
    (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hN.integrable_of_hasCompactSupport (.of_compactSpace _)) G H hG hH
    (hGauss l hl ((le_max_right _ _).trans hL) E) fun θ => ?_
  have h := hY l hl ((le_max_left _ _).trans hL) E (chartPoint S 0 θ)
  change (∫ q, N (cellPoint S (chartPoint S 0 θ)) q ∂E.configurationLaw) ≤
    ε * (∫ q, F (cellPoint S (chartPoint S 0 θ)) q ∂E.configurationLaw) + H at h
  rwa [cellPoint_chartPoint] at h

end ThermalCrystals.Ground

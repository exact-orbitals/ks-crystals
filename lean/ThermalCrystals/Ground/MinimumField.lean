import ThermalCrystals.Ground.TransportObjects
import ThermalCrystals.PhysicalSpectatorW2GreenBase
import ThermalCrystals.QuotientLocalGauge

/-!
# Signed transport: the minimum-field principle on the supercell torus

Part B of the signed transport block. For a supercell lattice `S`, a periodic Green
function `G`, a smear `η` and a signed charge list `X`:

* `WeakDivergence S F ρ`: the field `F` has weak divergence `4π ρ` modulo a constant
  background, tested on every nonzero Fourier mode;
* `neutralField_weakDivergence` (B1): the library field `neutralField S G η X` has weak
  divergence `4π` times its smeared charge;
* `minimumField` (B2): among all square-integrable fields with that weak divergence, the
  library field has the least `L²` norm;
* `smearEnergy_le` (B3): the same for the electron-only energy `smearEnergy`;
* `weakDivergence_iff_chart` (B4): the Fourier statement is equivalent to testing the periodic
  lift of `F` against the gradient of every lifted nonconstant character on one fundamental
  chart region.

Proof of B2. The components of the library field have Fourier coefficients
`-(i k_j(m)) φ̂(m)` (`neutralField_coeff`). Polarized Parseval then gives, for every admissible
`F`, `∫ ⟪E, F⟫ = ∑_m conj (φ̂(m)) 4π ρ̂(m)`: the right side does not depend on `F`
(`field_pairing_modes`). Taking `F = E` gives `∫ ⟪E, F⟫ = ∫ ‖E‖²`, and
`0 ≤ ∫ ‖E - F‖² = ∫ ‖F‖² - ∫ ‖E‖²`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

/-- `F` has weak divergence `4π ρ` modulo a constant background: for every nonzero Fourier mode
`m`, `∑_j i k_j(m) F̂_j(m) = 4π ρ̂(m)` with `k(m) = S.momentum 0 m`. Equivalently
`∫ ∇ē_m · F = -4π ∫ ē_m ρ` for every nonconstant character. The zero mode is not tested, so `ρ`
may have any mean and `F` any mean. -/
def WeakDivergence (S : Lattice) (F : Cell → Phys) (ρ : Cell → ℝ) : Prop :=
  ∀ m : Fin 3 → ℤ, m ≠ 0 →
    ∑ j, (Complex.I * (S.momentum 0 m j : ℂ)) * coeff (fun θ => ((F θ j : ℝ) : ℂ)) m =
      ((4 * Real.pi : ℝ) : ℂ) * coeff (fun θ => (ρ θ : ℂ)) m

/-! ## Fourier coefficients of the library field -/

private theorem neg_lapSymbol_eq (S : Lattice) (m : Fin 3 → ℤ) :
    -S.lapSymbol m = ∑ j, S.momentum 0 m j ^ 2 := by
  unfold Lattice.lapSymbol Lattice.kin
  ring

private theorem lapSymbol_ne (S : Lattice) {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    S.lapSymbol m ≠ 0 := by
  intro hz
  have hs : (∑ i, (S.momentum 0 m i) ^ 2) = 0 := by
    rw [← neg_lapSymbol_eq, hz, neg_zero]
  have hm' : (Matrix.transpose S.A⁻¹).mulVec (fun i => (m i : ℝ)) = 0 := by
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (S.momentum 0 m j))).mp hs i (Finset.mem_univ _)
    simpa [Lattice.momentum, Real.pi_ne_zero] using sq_eq_zero_iff.mp hi
  have h := congrArg (Matrix.transpose S.A).mulVec hm'
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ S.det_ne_zero.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  apply hm
  funext i
  have hi : (m i : ℝ) = 0 := congrFun h i
  exact_mod_cast hi

private theorem momentum_neg (S : Lattice) (m : Fin 3 → ℤ) :
    S.momentum 0 (-m) = -S.momentum 0 m := by
  funext i
  simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- The `j`-th component of the library field has Fourier coefficients `-(i k_j(m)) φ̂(m)`,
where `φ` is the smeared potential: the field is `-∇φ` in physical coordinates. -/
private theorem neutralField_coeff (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (j : Fin 3) (m : Fin 3 → ℤ) :
    coeff (fun θ => ((neutralField S G η X θ j : ℝ) : ℂ)) m =
      -((Complex.I * (S.momentum 0 m j : ℂ)) *
        coeff (fun θ => (smearedPotential S G η X θ : ℂ)) m) := by
  have hp : Continuous (smearedPotential S G η X) :=
    continuous_of_isSmoothCell (smearedPotential_contDiff S hG η X)
  have hE : Continuous (neutralField S G η X) := neutralField_continuous S hG η X
  let φ : C(Cell, ℂ) :=
    ⟨fun θ => (smearedPotential S G η X θ : ℂ), Complex.continuous_ofReal.comp hp⟩
  let d : C(Cell, ℂ) := ⟨fun θ => -((neutralField S G η X θ j : ℝ) : ℂ),
    (Complex.continuous_ofReal.comp
      ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Phys →L[ℝ] ℝ).continuous.comp hE)).neg⟩
  have hsm : ContDiff ℝ ∞ (smearChart S G η X 0) := smearChart_contDiff S hG η X 0
  have hlift : S.lift (⇑φ) = fun x => ((smearChart S G η X 0 x : ℝ) : ℂ) := by
    funext x
    change ((smearedPotential S G η X (toCell (toCoord S x)) : ℝ) : ℂ) =
      ((smearedPotential S G η X (toCell (0 + toCoord S x)) : ℝ) : ℂ)
    rw [zero_add]
  have hφ : ContDiff ℝ ∞ (S.lift (⇑φ)) := by
    rw [hlift]
    exact Complex.ofRealCLM.contDiff.comp hsm
  have hd : ∀ x, S.lift (⇑d) x = fderiv ℝ (S.lift (⇑φ)) x (EuclideanSpace.single j 1) := by
    intro x
    have hdiff : DifferentiableAt ℝ (smearChart S G η X 0) x := hsm.differentiable (by simp) x
    have hc : HasFDerivAt (fun y => ((smearChart S G η X 0 y : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (smearChart S G η X 0) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hdiff.hasFDerivAt
    have hinner : fderiv ℝ (smearChart S G η X 0) x (EuclideanSpace.single j 1) =
        -(neutralField S G η X (toCell (toCoord S x)) j) := by
      rw [← inner_gradient_left]
      change inner ℝ (gradient (fun r => smearedPotential S G η X (toCell (0 + toCoord S r))) x)
        (EuclideanSpace.single j 1) = _
      rw [smeared_chart_gradient S hG η X 0 x, zero_add, EuclideanSpace.inner_single_right]
      simp
    rw [hlift, hc.fderiv]
    change -((neutralField S G η X (toCell (toCoord S x)) j : ℝ) : ℂ) =
      ((fderiv ℝ (smearChart S G η X 0) x (EuclideanSpace.single j 1) : ℝ) : ℂ)
    rw [hinner, Complex.ofReal_neg]
  have h := periodicGreen_direction_coeff S j φ d hφ hd m
  have hneg : coeff (⇑d) m = -coeff (fun θ => ((neutralField S G η X θ j : ℝ) : ℂ)) m := by
    unfold coeff
    rw [← integral_neg]
    congr 1
    funext θ
    change _ * -((neutralField S G η X θ j : ℝ) : ℂ) = _
    ring
  rw [hneg] at h
  rw [← neg_eq_iff_eq_neg]
  exact h

/-- **(B1)** The library field of a charge list has weak divergence `4π` times its smeared
charge. -/
theorem neutralField_weakDivergence (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) :
    WeakDivergence S (neutralField S G η X) (smearedCharge S η X) := by
  intro m hm
  simp_rw [neutralField_coeff S hG η X]
  rw [smearedPotential_fourier S hG η X m]
  simp only [hm, ↓reduceIte]
  have hlap : ((-S.lapSymbol m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (lapSymbol_ne S hm))
  have hsum : (∑ j, ((S.momentum 0 m j : ℝ) : ℂ) ^ 2) = ((-S.lapSymbol m : ℝ) : ℂ) := by
    rw [neg_lapSymbol_eq]
    push_cast
    rfl
  have hI := Complex.I_sq
  have hterm (j : Fin 3) (z : ℂ) :
      Complex.I * (S.momentum 0 m j : ℂ) * -(Complex.I * (S.momentum 0 m j : ℂ) * z) =
        ((S.momentum 0 m j : ℝ) : ℂ) ^ 2 * z := by
    linear_combination -((S.momentum 0 m j : ℝ) : ℂ) ^ 2 * z * hI
  simp_rw [hterm]
  rw [← Finset.sum_mul, hsum, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_div]
  field_simp

/-! ## Parseval for the pairing with the library field -/

/-- Polarized Parseval on the cell. -/
private theorem pair_modes (f g : Cell → ℂ) (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell) :
    HasSum (fun n => conj (coeff f n) * coeff g n) (∫ x, conj (f x) * g x ∂μcell) := by
  have h := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin 3) (cellToLp hf) (cellToLp hg)
  have cv (F : Cell → ℂ) (hF : MemLp F 2 μcell) (n : Fin 3 → ℤ) :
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

private theorem memLp_component_real {F : Cell → Phys} (hF : MemLp F 2 μcell) (j : Fin 3) :
    MemLp (fun θ => F θ j) 2 μcell :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Phys →L[ℝ] ℝ).comp_memLp' hF

private theorem memLp_component {F : Cell → Phys} (hF : MemLp F 2 μcell) (j : Fin 3) :
    MemLp (fun θ => ((F θ j : ℝ) : ℂ)) 2 μcell :=
  (memLp_component_real hF j).ofReal

private theorem neutralField_memLp (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) : MemLp (neutralField S G η X) 2 μcell :=
  (neutralField_continuous S hG η X).memLp_of_hasCompactSupport (.of_compactSpace _)

/-- The mode sum of the pairing of the library field with an admissible field does not depend on
the field: it is `∑_m conj (φ̂(m)) 4π ρ̂(m)`. -/
private theorem field_pairing_modes (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) {F : Cell → Phys} (hF : MemLp F 2 μcell)
    (hdiv : WeakDivergence S F (smearedCharge S η X)) :
    HasSum (fun m => conj (coeff (fun θ => (smearedPotential S G η X θ : ℂ)) m) *
        (((4 * Real.pi : ℝ) : ℂ) * coeff (fun θ => (smearedCharge S η X θ : ℂ)) m))
      (∑ j, ∫ θ, ((neutralField S G η X θ j : ℝ) : ℂ) * ((F θ j : ℝ) : ℂ) ∂μcell) := by
  have h := hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    pair_modes _ _ (memLp_component (neutralField_memLp S hG η X) j) (memLp_component hF j)
  simp only [Complex.conj_ofReal] at h
  have e : (fun m => conj (coeff (fun θ => (smearedPotential S G η X θ : ℂ)) m) *
        (((4 * Real.pi : ℝ) : ℂ) * coeff (fun θ => (smearedCharge S η X θ : ℂ)) m)) =
      fun m => ∑ j, conj (coeff (fun θ => ((neutralField S G η X θ j : ℝ) : ℂ)) m) *
        coeff (fun θ => ((F θ j : ℝ) : ℂ)) m := by
    funext m
    have hterm (j : Fin 3) :
        conj (coeff (fun θ => ((neutralField S G η X θ j : ℝ) : ℂ)) m) *
          coeff (fun θ => ((F θ j : ℝ) : ℂ)) m =
        conj (coeff (fun θ => (smearedPotential S G η X θ : ℂ)) m) *
          ((Complex.I * (S.momentum 0 m j : ℂ)) * coeff (fun θ => ((F θ j : ℝ) : ℂ)) m) := by
      rw [neutralField_coeff S hG η X j m]
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    by_cases hm : m = 0
    · have hz : coeff (fun θ => (smearedPotential S G η X θ : ℂ)) m = 0 := by
        rw [smearedPotential_fourier S hG η X m]
        simp [hm]
      rw [hz]
      simp
    · rw [hdiv m hm]
  rw [e]
  exact h

/-- The pairing of the library field with any admissible field equals its own energy. -/
private theorem field_cross (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) {F : Cell → Phys} (hF : MemLp F 2 μcell)
    (hdiv : WeakDivergence S F (smearedCharge S η X)) :
    ∫ θ, ⟪neutralField S G η X θ, F θ⟫_ℝ ∂μcell = ∫ θ, ‖neutralField S G η X θ‖ ^ 2 ∂μcell := by
  have hE := neutralField_memLp S hG η X
  have key (F' : Cell → Phys) (hF' : MemLp F' 2 μcell) :
      ((∫ θ, ⟪neutralField S G η X θ, F' θ⟫_ℝ ∂μcell : ℝ) : ℂ) =
        ∑ j, ∫ θ, ((neutralField S G η X θ j : ℝ) : ℂ) * ((F' θ j : ℝ) : ℂ) ∂μcell := by
    have hint (j : Fin 3) :
        Integrable (fun θ => neutralField S G η X θ j * F' θ j) μcell :=
      (memLp_component_real hE j).integrable_mul (memLp_component_real hF' j)
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
    rw [← Complex.ofReal_sum]
    congr 1
    rw [← integral_finsetSum _ fun j _ => hint j]
    congr 1
    funext θ
    simp [PiLp.inner_apply, mul_comm]
  have h := (field_pairing_modes S hG η X hF hdiv).unique
    (field_pairing_modes S hG η X hE (neutralField_weakDivergence S G hG η X))
  rw [← key F hF, ← key _ hE] at h
  rw [Complex.ofReal_injective h]
  congr 1
  funext θ
  exact real_inner_self_eq_norm_sq _

private theorem minimumField_cell (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) {F : Cell → Phys} (hF : MemLp F 2 μcell)
    (hdiv : WeakDivergence S F (smearedCharge S η X)) :
    ∫ θ, ‖neutralField S G η X θ‖ ^ 2 ∂μcell ≤ ∫ θ, ‖F θ‖ ^ 2 ∂μcell := by
  have hE := neutralField_memLp S hG η X
  have hcross := field_cross S hG η X hF hdiv
  have iE : Integrable (fun θ => ‖neutralField S G η X θ‖ ^ 2) μcell :=
    (memLp_two_iff_integrable_sq_norm hE.aestronglyMeasurable).1 hE
  have iF : Integrable (fun θ => ‖F θ‖ ^ 2) μcell :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have iD : Integrable (fun θ => ‖neutralField S G η X θ - F θ‖ ^ 2) μcell :=
    (memLp_two_iff_integrable_sq_norm (hE.sub hF).aestronglyMeasurable).1 (hE.sub hF)
  have iC : Integrable (fun θ => ⟪neutralField S G η X θ, F θ⟫_ℝ) μcell := by
    have e : (fun θ => ⟪neutralField S G η X θ, F θ⟫_ℝ) = fun θ =>
        (‖neutralField S G η X θ‖ ^ 2 + ‖F θ‖ ^ 2 - ‖neutralField S G η X θ - F θ‖ ^ 2) / 2 := by
      funext θ
      rw [norm_sub_sq_real]
      ring
    rw [e]
    exact ((iE.add iF).sub iD).div_const 2
  have hpos : 0 ≤ ∫ θ, ‖neutralField S G η X θ - F θ‖ ^ 2 ∂μcell :=
    integral_nonneg fun θ => sq_nonneg _
  have hexp : ∫ θ, ‖neutralField S G η X θ - F θ‖ ^ 2 ∂μcell =
      (∫ θ, ‖neutralField S G η X θ‖ ^ 2 ∂μcell) -
        2 * (∫ θ, ⟪neutralField S G η X θ, F θ⟫_ℝ ∂μcell) + ∫ θ, ‖F θ‖ ^ 2 ∂μcell := by
    have i1 : Integrable (fun θ => ‖neutralField S G η X θ‖ ^ 2 -
        2 * ⟪neutralField S G η X θ, F θ⟫_ℝ) μcell := iE.sub (iC.const_mul 2)
    simp_rw [norm_sub_sq_real]
    rw [integral_add i1 iF, integral_sub iE (iC.const_mul 2), integral_const_mul]
  rw [hexp, hcross] at hpos
  linarith

/-! ## The minimum-field principle -/

private theorem cell_integral_eq (S : Lattice) (f : Cell → ℝ) :
    (∫ θ, f θ ∂cellMeasure S) = S.vol * ∫ θ, f θ ∂μcell := by
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le, smul_eq_mul]

private theorem memLp_cell {E : Type*} [NormedAddCommGroup E] {S : Lattice} {F : Cell → E}
    (hF : MemLp F 2 (cellMeasure S)) : MemLp F 2 μcell := by
  have hv : ENNReal.ofReal S.vol ≠ 0 := by simpa using vol_pos S
  refine hF.of_measure_le_smul (c := (ENNReal.ofReal S.vol)⁻¹) (ENNReal.inv_ne_top.mpr hv) ?_
  rw [cellMeasure, smul_smul, ENNReal.inv_mul_cancel hv ENNReal.ofReal_ne_top, one_smul]

/-- **(B2) Minimum-field principle.** Among all square-integrable fields on the supercell torus
with weak divergence `4π ρ_X`, the library field has the least `L²` norm. Nonzero mean is
allowed. -/
theorem minimumField (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (F : Cell → Phys) (hF : MemLp F 2 (cellMeasure S))
    (hdiv : WeakDivergence S F (smearedCharge S η X)) :
    ∫ θ, ‖neutralField S G η X θ‖ ^ 2 ∂cellMeasure S ≤ ∫ θ, ‖F θ‖ ^ 2 ∂cellMeasure S := by
  rw [cell_integral_eq, cell_integral_eq]
  exact mul_le_mul_of_nonneg_left (minimumField_cell S hG η X (memLp_cell hF) hdiv)
    (vol_pos S).le

/-- **(B3)** The variational characterization of the electron-only energy `E_η`: it is at most
`(8π)⁻¹ ∫ ‖F‖²` for every square-integrable field `F` with weak divergence `4π` times the smeared
electron charge. -/
theorem smearEnergy_le (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (n : ℕ) (q : Fin n → Cell × Fin 2) (F : Cell → Phys) (hF : MemLp F 2 (cellMeasure S))
    (hdiv : WeakDivergence S F (smearedCharge S η (electronCharges q))) :
    smearEnergy S G η q ≤ (8 * Real.pi)⁻¹ * ∫ θ, ‖F θ‖ ^ 2 ∂cellMeasure S :=
  mul_le_mul_of_nonneg_left (minimumField S G hG η _ F hF hdiv) (by positivity)

/-! ## Chart form of the weak divergence -/

theorem hardyChartRegion_eq_window (S : Lattice) (b : Fin 3 → ℝ) :
    hardyChartRegion S b = ThermalCrystals.Quotient.chartWindow S b := by
  ext x
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    intro i
    rw [toCoord_fromCoord]
    exact hθ i
  · intro hx
    exact ⟨toCoord S x, hx, fromCoord_toCoord S x⟩

/-- The derivative of the lifted character `ē_m` in the direction `w`. -/
private theorem fderiv_lift_character (S : Lattice) (m : Fin 3 → ℤ) (x w : Phys) :
    fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x w =
      -((∑ j, (Complex.I * (S.momentum 0 m j : ℂ)) * ((w j : ℝ) : ℂ)) *
        S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) x) := by
  have hw : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Uniqueness.fderiv_lift_mFourier S (-m) x j, momentum_neg, Complex.real_smul]
  simp only [Pi.neg_apply, Complex.ofReal_neg]
  ring

private theorem chart_gradient_integral (S : Lattice) (b : Fin 3 → ℝ) {F : Cell → Phys}
    (hF : MemLp F 2 μcell) (m : Fin 3 → ℤ) :
    ∫ x in hardyChartRegion S b,
        fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x (S.lift F x) =
      -((S.vol : ℂ) * ∑ j, (Complex.I * (S.momentum 0 m j : ℂ)) *
        coeff (fun θ => ((F θ j : ℝ) : ℂ)) m) := by
  have hint (j : Fin 3) : Integrable (fun θ => (Complex.I * (S.momentum 0 m j : ℂ)) *
      (UnitAddTorus.mFourier (-m) θ * ((F θ j : ℝ) : ℂ))) μcell :=
    (((UnitAddTorus.mFourier (-m)).continuous.memLp_of_hasCompactSupport (p := 2)
      (.of_compactSpace _)).integrable_mul (memLp_component hF j)).const_mul _
  have hH : ∫ θ, -∑ j, (Complex.I * (S.momentum 0 m j : ℂ)) *
        (UnitAddTorus.mFourier (-m) θ * ((F θ j : ℝ) : ℂ)) ∂μcell =
      -∑ j, (Complex.I * (S.momentum 0 m j : ℂ)) * coeff (fun θ => ((F θ j : ℝ) : ℂ)) m := by
    rw [integral_neg, integral_finsetSum _ fun j _ => hint j]
    simp_rw [integral_const_mul]
    rfl
  have hpt (x : Phys) :
      fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x (S.lift F x) =
        S.lift (fun θ => -∑ j, (Complex.I * (S.momentum 0 m j : ℂ)) *
          (UnitAddTorus.mFourier (-m) θ * ((F θ j : ℝ) : ℂ))) x := by
    rw [fderiv_lift_character, Finset.sum_mul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
    change (Complex.I * (S.momentum 0 m j : ℂ)) * ((S.lift F x j : ℝ) : ℂ) *
        S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) x =
      (Complex.I * (S.momentum 0 m j : ℂ)) *
        (S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) x * ((S.lift F x j : ℝ) : ℂ))
    ring
  rw [funext hpt, hardyChartRegion_eq_window, ThermalCrystals.Quotient.integral_lift_window, hH]
  ring

private theorem chart_charge_integral (S : Lattice) (b : Fin 3 → ℝ) (ρ : Cell → ℝ)
    (m : Fin 3 → ℤ) :
    ∫ x in hardyChartRegion S b,
        S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) x * ((S.lift ρ x : ℝ) : ℂ) =
      (S.vol : ℂ) * coeff (fun θ => (ρ θ : ℂ)) m := by
  change ∫ x in hardyChartRegion S b,
    S.lift (fun θ => UnitAddTorus.mFourier (-m) θ * (ρ θ : ℂ)) x = _
  rw [hardyChartRegion_eq_window, ThermalCrystals.Quotient.integral_lift_window]
  rfl

/-- **(B4) Chart form of the weak divergence.** The Fourier statement is equivalent to testing
the periodic lift of `F` against the gradient of every lifted nonconstant character on one
fundamental chart region `hardyChartRegion S b`. The integrability of `ρ` is not used. -/
theorem weakDivergence_iff_chart (S : Lattice) (b : Fin 3 → ℝ) (F : Cell → Phys) (ρ : Cell → ℝ)
    (hF : MemLp F 2 (cellMeasure S)) (_hρ : Integrable ρ (cellMeasure S)) :
    WeakDivergence S F ρ ↔
      ∀ m : Fin 3 → ℤ, m ≠ 0 →
        ∫ x in hardyChartRegion S b,
            fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x (S.lift F x) =
          -(((4 * Real.pi : ℝ) : ℂ) * ∫ x in hardyChartRegion S b,
            S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) x * ((S.lift ρ x : ℝ) : ℂ)) := by
  have hv : (S.vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (vol_pos S).ne'
  refine forall₂_congr fun m _ => ?_
  rw [chart_gradient_integral S b (memLp_cell hF) m, chart_charge_integral S b ρ m]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_left_cancel₀ hv
    linear_combination -h

end Transport

end ThermalCrystals.Ground

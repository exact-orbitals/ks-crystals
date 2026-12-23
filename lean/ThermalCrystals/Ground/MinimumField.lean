module

public import ThermalCrystals.Ground.LocalFlowEnergies
public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.QuotientLocalGauge
public import ThermalCrystals.CellMeasure
public import ThermalCrystals.FourierCoefficients

/-!
# The minimum-field principle on the supercell torus

Among all square-integrable fields on the torus whose divergence is `4π` times a given smeared
charge up to a constant, the electric field of the charge has the least `L²` norm. In particular
the energy of the electrons is at most `(8π)⁻¹ ∫ ‖F‖²` for every such field `F`. The divergence is
taken weakly, against the nonzero Fourier modes; equivalently, against the gradients of the
nonconstant characters on one fundamental region.

By Parseval's identity the pairing of the electric field `E` with an admissible field `F` depends
only on the charge. Hence `∫ ⟪E, F⟫ = ∫ ‖E‖²`, and `0 ≤ ∫ ‖E - F‖² = ∫ ‖F‖² - ∫ ‖E‖²`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-- `F` has weak divergence `4π ρ` up to a constant: for every nonzero Fourier mode `m`, `∑_j i
k_j(m) F̂_j(m) = 4π ρ̂(m)` with `k(m) = S.momentum 0 m`. The zero mode is not tested, so `ρ` and
`F` may have any mean. -/
def WeakDivergence (S : Lattice) (F : Cell → Phys) (ρ : Cell → ℝ) : Prop :=
  ∀ m : Fin 3 → ℤ, m ≠ 0 →
    ∑ j, (Complex.I * (S.momentum 0 m j : ℂ)) * coeff (fun θ => ((F θ j : ℝ) : ℂ)) m =
      ((4 * Real.pi : ℝ) : ℂ) * coeff (fun θ => (ρ θ : ℂ)) m

/-! ## Fourier coefficients of the electric field -/

private theorem neg_lapSymbol_eq (S : Lattice) (m : Fin 3 → ℤ) :
    -S.lapSymbol m = ∑ j, S.momentum 0 m j ^ 2 := by
  unfold Lattice.lapSymbol Lattice.kin
  ring

/-- The `j`-th component of the electric field has the Fourier coefficients `-(i k_j(m)) φ̂(m)`,
where `φ` is the smeared potential. -/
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

/-- The electric field of a list of charges has weak divergence `4π` times its smeared charge. -/
theorem neutralField_weakDivergence (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) :
    WeakDivergence S (neutralField S G η X) (smearedCharge S η X) := by
  intro m hm
  simp_rw [neutralField_coeff S hG η X]
  rw [smearedPotential_fourier S hG η X m]
  simp only [hm, ↓reduceIte]
  have hlap : ((-S.lapSymbol m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (lapSymbol_ne_zero S hm))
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

/-! ## The pairing with the electric field -/

private theorem memLp_component_real {F : Cell → Phys} (hF : MemLp F 2 μcell) (j : Fin 3) :
    MemLp (fun θ => F θ j) 2 μcell :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j : Phys →L[ℝ] ℝ).comp_memLp' hF

private theorem memLp_component {F : Cell → Phys} (hF : MemLp F 2 μcell) (j : Fin 3) :
    MemLp (fun θ => ((F θ j : ℝ) : ℂ)) 2 μcell :=
  (memLp_component_real hF j).ofReal

private theorem neutralField_memLp (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) : MemLp (neutralField S G η X) 2 μcell :=
  (neutralField_continuous S hG η X).memLp_of_hasCompactSupport (.of_compactSpace _)

/-- The pairing of the electric field with an admissible field does not depend on the field: it is
`∑_m conj (φ̂(m)) 4π ρ̂(m)`. -/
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

/-- The pairing of the electric field with any admissible field is the squared norm of the
electric field. -/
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

/-- **Minimum-field principle.** Among all square-integrable fields on the supercell torus with
weak divergence `4π ρ_X` the electric field has the least `L²` norm. The fields need not have mean
zero. -/
theorem minimumField (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (F : Cell → Phys) (hF : MemLp F 2 (cellMeasure S))
    (hdiv : WeakDivergence S F (smearedCharge S η X)) :
    ∫ θ, ‖neutralField S G η X θ‖ ^ 2 ∂cellMeasure S ≤ ∫ θ, ‖F θ‖ ^ 2 ∂cellMeasure S := by
  rw [integral_cellMeasure_eq_mul, integral_cellMeasure_eq_mul]
  exact mul_le_mul_of_nonneg_left (minimumField_cell S hG η X (memLp_μcell_of_cellMeasure hF) hdiv)
    (vol_pos S).le

/-- The energy of the electrons is at most `(8π)⁻¹ ∫ ‖F‖²` for every square-integrable field `F`
with weak divergence `4π` times their smeared charge. -/
theorem smearEnergy_le (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (n : ℕ) (q : Fin n → Cell × Fin 2) (F : Cell → Phys) (hF : MemLp F 2 (cellMeasure S))
    (hdiv : WeakDivergence S F (smearedCharge S η (electronCharges q))) :
    smearEnergy S G η q ≤ (8 * Real.pi)⁻¹ * ∫ θ, ‖F θ‖ ^ 2 ∂cellMeasure S :=
  mul_le_mul_of_nonneg_left (minimumField S G hG η _ F hF hdiv) (by positivity)

/-! ## The weak divergence on a fundamental region -/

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
  rw [map_smul, Uniqueness.fderiv_lift_mFourier S (-m) x j, momentum_zero_neg, Complex.real_smul]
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

/-- **The weak divergence on a fundamental region.** `F` has weak divergence `4π ρ` if and only if
the integral of `F` against the gradient of every nonconstant character over one fundamental
region is `-4π` times the integral of `ρ` against the character. -/
theorem weakDivergence_iff_chart (S : Lattice) (b : Fin 3 → ℝ) (F : Cell → Phys) (ρ : Cell → ℝ)
    (hF : MemLp F 2 (cellMeasure S)) :
    WeakDivergence S F ρ ↔
      ∀ m : Fin 3 → ℤ, m ≠ 0 →
        ∫ x in hardyChartRegion S b,
            fderiv ℝ (S.lift fun θ => UnitAddTorus.mFourier (-m) θ) x (S.lift F x) =
          -(((4 * Real.pi : ℝ) : ℂ) * ∫ x in hardyChartRegion S b,
            S.lift (fun θ => UnitAddTorus.mFourier (-m) θ) x * ((S.lift ρ x : ℝ) : ℂ)) := by
  have hv : (S.vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (vol_pos S).ne'
  refine forall₂_congr fun m _ => ?_
  rw [chart_gradient_integral S b (memLp_μcell_of_cellMeasure hF) m, chart_charge_integral S b ρ m]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_left_cancel₀ hv
    linear_combination -h

end Transport

end ThermalCrystals.Ground

module

public import ThermalCrystals.ForceBalanceKineticStress
public import ThermalCrystals.SmoothMultiplierKinetic

/-!
# The part of a wave function in which one electron has its spin in a given set

`spinPart S i u` keeps the values of `u` where electron `i` has its spin in `S`. The kinetic
energy does not act on spins, so `spinPart` preserves H² and commutes with every first and second
derivative. -/

@[expose] public noncomputable section
open MeasureTheory Set Complex
open scoped ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
variable {T : Lattice} {n : ℕ}

/-- The indicator that electron `i` has its spin in `S`. -/
def spinMark (S : Finset (Fin 2)) (i : Fin n) (x : SectorConfig n) : ℝ :=
  if (x i).2 ∈ S then 1 else 0

theorem norm_spinMark_smul_le (S : Finset (Fin 2)) (i : Fin n) (x : SectorConfig n) (v : Phys) :
    ‖spinMark S i x • v‖ ≤ ‖v‖ := by
  unfold spinMark; split_ifs <;> simp

theorem measurableSet_spin (S : Finset (Fin 2)) (i : Fin n) :
    MeasurableSet {x : SectorConfig n | (x i).2 ∈ S} :=
  (measurable_snd.comp (measurable_pi_apply i)) (S : Set (Fin 2)).toFinite.measurableSet

theorem measurable_spinMark (S : Finset (Fin 2)) (i : Fin n) : Measurable (spinMark S i) :=
  Measurable.ite (measurableSet_spin S i) measurable_const measurable_const

theorem continuous_spinMark (S : Finset (Fin 2)) (i : Fin n) : Continuous (spinMark S i) :=
  (continuous_of_discreteTopology (f := fun s : Fin 2 => if s ∈ S then (1:ℝ) else 0)).comp
    (continuous_snd.comp (continuous_apply i))

/-- The part of a wave function in which electron `i` has its spin in `S`. -/
def spinPart (S : Finset (Fin 2)) (i : Fin n) (u : SpaceSpinL2 T n) : SpaceSpinL2 T n :=
  ((Lp.memLp u).indicator (measurableSet_spin S i).nullMeasurableSet).toLp _

theorem spinPart_ae (S : Finset (Fin 2)) (i : Fin n) (u : SpaceSpinL2 T n) :
    spinPart S i u =ᵐ[fermionConfigMeasure T n] fun x => (spinMark S i x : ℂ) * u x := by
  filter_upwards [((Lp.memLp u).indicator (measurableSet_spin S i).nullMeasurableSet).coeFn_toLp] with x hx
  rw [spinPart, hx]
  by_cases h : (x i).2 ∈ S <;> simp [spinMark, h]

theorem norm_spinPart_le (S : Finset (Fin 2)) (i : Fin n) (u : SpaceSpinL2 T n) :
    ‖spinPart S i u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [spinPart_ae S i u] with x hx
  rw [hx, spinMark]
  split_ifs <;> simp

theorem sectorCoeff_spinPart (S : Finset (Fin 2)) (i : Fin n) (u : SpaceSpinL2 T n)
    (s : SectorSpin n) (k : SectorFreq n) :
    sectorCoeff T (spinPart S i u) s k = if s i ∈ S then sectorCoeff T u s k else 0 := by
  have h : sectorCoeff T (spinPart S i u) s k =
      ∫ x, (if s i ∈ S then (1:ℂ) else 0) * inner ℂ (sectorMode T s k x) (u x)
        ∂fermionConfigMeasure T n := by
    rw [sectorCoeff, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [spinPart_ae S i u, sectorMode_apply_ae T s k] with x h₁ h₂
    rw [h₁, h₂]
    by_cases e : (x i).2 = s i
    · by_cases h : s i ∈ S <;> simp [spinMark, e, h]
    · have z : sectorModeValue T s k x = 0 := modeValue_eq_zero T s k x (Function.ne_iff.mpr ⟨i, e⟩)
      simp [z]
  rw [h, integral_const_mul, sectorCoeff, L2.inner_def]
  split_ifs <;> simp

theorem spinPart_memH2 (S : Finset (Fin 2)) (i : Fin n) {u : SpaceSpinL2 T n}
    (hu : sectorMemH2 T u) : sectorMemH2 T (spinPart S i u) := by
  intro s
  simp only [sectorCoeff_spinPart]
  split_ifs
  · exact hu s
  · simp

theorem first_spinPart (S : Finset (Fin 2)) (i : Fin n) {u : SpaceSpinL2 T n}
    (hu : sectorMemH2 T u) (a : Fin n) (j : Fin 3) :
    WeightedDerivatives.first T (spinPart S i u) a j = spinPart S i (WeightedDerivatives.first T u a j) := by
  apply sector_ext_coeff T
  intro s k
  rw [first_coefficient T _ (spinPart_memH2 S i hu).memH1, sectorCoeff_spinPart, sectorCoeff_spinPart,
    first_coefficient T _ hu.memH1]
  split_ifs <;> simp

theorem second_spinPart (S : Finset (Fin 2)) (i : Fin n) {u : SpaceSpinL2 T n}
    (hu : sectorMemH2 T u) (a : Fin n) (j : Fin 3) :
    WeightedDerivatives.second T (spinPart S i u) a j = spinPart S i (WeightedDerivatives.second T u a j) := by
  apply sector_ext_coeff T
  intro s k
  rw [SmoothMultiplier.second_coefficient T _ (spinPart_memH2 S i hu), sectorCoeff_spinPart,
    sectorCoeff_spinPart, SmoothMultiplier.second_coefficient T _ hu]
  split_ifs <;> simp

/-- The Fourier coefficient of the product of two spin parts, in the position of electron `i`, is
that of the product of the wave functions times the indicator of the spin. -/
theorem tagCross_spinPart (S : Finset (Fin 2)) (i : Fin n) (k : Fin 3 → ℤ)
    (v w : SpaceSpinL2 T n) :
    tagCross T i k (spinPart S i v) (spinPart S i w) =
      ∫ x, (spinMark S i x:ℂ) * (tagMode i k x * (conj (v x) * w x)) ∂fermionConfigMeasure T n := by
  rw [tagCross_integral]
  apply integral_congr_ae
  filter_upwards [spinPart_ae S i v, spinPart_ae S i w] with x hv hw
  rw [hv, hw, spinMark]
  split_ifs <;> simp

private theorem marked_product_integrable (S : Finset (Fin 2)) (i : Fin n) (k : Fin 3 → ℤ)
    (v w : SpaceSpinL2 T n) :
    Integrable (fun x => (spinMark S i x:ℂ) * (tagMode i k x * (conj (v x) * w x)))
      (fermionConfigMeasure T n) := by
  have base : Integrable (fun x => conj (v x) * w x) (fermionConfigMeasure T n) := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) v w
  have one := base.bdd_mul (tagMode_continuous i k).aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => (norm_mFourier_apply _ _).le)
  refine one.bdd_mul (Complex.continuous_ofReal.comp
    (continuous_spinMark S i)).aestronglyMeasurable (c := 1) (ae_of_all _ fun x => ?_)
  simp only [spinMark]
  split_ifs <;> simp

theorem tagStress_spinPart (S : Finset (Fin 2)) (i : Fin n) {u : SpaceSpinL2 T n}
    (hu : sectorMemH2 T u) (k : Fin 3 → ℤ) (j a : Fin 3) :
    tagStress T i k (spinPart S i u) j a =
      ∫ x, (spinMark S i x:ℂ) * tagMode i k x *
        ((conj (WeightedDerivatives.first T u i j x) * WeightedDerivatives.first T u i a x +
          conj (WeightedDerivatives.first T u i a x) * WeightedDerivatives.first T u i j x) / 2)
        ∂fermionConfigMeasure T n := by
  rw [tagStress, first_spinPart S i hu, first_spinPart S i hu, tagCross_spinPart, tagCross_spinPart,
    ← integral_add (marked_product_integrable S i k _ _) (marked_product_integrable S i k _ _),
    ← integral_const_mul]
  congr 1
  funext x
  ring

end ThermalCrystals.Interacting

import ThermalCrystals.PhysicalSpectatorInsertMode
import ThermalCrystals.GibbsCellMass
import Mathlib.MeasureTheory.Function.Holder

/-! # The actual annihilator of a probability mollifier in the physical density

Write the probability mollifier as the square of a real continuous amplitude.
The first copy inserts a unit vector and the second multiplies the physical
input state. This factors the adjoint exactly and controls its norm by the
ordinary tagged position observable for every probe width.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.PhysicalSpectator

private abbrev Tag := Cell × Fin 2
private abbrev Config (n : ℕ) := Fin n → Tag
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

/-- Space-spin test for annihilation, in the original physical measure. -/
def amplitudeMode (S : Lattice) (a : C(Tag,ℝ)) : Mode S :=
  ContinuousMap.toLp (E := ℂ) 2 (spaceSpinMeasure S) ℂ ⟨fun t => (a t : ℂ),Complex.continuous_ofReal.comp a.continuous⟩

theorem amplitude_ae (S : Lattice) (a : C(Tag,ℝ)) :
    ⇑(amplitudeMode S a) =ᵐ[spaceSpinMeasure S] fun t => (a t : ℂ) :=
  ContinuousMap.coeFn_toLp ..

private def taggedAmplitude (n : ℕ) (a : C(Tag,ℝ)) : C(Config (n+1),ℂ) :=
  ⟨fun q => (a (q 0) : ℂ), Complex.continuous_ofReal.comp (a.continuous.comp (continuous_apply 0))⟩

private def timesAmplitude (S : Lattice) (n : ℕ) (a : C(Tag,ℝ)) (ψ : SpaceSpinL2 S (n+1)) :
    SpaceSpinL2 S (n+1) :=
  let A := ContinuousMap.toLp (E := ℂ) ∞ (fermionConfigMeasure S (n+1)) ℂ (taggedAmplitude n a)
  (ContinuousLinearMap.mul ℂ ℂ).holderL _ ∞ 2 2 A ψ

private theorem timesAmplitude_ae (S : Lattice) (n : ℕ) (a : C(Tag,ℝ)) (ψ : SpaceSpinL2 S (n+1)) :
    ⇑(timesAmplitude S n a ψ) =ᵐ[fermionConfigMeasure S (n+1)] fun q => (a (q 0) : ℂ) * ψ q := by
  let A := ContinuousMap.toLp (E := ℂ) ∞ (fermionConfigMeasure S (n+1)) ℂ (taggedAmplitude n a)
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) A ψ,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (fermionConfigMeasure S (n+1)) (taggedAmplitude n a)] with q hq ha
  exact hq.trans (congrArg (· * ψ q) ha)

theorem lp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have h := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
  rw [L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change (Complex.ofReal ‖f‖)^2 = ∫ x, (Complex.ofReal ‖f x‖)^2 ∂μ at h
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

/-- The unnormalized test orbital a² has integral one as soon as its amplitude
has physical norm one; its annihilation cost is bounded independently of its L² norm. -/
theorem measured_annihilation_le (S : Lattice) {n : ℕ} (a : C(Tag,ℝ)) (unit : ‖amplitudeMode S a‖ = 1)
    (ψ : SpaceSpinL2 S (n+1)) :
    ‖(insertMode S n (amplitudeMode S (a*a))).adjoint ψ‖^2 ≤
      ∫ q, (a (q 0))^2 * ‖ψ q‖^2 ∂fermionConfigMeasure S (n+1) := by
  let V := (tagInsertion S (0 : Fin (n+1)) (amplitudeMode S a) unit).toContinuousLinearMap
  have head := Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))).quasiMeasurePreserving
  have factor : (insertMode S n (amplitudeMode S (a*a))).adjoint ψ = V.adjoint (timesAmplitude S n a ψ) := by
    apply ext_inner_left ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [insertMode_ae S (amplitudeMode S (a*a)) z, tagInsertion_ae S 0 (amplitudeMode S a) unit z,
      head.ae_eq_comp (amplitude_ae S (a*a)), head.ae_eq_comp (amplitude_ae S a),
      timesAmplitude_ae S n a ψ] with q h₁ h₂ h₃ h₄ h₅
    change amplitudeMode S (a*a) (q 0) = ((a (q 0) * a (q 0) : ℝ) : ℂ) at h₃
    change amplitudeMode S a (q 0) = (a (q 0) : ℂ) at h₄
    change inner ℂ (insertMode S n _ z q) (ψ q) = inner ℂ (tagInsertion S 0 _ unit z q) (timesAmplitude S n a ψ q)
    rw [h₁,h₂,h₃,h₄,h₅]
    simp only [Fin.succAbove_zero, RCLike.inner_apply,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
    ring
  have cap : ‖V.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (tagInsertion S (0 : Fin (n+1)) (amplitudeMode S a) unit).norm_toContinuousLinearMap_le
  rw [factor]
  calc
    _ ≤ ‖timesAmplitude S n a ψ‖^2 := pow_le_pow_left₀ (norm_nonneg _)
      (((V.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg _))).trans_eq (one_mul _)) 2
    _ = _ := by
      rw [lp_norm_sq]
      apply integral_congr_ae
      filter_upwards [timesAmplitude_ae S n a ψ] with q hq
      rw [hq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end ThermalCrystals.PhysicalSpectator

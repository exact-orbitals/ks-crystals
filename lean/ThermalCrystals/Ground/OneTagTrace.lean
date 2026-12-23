module

public import ThermalCrystals.Ground.OneHoleLiftedValue
public import ThermalCrystals.Ground.OneTagJet
public import ThermalCrystals.Ground.SobolevJetRealStructure

/-! The one-tag column has a radial trace jet of order k + 4, with uniform shifted exterior form
energy through order k + 3. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Transport OneHoleJetTop

section
attribute [local instance] InnerProductSpace.complexToReal

/-- The value at the origin of a jet and of its form-valued jet. -/
private theorem exists_jet_trace (d : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {I : F →L[ℝ] H}
      {T : H →L[ℝ] H} {U : Phys → H} {Z r A : ℝ} {a : Fin (2 * d + 1)}
      {J : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → H}
      {V : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → F}, OneTagJet I T U Z a r A J V →
        Continuous (hilbertRep (J [])) ∧ hilbertRep (J []) =ᵐ[volume] J [] ∧
          ‖hilbertRep (J []) 0‖ ^ 2 ≤ D * A ^ 2 ∧
            ∃ f : F, I f = hilbertRep (J []) 0 ∧ ‖f‖ ^ 2 ≤ D * A ^ 2 := by
  obtain ⟨C₁, hC₁, first⟩ := jet_embedding.{0} (2 * d + 3) (d + 4) (by omega)
  obtain ⟨C₂, hC₂, second⟩ := jet_embedding.{0} (2 * d + 3) (d + 3) (by omega)
  refine ⟨2 * (C₁ + C₂), by positivity, ?_⟩
  intro F H _ _ _ _ _ _ I T U Z r A a J V h
  have bound {C h₀ h₁ v : ℝ} (hC : 0 ≤ C) (le : C ≤ C₁ + C₂) (h₀A : h₀ ≤ A ^ 2) (h₁A : h₁ ≤ A ^ 2)
      (hv : v ≤ C * (1 ^ (2 * d + 3) * h₀ + h₁)) : v ≤ 2 * (C₁ + C₂) * A ^ 2 := by
    rw [one_pow, one_mul] at hv
    calc v ≤ C * (A ^ 2 + A ^ 2) := hv.trans (mul_le_mul_of_nonneg_left (add_le_add h₀A h₁A) hC)
      _ ≤ (C₁ + C₂) * (A ^ 2 + A ^ 2) := mul_le_mul_of_nonneg_right le (by positivity)
      _ = 2 * (C₁ + C₂) * A ^ 2 := by ring
  obtain ⟨cont, same, size⟩ := first H J h.jet
  obtain ⟨-, -, size'⟩ := second F V h.form
  refine ⟨cont, same, bound hC₁ (by linarith)
    ((hardyJetIntegral_le_hilbertJetNormSq J (Nat.zero_le _)).trans h.bound)
    ((hardyJetIntegral_le_hilbertJetNormSq J le_rfl).trans h.bound)
    (by simpa only [one_pow, div_one] using size 1 one_pos 0), hilbertRep (V []) 0, ?_,
    bound hC₂ (by linarith)
      ((hardyJetIntegral_le_hilbertJetNormSq V (Nat.zero_le _)).trans h.form_bound)
      ((hardyJetIntegral_le_hilbertJetNormSq V le_rfl).trans h.form_bound)
      (by simpa only [one_pow, div_one] using size' 1 one_pos 0)⟩
  exact (congrFun (jet_two_norm (2 * d + 3) (d + 3) (by omega) H F I (J []) V h.form
    ((h.image [] (Nat.zero_le _)).mono fun _ e => e.symm)) 0).symm

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The base of the jet is the masked lifted profile near the origin. -/
theorem jet_value (c : Phys) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {I : F →L[ℝ] ColumnSpace S n} {b : ColumnSpace S n →L[ℂ] ColumnSpace S n}
    {Z r A : ℝ} {d : ℕ} {a : Fin (2 * d + 1)}
    {J : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → ColumnSpace S n}
    {V : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → F} (hr : 0 < r)
    (h : OneTagJet I (b.restrictScalars ℝ) (E.chartColumn c) Z a r A J V) :
    ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), X ∈ ball 0 r →
      J [] X = b (oneHoleLiftedProfile E c Z d a X) := by
  filter_upwards [h.value, oneHole_lift_value_of_chart E c d a Z hr b
    (fun x => b (E.chartColumn c x)) (.of_forall fun _ _ => rfl)] with X h₁ h₂ hX
  exact (h₁ hX).trans (h₂ hX)

/-- The masked trace is the value at the origin of the jet at the width of the mask. -/
private theorem maskedTrace_eq (c : Phys) {F F' : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    [CompleteSpace F'] {I : F →L[ℝ] ColumnSpace S n} {I' : F' →L[ℝ] ColumnSpace S n}
    {Z δ r r' A A' : ℝ} (hδ : 0 < δ) {d : ℕ} {a : Fin (2 * d + 1)}
    {J J' : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → ColumnSpace S n}
    {V : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → F}
    {V' : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → F'} (hr : 0 < r) (hr' : 0 < r')
    (h : OneTagJet I ((oneHoleSmoothMask S n (Interacting.reducePosition S c) (δ / l)).restrictScalars ℝ)
      (E.chartColumn c) Z a r A J V)
    (h' : OneTagJet I' ((oneHoleSmoothMask S n (Interacting.reducePosition S c) (δ / 4 / l)).restrictScalars ℝ)
      (E.chartColumn c) Z a r' A' J' V')
    (cont : Continuous (hilbertRep (J []))) (same : hilbertRep (J []) =ᵐ[volume] J [])
    (cont' : Continuous (hilbertRep (J' []))) (same' : hilbertRep (J' []) =ᵐ[volume] J' []) :
    hilbertRep (J []) 0 = oneHoleMaskedTrace E c Z δ d a := by
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have inner : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), X ∈ ball 0 r' →
      oneHoleInnerLiftedProfile E c Z δ d a X =
        oneHoleMask S n (Interacting.reducePosition S c) (δ / (2 * (l : ℝ))) (hilbertRep (J' []) X) := by
    filter_upwards [E.jet_value c hr' h', same'] with X h₁ h₂ hX
    have width : δ / (2 * (l : ℝ)) = 2 * (δ / 4 / l) := by ring
    rw [h₂, h₁ hX, oneHoleInnerLiftedProfile, width,
      oneHoleMask_two_comp_oneHoleSmoothMask S n _ (by positivity)]
  rw [(oneHoleMaskedTrace_eq_hilbertRep_of_continuousOn E c Z hδ d a isOpen_ball
    (mem_ball_self hr') ((oneHoleMask S n (Interacting.reducePosition S c) (δ / (2 * (l : ℝ)))).continuous.comp
      cont').continuousOn inner).1]
  refine (hilbertRep_eqOn_of_continuousOn isOpen_ball cont.continuousOn ?_
    (mem_ball_self hr)).symm
  filter_upwards [E.jet_value c hr h, same] with X h₁ h₂ hX
  rw [h₂, h₁ hX]
  rfl

variable {c : Phys} {Z δ r A C_H D : ℝ} {d : ℕ} {a : Fin (2 * d + 1)} {width shift : ℝ}
  {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
  {Q : E.OneHoleShiftedExteriorForm g (Interacting.reducePosition (Λ.supercell l hl) c) width shift}
  {J : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d →
    ColumnSpace (Λ.supercell l hl) (spectators M l)}
  {V : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → Q.Carrier}

/-- The levels of the jet lie in the form domain, and their energy is at most the square of the form
norm. -/
private theorem level_energy (hδ : 0 < δ) (h₀ : 0 ≤ shift) (hC : shift ≤ C_H)
    (h : OneTagJet (Q.evaluation.restrictScalars ℝ)
      ((oneHoleSmoothMask S n (Interacting.reducePosition S c) (δ / l)).restrictScalars ℝ) (E.chartColumn c) Z a r A
        J V) {w : List (Fin (2 * d + 3))} (hw : w.length ≤ d + 3) :
    (∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)),
      OneHoleFormDomain (Interacting.reducePosition S c) (δ / (l : ℝ)) (J w X)) ∧
    Integrable (fun X => holeForm E (Interacting.reducePosition S c) (J w X) + C_H * ‖J w X‖ ^ 2) volume ∧
    ∫ X, (holeForm E (Interacting.reducePosition S c) (J w X) + C_H * ‖J w X‖ ^ 2) ≤ (1 + C_H) * A ^ 2 := by
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have image : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), Q.evaluation (V w X) = J w X :=
    h.image w hw
  have energy : (fun X => ‖V w X‖ ^ 2 + (C_H - shift) * ‖J w X‖ ^ 2) =ᵐ[volume]
      fun X => holeForm E (Interacting.reducePosition S c) (J w X) + C_H * ‖J w X‖ ^ 2 := by
    filter_upwards [image] with X hX
    rw [norm_sq_eq_holeForm E g _ _ _ Q, hX]
    ring
  have i₁ := (h.form.memLp w hw).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have i₂ := ((h.jet.memLp w (hw.trans (Nat.le_succ _))).integrable_norm_pow
    (by norm_num : (2:ℕ) ≠ 0)).const_mul (C_H - shift)
  refine ⟨?_, (i₁.add i₂).congr energy, ?_⟩
  · filter_upwards [image, h.fixed ((oneHoleMask S n (Interacting.reducePosition S c) (δ / l)).restrictScalars ℝ)
      (fun v => (oneHoleMask_fixed_iff _).mpr (oneHoleSmoothMask_exterior S n _ (by positivity) v))
        w (hw.trans (Nat.le_succ _))] with X h₁ h₂
    have domain : OneHoleFormDomain (Interacting.reducePosition S c) width (J w X) := by
      have mem : Q.evaluation (V w X) ∈ range Q.evaluation := mem_range_self _
      rwa [Q.range_eq, h₁] at mem
    exact { domain with exterior := (oneHoleMask_fixed_iff _).mp h₂ }
  · rw [← integral_congr_ae energy, integral_add i₁ i₂, integral_const_mul]
    have b₁ := (integral_level_le_normSq V w hw).trans h.form_bound
    have b₂ := (integral_level_le_normSq J w (hw.trans (Nat.le_succ _))).trans h.bound
    have b₃ := mul_le_mul_of_nonneg_left b₂ (sub_nonneg.mpr hC)
    nlinarith [mul_nonneg h₀ (sq_nonneg A)]

/-- The form of the hole at a vector in the image of the form space. -/
private theorem abs_holeForm_le (h₀ : 0 ≤ shift) (hC : shift ≤ C_H) {f : Q.Carrier}
    {z : ColumnSpace S n} (hf : Q.evaluation f = z) (size : ‖f‖ ^ 2 ≤ D) (size' : ‖z‖ ^ 2 ≤ D) :
    SpectatorFormDomain E (Interacting.reducePosition S c) z ∧
      |holeForm E (Interacting.reducePosition S c) z| ≤ (1 + C_H) * D := by
  have domain : OneHoleFormDomain (Interacting.reducePosition S c) width z := by
    have mem : Q.evaluation f ∈ range Q.evaluation := mem_range_self _
    rwa [Q.range_eq, hf] at mem
  refine ⟨domain.toSpectatorFormDomain E _ _ _, ?_⟩
  have eq := norm_sq_eq_holeForm E g _ _ _ Q f
  rw [hf] at eq
  have b₁ := mul_le_mul_of_nonneg_left size' h₀
  have b₂ := mul_nonneg h₀ (sq_nonneg ‖z‖)
  have D0 : 0 ≤ D := (sq_nonneg _).trans size
  have b₃ := mul_le_mul_of_nonneg_right hC D0
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖f‖]

end GroundCell
end

/-- The one-tag trace jet is radial, with a uniform Sobolev bound through order `k + 4`
and a uniform shifted exterior form energy bound through order `k + 3`.
The positive width parameter `δ` is fixed before the supercell size `l`.
The mask is a product of smooth cosine factors in periodic coordinates with reduced
width `δ / l`. It vanishes when a spectator has reduced distance less than `2 * δ / l`
from the centre and equals one when every spectator has reduced distance at least
`4 * δ / l`. Thus the trace and the indicated form-space jet levels have a hole
of radius `oneHolePhysRadius Λ δ = δ / max 1 ‖toCoordCLM Λ‖`.
This gives the same hole scale as a physical radial cutoff up to lattice-dependent constants.
The jet radius and bounds are uniform in the supercell, ground ensemble and harmonic component. -/
theorem one_tag_trace_jet :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
      OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
        ∃ (r_lift C_K C_Q C_H : ℝ) (L₀ : ℕ),
          0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C_K ∧ 0 ≤ C_Q ∧ 0 ≤ C_H ∧
          ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
            let S := Λ.supercell l hl
            let n := spectators M l
            let receiver := Interacting.reducePosition S c
            let z := oneHoleMaskedTrace E c Z δ k a
            ‖z‖ ^ 2 ≤ C_K ∧ SpectatorFormDomain E receiver z ∧
            |Transport.holeForm E receiver z| ≤ C_Q ∧
            ∃ J : List (Fin (2 * k + 3)) → MixedSobolev.PartialWaveSpace k → ColumnSpace S n,
              IsHilbertSobolevJet (k + 4) J ∧
              (∃ V : ℝ → ColumnSpace S n,
                J [] =ᵐ[(volume : Measure (MixedSobolev.PartialWaveSpace k))] fun X => V ‖X‖) ∧
              (∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), X ∈ ball 0 r_lift →
                J [] X = oneHoleMaskedLiftedProfile E c Z δ k a X) ∧
              hilbertRep (J []) 0 = z ∧ hilbertJetNormSq J (k + 4) ≤ C_K ∧
              ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
                let energy (X : MixedSobolev.PartialWaveSpace k) :=
                  Transport.holeForm E receiver (J w X) + C_H * ‖J w X‖ ^ 2
                (∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)),
                  OneHoleFormDomain receiver (δ / (l : ℝ)) (J w X)) ∧
                Integrable energy (volume : Measure (MixedSobolev.PartialWaveSpace k)) ∧
                (∫ X : MixedSobolev.PartialWaveSpace k, energy X) ≤ C_Q := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨r, r0, r1, rρ, κ, C₁, C, B, C_H, hC₁, hC, hC_H, L₀, system⟩ :=
    exists_one_tag_system M c hc hδ (k + 6) (2 * k + 5)
  obtain ⟨r', r0', r1', -, κ', C₁', C', B', C_H', hC₁', hC', -, L₀', system'⟩ :=
    exists_one_tag_system M c hc (by positivity : 0 < δ / 4) (k + 6) (2 * k + 5)
  obtain ⟨s, s0, sr, A, hA, jet⟩ := exists_one_tag_jet k r0 r1 κ C₁ C B Z hC₁ hC
  obtain ⟨s', s0', -, A', -, jet'⟩ := exists_one_tag_jet k r0' r1' κ' C₁' C' B' Z hC₁' hC'
  obtain ⟨D, hD, trace⟩ := exists_jet_trace k
  refine ⟨s, (1 + D) * A ^ 2, (1 + C_H) * ((1 + D) * A ^ 2), C_H, max L₀ L₀', s0, sr.trans rρ,
    by positivity, by positivity, hC_H, ?_⟩
  intro l hl large E a
  obtain ⟨g, width, shift, Q, h₀, h₁, ⟨sys⟩⟩ := system l hl (le_of_max_le_left large) E
  obtain ⟨g', width', shift', Q', -, -, ⟨sys'⟩⟩ := system' l hl (le_of_max_le_right large) E
  have := ColumnRegularity.TransverseDomain.separable_of_embedding Q.evaluation
    (NormingFormRealization.evaluation_injective Q)
  have := ColumnRegularity.TransverseDomain.separable_of_embedding Q'.evaluation
    (NormingFormRealization.evaluation_injective Q')
  obtain ⟨J, V, h⟩ := jet sys a
  obtain ⟨J', V', h'⟩ := jet' sys' a
  obtain ⟨cont, same, size, f, hf, sizef⟩ := trace h
  obtain ⟨cont', same', -⟩ := trace h'
  have value := E.maskedTrace_eq c hδ s0 s0' h h' cont same cont' same'
  have le₁ : D * A ^ 2 ≤ (1 + D) * A ^ 2 := by nlinarith [sq_nonneg A]
  have le₂ : A ^ 2 ≤ (1 + D) * A ^ 2 := by nlinarith [mul_nonneg hD (sq_nonneg A)]
  have size' : ‖oneHoleMaskedTrace E c Z δ k a‖ ^ 2 ≤ (1 + D) * A ^ 2 := by
    rw [← value]
    exact size.trans le₁
  have form := E.abs_holeForm_le h₀ h₁ (hf.trans value) (sizef.trans le₁) size'
  refine ⟨size', form.1, form.2, J,
    @IsHilbertSobolevJet.of_real _ _ _ _ L2.innerProductSpace _ _ _ h.jet, h.radial,
    E.jet_value c s0 h, value, h.bound.trans le₂, fun w hw => ?_⟩
  have level := E.level_energy hδ h₀ h₁ h hw
  exact ⟨level.1, level.2.1, level.2.2.trans (mul_le_mul_of_nonneg_left le₂ (by positivity))⟩

end ThermalCrystals.Ground

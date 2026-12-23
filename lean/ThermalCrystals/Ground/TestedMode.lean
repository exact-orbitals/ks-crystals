module

public import ThermalCrystals.Ground.ModeRegularity
public import ThermalCrystals.Ground.TestedEquation

/-! # The equation of one degree against one form vector

For a two-tag system let `f` be the masked part of degree `d` in the cusp gauge, with two weak
derivatives in each tag, and let `v` be the form-valued function with `I v = f`. Against a form
vector `Θ` that the mask fixes, the equation of `f` has the potential only through its value on the
axis `x = 0` of the first tag and through the source `G` of `f`
(`TwoTagSystem.modeLaw`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section Source

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- The right side of the equation of one degree: the source `G`, the potential `A` on the axis of
the first tag, the shift, and the drifts of the two gauges. -/
def modeSource (A : Phys → H →L[ℝ] H) (κ ζ μ : ℝ) (d : ℕ) (G : Euclid 6 → H)
    (J : Multiset (Fin 6) → Euclid 6 → H) (z : Euclid 6) : H :=
  G z + A (tagY z) (J 0 z) + (κ + μ ^ 2 / 2) • J 0 z -
    μ • radialDrift d (fun k => J {letterX k}) (J 0) z -
      ζ • ∑ k, (tagY z k / ‖tagY z‖) • J {letterY k} z

/-- The mask on the source of the gauged equation. -/
private theorem masked_mode {T A : H →L[ℝ] H} (comm : ∀ x, T (A x) = A (T x)) {e μ q : ℝ}
    {s : Fin 3 → ℝ} {m F p h f : H} {D E : Fin 3 → H} (split : F = m - A p) (gauged : h = e • p)
    (value : T h = f) (gradient : ∀ k, T (D k) = E k) :
    T (e • m - μ • (∑ k, s k • D k - q • h) + (μ ^ 2 / 2) • h) =
      e • T F + A f - μ • (∑ k, s k • E k - q • f) + (μ ^ 2 / 2) • f := by
  have hm : m = F + A p := by rw [split, sub_add_cancel]
  have axis : e • T (A p) = A f := by
    rw [comm, ← map_smul, ← map_smul, ← gauged, value]
  simp only [map_add, map_sub, map_smul, map_sum, gradient, value, hm, smul_add, axis]

/-- A masked source against a vector that the mask fixes. -/
private theorem masked_pairing {T : H →L[ℝ] H} {b a r f D g θ : H} {κ μ : ℝ}
    (sym : inner ℝ (T g) θ = inner ℝ g θ)
    (eq : T g = b + a - μ • r + (μ ^ 2 / 2) • f) :
    inner ℝ (g + κ • f - D) θ = inner ℝ (b + a + (κ + μ ^ 2 / 2) • f - μ • r - D) θ := by
  rw [inner_sub_left, inner_add_left, ← sym, ← inner_add_left, ← inner_sub_left, eq]
  refine congrArg (fun x => inner ℝ x θ) ?_
  module

end Source

attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
  {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R d : ℕ}
  {ρ σ c M κ ζ Z : ℝ} {w : energyGraph 6 I} {T : H →L[ℝ] H} {Θ : F} {U : Set (Euclid 6)}

/-- Derivatives of order at most two are of order at most two in each tag. -/
theorem mem_tagOrder_two {b : Multiset (Fin 6)} (h : b.card ≤ 2) : b ∈ tagOrder 2 2 :=
  ⟨(Multiset.countP_le_card _ _).trans h, (Multiset.countP_le_card _ _).trans h⟩

/-- The equation of the part `f` of degree `d`, with the source `G`, against the form vector `Θ`. It
holds for every jet of `f` and every form-valued function with the image `f`. -/
def ModeLaw (I : F →L[ℝ] H) (U : Set (Euclid 6)) (A : Phys → H →L[ℝ] H) (κ ζ μ : ℝ) (d : ℕ)
    (f G : Euclid 6 → H) (Θ : F) : Prop :=
  ∀ (J : Multiset (Fin 6) → Euclid 6 → H) (v : Euclid 6 → F), LocalJet U (tagOrder 2 2) J →
    (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → J 0 z = f z) → LocallyL2 U v →
    (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → I (v z) = f z) →
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      inner ℝ (v z) Θ - (1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ) =
        inner ℝ (modeSource A κ ζ μ d G J z) (I Θ)

/-- **The equation of one degree against one form vector.** -/
theorem TwoTagSystem.modeLaw (S : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (d : ℕ)
    (t : LocalTest I N T Θ) (openU : IsOpen U) (sub : U ⊆ tagBall ρ σ) {χ : Cutoff 6}
    (one : ∀ z ∈ U, χ z = 1)
    (comm : ∀ z x, T (S.regularField z x) = S.regularField z (T x)) {f : Euclid 6 → H}
    (value : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      modeColumn T d Z (energyValue I w) z = f z) :
    ModeLaw I U (fun y => S.regularField (jointTagCoords.symm (0, y))) κ ζ (Z / (d + 1)) d f
      (fun z => gauge (Z / (d + 1)) z • T (S.forcing d z)) Θ := by
  intro J v jet zero hv image
  have agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      T (energyValue I (gaugedMode I d Z χ w) z) = J 0 z := by
    filter_upwards [gaugedMode_ae one d Z w, modeEnergy_ae d w, value, zero] with z h₁ h₂ h₃ h₄ hz
    rw [h₁ hz, h₂, map_smul, map_sub, h₄ hz, ← h₃ hz]
    rfl
  have gradient (k : Fin 3) := jet_gradient (i := letterX k) openU jet agree
    (mem_tagOrder_two (by simp))
  filter_upwards [(S.gauged_mode_equation d openU sub one).tested openU t jet
      (fun _ => mem_tagOrder_two (by simp)) (fun _ => mem_tagOrder_two (by simp)) agree hv
      (by filter_upwards [image, zero] with z h h' hz using (h hz).trans (h' hz).symm),
    gaugedMode_ae one d Z w, agree,
    ae_all_iff.mpr gradient] with z law h₁ h₂ h₃ hz
  exact (law hz).trans (masked_pairing (t.sym _) (masked_mode (A := S.regularField (axisPoint z))
    (comm _) (F := S.forcing d z) rfl (h₁ hz) (h₂ hz) fun k => h₃ k hz))

end ThermalCrystals.Ground.LiftRegularity

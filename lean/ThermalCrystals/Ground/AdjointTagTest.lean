module

public import ThermalCrystals.Ground.AdjointTagSupport
public import ThermalCrystals.Ground.LiftEnergySuccessor

/-! Compactly supported adjoint coordinate products in the mixed energy graph. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped Topology

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]


theorem energyValue_translate (I : F →L[ℝ] H) (a : Euclid n) (w : energyGraph n I) :
    energyValue I (energyTranslate I a w) = translate a (energyValue I w) :=
  valueRow_translate I a w.val

/-- The positive sign gives a quotient; the negative sign gives its adjoint. -/
def coordinateEnergyStep (I : F →L[ℝ] H) (s : CoordinateStep n) (sgn : ℝ)
    (w : energyGraph n I) : energyGraph n I :=
  s.2⁻¹ • (energyTranslate I (sgn • s.shift) w - w)

theorem coordinateEnergyStep_ae (I : F →L[ℝ] H) (s : CoordinateStep n) (sgn : ℝ)
    (w : energyGraph n I) :
    ⇑(energyValue I (coordinateEnergyStep I s sgn w)) =ᵐ[volume]
      fun z => s.2⁻¹ • (energyValue I w (z + sgn • s.shift) - energyValue I w z) := by
  rw [coordinateEnergyStep, map_smul, map_sub, energyValue_translate]
  filter_upwards [Lp.coeFn_smul s.2⁻¹
    (translate (sgn • s.shift) (energyValue I w) - energyValue I w),
    Lp.coeFn_sub (translate (sgn • s.shift) (energyValue I w)) (energyValue I w),
    translate_ae (sgn • s.shift) (energyValue I w)] with z ha hb hc
  simpa only [Pi.smul_apply, Pi.sub_apply, hb, hc] using ha

/-- The product of the difference quotients along a list of steps. -/
def coordinateEnergyProduct (I : F →L[ℝ] H) :
    List (CoordinateStep n) → energyGraph n I → energyGraph n I
  | [], w => w
  | s :: ss, w => coordinateEnergyProduct I ss (coordinateEnergyStep I s 1 w)

/-- The product of the adjoint difference quotients along a list of steps, in the reverse order. -/
def adjointEnergyProduct (I : F →L[ℝ] H) :
    List (CoordinateStep n) → energyGraph n I → energyGraph n I
  | [], w => w
  | s :: ss, w => coordinateEnergyStep I s (-1) (adjointEnergyProduct I ss w)

/-- Adjoint products stay zero off the finite union of translated supports. -/
theorem adjointEnergyProduct_zero (I : F →L[ℝ] H) (ss : List (CoordinateStep n))
    {C : Set (Euclid n)} (w : energyGraph n I)
    (h : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∉ C → energyValue I w z = 0) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∉ adjointSupport ss C →
      energyValue I (adjointEnergyProduct I ss w) z = 0 := by
  induction ss with
  | nil => exact h
  | cons s ss ih =>
    let u := adjointEnergyProduct I ss w
    have shifted := (measurePreserving_add_right (volume : Measure (Euclid n))
      (-s.shift)).quasiMeasurePreserving.ae ih
    filter_upwards [ih, shifted, coordinateEnergyStep_ae I s (-1) u] with z hz hs he
    intro hout
    change z ∉ adjointSupport ss C ∪ (fun x => x + s.shift) '' adjointSupport ss C at hout
    have unshift : z + (-s.shift) ∉ adjointSupport ss C := by
      intro k
      exact hout (Or.inr ⟨_, k, by simp [add_assoc]⟩)
    change energyValue I (coordinateEnergyStep I s (-1) u) z = 0
    rw [he, neg_one_smul, hz (fun mem => hout (Or.inl mem))]
    change z + -s.shift ∉ adjointSupport ss C → energyValue I u (z + -s.shift) = 0 at hs
    rw [hs unshift, sub_zero, smul_zero]

/-- If a bounded operator on the spectators, independent of the tag, fixes the column, then it fixes
the adjoint product of difference quotients of the column. -/
theorem adjointEnergyProduct_fixed (I : F →L[ℝ] H) (J : H →L[ℝ] H)
    (ss : List (CoordinateStep n)) (w : energyGraph n I)
    (h : ∀ᵐ z ∂(volume : Measure (Euclid n)), J (energyValue I w z) = energyValue I w z) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)),
      J (energyValue I (adjointEnergyProduct I ss w) z) =
        energyValue I (adjointEnergyProduct I ss w) z := by
  induction ss with
  | nil => exact h
  | cons s ss ih =>
    let u := adjointEnergyProduct I ss w
    have shifted := (measurePreserving_add_right (volume : Measure (Euclid n))
      (-s.shift)).quasiMeasurePreserving.ae ih
    filter_upwards [ih, shifted, coordinateEnergyStep_ae I s (-1) u] with z hz hs he
    change J (energyValue I (coordinateEnergyStep I s (-1) u) z) =
      energyValue I (coordinateEnergyStep I s (-1) u) z
    rw [he, neg_one_smul, map_smul, map_sub, hz]
    change J (energyValue I u (z + -s.shift)) = energyValue I u (z + -s.shift) at hs
    rw [hs]

end ThermalCrystals.Ground.LiftRegularity

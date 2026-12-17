import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedField
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedFiber
import ThermalCrystals.Ground.LiftSecondTagForm

/-! # IMS for the actual effective receiver field -/

/-! # The same spectator IMS error on an X column -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity

variable {m : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- Integrating the physical slice inequality adds no error to the original
IMS term. This is independent of the y-outer matching law. -/
theorem receiver_seed_column_ims (I : F →L[ℝ] H) (A B : F →L[ℝ] F) (E : H →L[ℝ] V)
    (ims : ∀ v : F, inner ℝ (B (A v)) (A v) ≤ inner ℝ (B v) (A (A v)) + ‖E (I v)‖ ^ 2)
    (v : Column m F) :
    let A' := A.compLpL 2 (volume : Measure (Space m))
    let B' := B.compLpL 2 (volume : Measure (Space m))
    inner ℝ (B' (A' v)) (A' v) ≤ inner ℝ (B' v) (A' (A' v)) +
      ‖E.compLpL 2 volume (I.compLpL 2 volume v)‖ ^ 2 := by
  intro A' B'
  let Av : Column m F := A' v
  let AAv : Column m F := A' Av
  let BAv : Column m F := B' Av
  let Bv : Column m F := B' v
  let Iv : Column m H := I.compLpL 2 volume v
  let EIv : Column m V := E.compLpL 2 volume Iv
  change inner ℝ BAv Av ≤ inner ℝ Bv AAv + ‖EIv‖ ^ 2
  rw [← real_inner_self_eq_norm_sq EIv]
  simp only [L2.inner_def]
  have h₁ := L2.integrable_inner (𝕜 := ℝ) Bv AAv
  have h₂ := L2.integrable_inner (𝕜 := ℝ) EIv EIv
  rw [← integral_add h₁ h₂]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) BAv Av) (h₁.add h₂)
  filter_upwards [A.coeFn_compLpL v, A.coeFn_compLpL Av,
    B.coeFn_compLpL Av, B.coeFn_compLpL v, I.coeFn_compLpL v, E.coeFn_compLpL Iv]
    with x ha haa hba hb hi he
  change Av x = A (v x) at ha
  change AAv x = A (Av x) at haa
  change BAv x = B (Av x) at hba
  change Bv x = B (v x) at hb
  change Iv x = I (v x) at hi
  change EIv x = E (Iv x) at he
  change inner ℝ (BAv x) (Av x) ≤ inner ℝ (Bv x) (AAv x) + inner ℝ (EIv x) (EIv x)
  rw [haa, hba, hb, he, hi, ha, real_inner_self_eq_norm_sq]
  exact ims (v x)

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {m n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 500000 in
/-- Identify the physical tensor coefficient in receiver-outer orientation.
The X kinetic coefficient is still one half. -/
theorem receiver_seed_x_field_pair (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n))) :
    let P := energyTransverse (n := m) I
    let M := receiverSeedXField P B
    ∀ᵐ y ∂volume, ∀ w θ : energyGraph m I,
      inner ℝ (M y w) θ =
        inner ℝ ((B y).compLpL 2 volume (P w)) (P θ) +
          (1 / 2 : ℝ) * ∑ i, inner ℝ (energyGradient I i w) (energyGradient I i θ) := by
  intro P M
  filter_upwards [receiverSeedXField_ae (X := energyGraph m I) (Q := F) (m := m) P B] with y hm
  intro w θ
  change M y = _ at hm
  rw [hm]
  exact receiver_seed_x_fiber_pair I ((B y).compLpL 2 volume) w θ

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The actual effective field has the original spectator carré du champ,
with the same lifted sharp gate on both copies of the X-energy graph. -/
theorem receiver_seed_x_field_ims (I : F →L[ℝ] H) (hinj : Function.Injective I)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] V)
    (compat : I.comp A = K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (ims : ∀ᵐ y ∂volume, ∀ v : F,
      inner ℝ (B y (A v)) (A v) ≤ inner ℝ (B y v) (A (A v)) + ‖E (I v)‖ ^ 2) :
    let T := energyMaskMap (m := m) I hinj A K compat
    let M := receiverSeedXField (energyTransverse (n := m) I) B
    ∀ᵐ y ∂volume, ∀ w : energyGraph m I,
      inner ℝ (M y (T w)) (T w) ≤ inner ℝ (M y w) (T (T w)) +
        ‖E.compLpL 2 volume (energyValue I w)‖ ^ 2 := by
  intro T M
  filter_upwards [receiverSeedXField_ae (X := energyGraph m I) (Q := F) (m := m) (energyTransverse (n := m) I) B, ims] with y hm hb
  intro w
  change M y = _ at hm
  rw [hm]
  exact receiver_seed_x_fiber_mask_ims I A K E compat sym ((B y).compLpL 2 volume)
    (receiver_seed_column_ims I A (B y) E hb) w

end ThermalCrystals.Ground.LiftRegularity

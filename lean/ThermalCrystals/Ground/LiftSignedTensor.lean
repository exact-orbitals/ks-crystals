import ThermalCrystals.Ground.LiftReceiverTensor
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroOnceTensor
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedField
import ThermalCrystals.Ground.LiftSecondTagVaryingForm
import ThermalCrystals.Ground.LiftInteriorSquaredMask
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gain

/-! # Signed tensor tests on the energy graph

The varying form has a negative lower flux. Specializing to the identity
coefficient and negating that flux gives the positive convention used
by the localized X equation. Both use the same density argument.
-/

noncomputable section
open MeasureTheory Set ContinuousLinearMap Filter
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The actual form test sees the squared gate. Both signed sources
have already been multiplied once, and see one copy on the test. -/
def M1FirstTensor (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n))) (A : F →L[ℝ] F)
    (Ω : Set (Space n)) (w : energyGraph n I) (G : Column n H) (S : Column n F) : Prop :=
  ∀ (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : F, let z := A (A v)
    inner ℝ (∫ x, φ x • (secondTagFormAction B (energyTransverse I w)) x) z +
      (1 / 2 : ℝ) * ∑ i, inner ℝ
        (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) • energyGradient I i w x) (I z) =
      inner ℝ (∫ x, φ x • G x) (I (A v)) - inner ℝ (∫ x, φ x • S x) (A v)

set_option maxHeartbeats 1050000 in
/-- In the tensor extension the additional dual source contributes
one adjoint, while the principal coefficient contributes two. -/
theorem m1_first_tensor_extend (I : F →L[ℝ] H) (inj : Function.Injective I)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (cmp : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric) {Ω : Set (Space n)} (ho : IsOpen Ω)
    (w : energyGraph n I) (G : Column n H) (S : Column n F) (law : M1FirstTensor I B A Ω w G S)
    (t : energyGraph n I) (inside : InteriorEnergyTest I Ω t) :
    let θ := transverseMask I A K cmp t
    secondTagVaryingPair I B w (transverseMask I A K cmp θ) =
      inner ℝ G (energyValue I θ) - inner ℝ S (energyTransverse I θ) := by
  intro θ
  let gate := transverseMask (n := n) I A K cmp
  let u := gate (gate w)
  let D := secondTagFormAction B (energyTransverse I w)
  let P := A.adjoint.compLpL 2 (volume : Measure (Space n))
  let R := energyTransverse I u - P (P D) - P S
  let KG := K.compLpL 2 volume G
  have eval (v) : I (A v) = K (I v) := DFunLike.congr_fun cmp v
  have ks (a b : H) : inner ℝ (K a) b = inner ℝ a (K b) := sym a b
  have grad (i : Fin n) : energyGradient I i u =
      K.compLpL 2 volume (K.compLpL 2 volume (energyGradient I i w)) := by
    simp only [u, gate, transverseMask_gradient]
  have tensor (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (sub : tsupport φ ⊆ Ω) (v : F) (_ : True) :
      inner ℝ (∫ x, φ x • energyTransverse I u x) v +
        (1 / 2 : ℝ) * ∑ i, inner ℝ (∫ x,
          fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) • energyGradient I i u x) (I v) =
      inner ℝ (∫ x, φ x • KG x) (I v) + inner ℝ (∫ x, φ x • R x) v := by
    have hm : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
    let d := fun i : Fin n => fun x => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))
    have step (i : Fin n) :
        inner ℝ (∫ x, d i x • energyGradient I i u x) (I v) =
          inner ℝ (∫ x, d i x • energyGradient I i w x) (I (A (A v))) := by
      have md : MemLp (d i) 2 volume :=
        ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hc.fderiv_apply ℝ _)
      rw [grad, tensor_column_map K _ md, tensor_column_map K _ md, eval (A v), eval v, ks, ks]
    have pair (q : Column n F) (z : F) :
        inner ℝ (∫ x, φ x • (P q) x) z = inner ℝ (∫ x, φ x • q x) (A z) := by
      rw [show (∫ x, φ x • (P q) x) = _ from tensor_column_map A.adjoint φ hm q, adjoint_inner_left]
    have h := law φ hs hc sub v
    dsimp only at h
    change inner ℝ (∫ x, φ x • D x) (A (A v)) + _ = _ at h
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => step i)
    change inner ℝ (∫ x, φ x • energyTransverse I u x) v +
      (1 / 2 : ℝ) * (∑ i, inner ℝ (∫ x, d i x • energyGradient I i u x) (I v)) = _
    rw [hsum, show (∫ x, φ x • KG x) = _ from tensor_column_map K φ hm G, ks, ← eval,
      show (∫ x, φ x • R x) = _ from tensor_column_sub φ hs.continuous hc _ _,
      tensor_column_sub φ hs.continuous hc, inner_sub_left, inner_sub_left, pair, pair, pair]
    dsimp only [d]
    linarith only [h]
  have h := energy_equation_of_tensor_tests I inj (fun _ => True) u KG R Ω ho tensor t inside
    (.of_forall fun _ => trivial)
  rw [energy_inner] at h
  have kg (i : Fin n) : inner ℝ (energyGradient I i u) (energyGradient I i t) =
      inner ℝ (energyGradient I i w) (energyGradient I i (gate θ)) := by
    rw [grad, symmetric_column_pair K sym, symmetric_column_pair K sym]
    simp only [θ, gate, transverseMask_gradient]
  simp only [R, KG, P, inner_sub_left, kg, ← fiber_adjoint_pair, symmetric_column_pair K sym] at h
  change inner ℝ D (energyTransverse I (gate θ)) +
    (1/2:ℝ) * (∑ i, inner ℝ (energyGradient I i w) (energyGradient I i (gate θ))) =
    inner ℝ G (energyValue I θ) - inner ℝ S (energyTransverse I θ)
  have tr : energyTransverse I (gate θ) =
      A.compLpL 2 volume (A.compLpL 2 volume (energyTransverse I t)) := rfl
  rw [tr, show energyValue I θ = _ from transverseMask_value I A K cmp t,
    show energyTransverse I θ = _ from transverseMask_transverse I A K cmp t]
  linarith only [h]

set_option maxHeartbeats 850000 in
/-- Use the identity coefficient in X. Its fibre already contains the
true varying y form. The single adjoint in the scalar extension acts
on the signed flux itself. There is no second weight on either source. -/
theorem m1_receiver_x_extend (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (P : H →L[ℝ] H) (cmp : I.comp A = P.comp I)
    (sym : P.toLinearMap.IsSymmetric) {Ω : Set (Space n)} (ho : IsOpen Ω)
    (χ : Cutoff n) (sub : tsupport (⇑χ) ⊆ Ω)
    (w : energyGraph n I) (G : Column n H) (S : Column n F)
    (law : M1ReceiverXTensor I A Ω w G S) :
    M1ReceiverEquation I A P cmp (cutEnergy I χ w)
      (cutColumn χ G - P.compLpL 2 volume (chartError I χ w)) (cutColumn χ S) := by
  let B := constReceiverField (n := n) (ContinuousLinearMap.id ℝ F)
  have act (u : Column n F) : secondTagFormAction B u = u := by
    apply Lp.ext
    have hb : ⇑B =ᵐ[volume] fun _ => ContinuousLinearMap.id ℝ F := constReceiverField_ae _
    filter_upwards [secondTagFormAction_ae B u,hb] with x h e
    rw [h,e]
    <;> rfl
  have tensor : M1FirstTensor I B A Ω w G (-S) := by
    intro φ hs hc inside z
    have hm : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
    have neg : (∫ x, φ x • (-S) x) = -(∫ x, φ x • S x) := by
      rw [← probe_apply hm (-S), ← probe_apply hm S, map_neg]
    simpa only [act, neg, inner_neg_left, sub_neg_eq_add] using law φ hs hc inside z
  apply m1_receiver_cut_equation I A P cmp sym χ w G S
  intro t gate
  have e := m1_first_tensor_extend I inj B A P cmp sym ho w G (-S) tensor
    (cutEnergy I χ t) (cutEnergy_interior I Ω χ sub t)
  simpa only [gate, secondTagVaryingPair, act, transverseMask_cutEnergy, energy_inner,
    inner_neg_left, sub_neg_eq_add] using e

end ThermalCrystals.Ground.LiftRegularity

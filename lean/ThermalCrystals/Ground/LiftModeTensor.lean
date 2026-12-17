import ThermalCrystals.Ground.LiftModeProduct
import ThermalCrystals.Ground.LiftModeTerms
import ThermalCrystals.Ground.LiftColumnTransport
import ThermalCrystals.Ground.LiftMeasuredJet
import ThermalCrystals.Ground.LiftSignedTensor
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeCore

/-! # From scalar product tests to the signed X equation

The measured jet fixes the first X gradients by weak uniqueness. Scalar Y tests
then separate the full graph, and probing the three ordered form terms gives
the paired flux. No higher X derivative is required.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

section

variable {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The one remaining X derivative is placed on the compact test.
There is no second Cartesian derivative on the receiver mode. -/
theorem m1_mode_x_pair (I : E →L[ℝ] H) (A : E →L[ℝ] E) (P : H →L[ℝ] H)
    (cmp : I.comp A = P.comp I) (sym : P.toLinearMap.IsSymmetric) (w : energyGraph n I)
    {T : List (Fin n) → Space n → H} (jet : IsHilbertSobolevJet 1 T)
    (val : P.compLpL 2 volume (energyValue I w) = jetColumn (T []))
    {φ : Space n → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (z : E) (i : Fin n) :
    inner ℝ (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • energyGradient I i w x)
      (I (A (A z))) =
    inner ℝ (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • T [i] x) (I (A z)) := by
  let d := fun x => fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ))
  have md : MemLp d 2 volume :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  have hit : I (A (A z)) = P (I (A z)) := DFunLike.congr_fun cmp (A z)
  have sy (a b : H) : inner ℝ a (P b) = inner ℝ (P a) b := (sym a b).symm
  rw [hit, sy, ← probe_apply md (energyGradient I i w), ← ColumnTransport.probe_map P,
    m1_mode_gradient I P w jet val i, probeJetColumn md (jet.memLp [i] (by simp))]

end

variable {n : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Extend a twice-weighted graph test from scalar Y tensors by adjoint duality. -/
theorem mode_separate (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (J : E →L[ℝ] Column 3 H) (A : E →L[ℝ] E) (u s : E) (g : Column 3 H)
    (test : ∀ (ψ : Phys → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q),
      let z := R.symm (yGraphTest I ψ hs hc θ)
      inner ℝ u (A (A z)) = inner ℝ g (J (A z)) + inner ℝ s (A z)) :
    ∀ z, inner ℝ u (A (A z)) = inner ℝ g (J (A z)) + inner ℝ s (A z) := by
  let r := A.adjoint (A.adjoint u) - (A.adjoint (J.adjoint g) + A.adjoint s)
  have zero : r = 0 := by
    apply m1_mode_core I R
    intro ψ hs hc θ
    simp only [r, inner_sub_left, inner_add_left, adjoint_inner_left, sub_eq_zero]
    exact test ψ hs hc θ
  intro z
  have h : inner ℝ r z = 0 := by rw [zero,inner_zero_left]
  simpa only [r, inner_sub_left, inner_add_left, adjoint_inner_left, sub_eq_zero] using h

private theorem mode_pair (hn : 2 < n) (κ c : ℝ)
    (J : E →L[ℝ] H) (A : E →L[ℝ] E) (P : H →L[ℝ] H)
    (cmp : J.comp A = P.comp J) (sym : P.toLinearMap.IsSymmetric)
    (w : energyGraph n J) {T : List (Fin n) → Space n → H} (jet : IsHilbertSobolevJet 1 T)
    (val : P.compLpL 2 volume (energyValue J w) = jetColumn (T []))
    {φ : Space n → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (b : MemLp φ 2 volume) (z : E) :
    inner ℝ (m1ModeKinetic κ c T φ) (J (A z)) =
      inner ℝ (probe b (m1ModeOrdinary J P w κ c)) (J (A z)) -
        (1/2:ℝ) * ∑ i, inner ℝ
          (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • energyGradient J i w x)
          (J (A (A z))) := by
  rw [m1ModeOrdinary, m1_mode_x_drift hn κ J P w jet val, val, map_add, map_smul,
    probeJetColumn b (jet.memLp [] (by simp)), probe_apply, m1ModeKinetic,
    inner_sub_left, real_inner_smul_left, sum_inner]
  simp_rw [m1_mode_x_pair J A P cmp sym w jet val hs hc z]

/-- Transfer the kinetic correction to the left while restoring the
ordinary source column. The signed flux is unchanged. -/
private theorem mode_source_balance {φ : Space n → ℝ} (b : MemLp φ 2 volume)
    (U S : Column n E) (Y W G : Column n H) (v z : E) (k t : H) {a : ℝ}
    (tested : inner ℝ (probe b U) v =
      inner ℝ (probe b Y + (k + probe b G)) t + inner ℝ (probe b S) z)
    (kinetic : inner ℝ k t = inner ℝ (probe b W) t - a) :
    inner ℝ (∫ x, φ x • U x) v + a =
      inner ℝ (∫ x, φ x • (Y + (W + G)) x) t + inner ℝ (∫ x, φ x • S x) z := by
  have source : inner ℝ (probe b Y + (k + probe b G)) t + a =
      inner ℝ (probe b (Y + (W + G))) t := by
    simp only [map_add, inner_add_left, kinetic]
    rw [add_assoc, add_right_comm _ _ a, sub_add_cancel]
  rw [← probe_apply b U, ← probe_apply b (Y + (W + G)), ← probe_apply b S,
    tested, add_right_comm _ _ a, source]

/-- It suffices to test the remaining receiver form against compact
scalar products. The order-one mode column pays both X kinetic terms.
A acts twice on the form test and once on each source test. -/
theorem m1_mode_balance (hn : 2 < n) (κ c : ℝ) (I : Q →L[ℝ] H)
    (R : E ≃L[ℝ] energyGraph 3 I) (J : E →L[ℝ] Column 3 H) (A : E →L[ℝ] E)
    (P : Column 3 H →L[ℝ] Column 3 H) (cmp : J.comp A = P.comp J)
    (sym : P.toLinearMap.IsSymmetric) (w : energyGraph n J)
    {T : List (Fin n) → Space n → Column 3 H} (jet : IsHilbertSobolevJet 1 T)
    (val : P.compLpL 2 volume (energyValue J w) = jetColumn (T []))
    (Ω : Set (Space n)) (Y G : Column n (Column 3 H)) (S : Column n E)
    (test : ∀ (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ),
      tsupport φ ⊆ Ω →
      let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
      ∀ (ψ : Phys → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q),
        let z := R.symm (yGraphTest I ψ hs hc θ)
        inner ℝ (probe b (energyTransverse J w)) (A (A z)) =
          inner ℝ (probe b Y + (m1ModeKinetic κ c T φ + probe b G)) (J (A z)) +
          inner ℝ (probe b S) (A z)) :
    M1ReceiverXTensor J A Ω w (Y + (m1ModeOrdinary J P w κ c + G)) S := by
  intro φ hs hc sub z
  have b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have tested := mode_separate I R J A (probe b (energyTransverse J w)) (probe b S)
    (probe b Y + (m1ModeKinetic κ c T φ + probe b G)) (test φ hs hc sub) z
  have kinetic := mode_pair hn κ c J A P cmp sym w jet val hs hc b z
  exact mode_source_balance (H := Column 3 H) b (energyTransverse J w) S
    Y (m1ModeOrdinary J P w κ c) G (A (A z)) (A z) (m1ModeKinetic κ c T φ) (J (A z))
    tested kinetic

private theorem mode_form_probe (V : E →L[ℝ] Column 3 Q)
    (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (u uj uk : Column n (Column 3 Q)) {φ : Space n → ℝ} (b : MemLp φ 2 volume) (z : E) :
    inner ℝ (probe b (m1FormTerms V B₂ Bk Bj u uj uk)) z =
      -inner ℝ (secondTagFormAction B₂ (probe b u)) (V z) -
        inner ℝ (secondTagFormAction Bk (probe b uj)) (V z) -
        inner ℝ (secondTagFormAction Bj (probe b uk)) (V z) := by
  simp only [m1FormTerms, map_sub, map_neg, ColumnTransport.probe_map, m1FormFlux, comp_apply,
    inner_sub_left, inner_neg_left, adjoint_inner_left]

/-- Move the two symmetric cutoffs across the scalar pairing. The ordinary
and adjoint terms in d then test exactly the two parts of the cut gradient. -/
private theorem mode_cut_pair (K L : H →L[ℝ] H)
    (symK : ∀ u v, inner ℝ (K u) v = inner ℝ u (K v))
    (symL : ∀ u v, inner ℝ (L u) v = inner ℝ u (L v))
    (D C : E →L[ℝ] H) (Y d h : Column n H) {F : Column n E}
    {φ : Space n → ℝ} (b : MemLp φ 2 volume) (x t g : H) (z : E)
    (grad : g = L t + K (D z)) {p q r : ℝ}
    (form : inner ℝ (probe b F) z = -p - q - r) :
    inner ℝ (probe b (K.compLpL 2 volume Y) +
      (x + probe b (L.compLpL 2 volume d))) t +
      inner ℝ (probe b (D.adjoint.compLpL 2 volume (K.compLpL 2 volume d) +
        C.adjoint.compLpL 2 volume h + F)) z =
    inner ℝ (probe b Y) (K t) + inner ℝ x t + inner ℝ (probe b d) g +
      inner ℝ (probe b h) (C z) - p - q - r := by
  simp only [map_add, inner_add_left, ColumnTransport.probe_map, adjoint_inner_left,
    symK, symL, grad, inner_add_right, form]
  abel

private theorem mode_probe_pair (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (η : Cutoff 3) (j : Fin 3) (Y d h : Column n (Column 3 H))
    (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (u uj uk : Column n (Column 3 Q)) {φ : Space n → ℝ} (b : MemLp φ 2 volume)
    (x : Column 3 H) (z : E) :
    let v := R z
    let a := energyTransverse I v
    inner ℝ (probe b ((tagCutMap η).compLpL 2 volume Y) +
      (x + probe b ((tagCutMap (cutDeriv j η)).compLpL 2 volume d))) (energyValue I v) +
      inner ℝ (probe b (m1ModeFlux I R η j d h B₂ Bk Bj u uj uk)) z =
    inner ℝ (probe b Y) (cutColumn η (energyValue I v)) +
      inner ℝ x (energyValue I v) +
      inner ℝ (probe b d) (energyGradient I j (cutEnergy I η v)) +
      inner ℝ (probe b h) (m1ChartTest I η v) -
      inner ℝ (secondTagFormAction B₂ (probe b u)) a -
      inner ℝ (secondTagFormAction Bk (probe b uj)) a -
      inner ℝ (secondTagFormAction Bj (probe b uk)) a := by
  intro v a
  let V := (energyTransverse (n := 3) I).comp R.toContinuousLinearMap
  exact mode_cut_pair (H := Column 3 H) (F := m1FormTerms V B₂ Bk Bj u uj uk)
    (tagCutMap η) (tagCutMap (cutDeriv j η))
    (cutColumn_symmetric η) (cutColumn_symmetric (cutDeriv j η))
    ((energyGradient I j).comp R.toContinuousLinearMap)
    ((m1ChartTest I η).comp R.toContinuousLinearMap) Y d h b x
    (energyValue I v) (energyGradient I j (cutEnergy I η v)) z
    (cutEnergy_gradient I η v j) (mode_form_probe V B₂ Bk Bj u uj uk b z)

/-- Narrow caller for the actual once-weighted X tensor. Only scalar
products and the measured kinetic column on the seed enter. -/
theorem m1_mode_tensor (hn : 2 < n) (κ c : ℝ)
    (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (A : E →L[ℝ] E) (P : Column 3 H →L[ℝ] Column 3 H)
    (sym : P.toLinearMap.IsSymmetric) (η : Cutoff 3) (j : Fin 3)
    (Ω : Set (Space n)) (Y : Space n × Phys → H) (d h : Column n (Column 3 H))
    (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (u uj uk : Column n (Column 3 Q))
    {T : List (Fin n) → Space n → Column 3 H} (jet : IsHilbertSobolevJet 1 T) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    ∀ (_ : J.comp A = P.comp J) (w : energyGraph n J),
      P.compLpL 2 volume (energyValue J w) = jetColumn (T []) →
      M1ModeProduct κ c I R A η j Ω (energyTransverse J w) T (topZeroSlices Y)
        d h B₂ Bk Bj u uj uk →
      M1ReceiverXTensor J A Ω w
        ((tagCutMap η).compLpL 2 volume (topZeroSlices Y) +
          (m1ModeOrdinary J P w κ c + (tagCutMap (cutDeriv j η)).compLpL 2 volume d))
        (m1ModeFlux I R η j d h B₂ Bk Bj u uj uk) := by
  intro J cmp w val law
  apply m1_mode_balance hn κ c I R J A P cmp sym w jet val
  intro φ hs hc sub b ψ hy cy θ z
  exact (law φ hs hc sub ψ hy cy θ).trans (mode_probe_pair I R η j (topZeroSlices Y) d h
    B₂ Bk Bj u uj uk b (m1ModeKinetic κ c T φ) (A z)).symm

end ThermalCrystals.Ground.LiftRegularity

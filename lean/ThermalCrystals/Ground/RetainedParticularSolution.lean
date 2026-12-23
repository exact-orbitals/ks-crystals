module

public import ThermalCrystals.Ground.RetainedPointwiseAxis

/-! # A particular solution for the directional source

The source `‖X‖⁴ (u · y) / ‖y‖` has an explicit particular solution of order six. Its value at
`X = 0` is a multiple of `(u · y) ‖y‖⁵`, which is not a polynomial. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace
open scoped ContDiff Topology Laplacian
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport AxisBootstrap FactorizedCorner

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

/-- The homogeneous source of the mode after subtracting the radial primitive. -/
def axialSource (z : Chart U.q) : ℂ :=
  (centreCharge M U.nucleus * degreeFourCoeff (2*U.q+3) * ‖z.1‖^4 * ‖z.2‖⁻¹) •
    corner_dipole P.dipole z.2

/-- The particular solution of the equation with the source `axialSource`. -/
def particular (z : Chart U.q) : ℂ :=
  let n := 2*U.q+3
  let r := ‖z.1‖
  let s := ‖z.2‖
  (centreCharge M U.nucleus * (-(degreeFourCoeff n/2)*r^4*s + degreeTwoCoeff n/18*r^2*s^3 - s^5/360)) •
    corner_dipole P.dipole z.2

section Products
variable {k : ℕ} {T : ℝ} {φ : Chart k → ℝ}

/-- Green's identity `∫ f Δφ = ∫ φ g` for a fixed test function `φ`, with both integrands
integrable. -/
private def Tested (T : ℝ) (φ : Chart k → ℝ) (f g : Chart k → ℂ) : Prop :=
  IntegrableOn (fun z => AxisBootstrap.laplacian φ z • f z) (ball 0 T) ∧
  IntegrableOn (fun z => φ z • g z) (ball 0 T) ∧
  (∫ z in ball 0 T, AxisBootstrap.laplacian φ z • f z) = ∫ z in ball 0 T, φ z • g z

private theorem Tested.add {f g p q : Chart k → ℂ} (h : Tested T φ f g) (h' : Tested T φ p q) :
    Tested T φ (fun z => f z + p z) (fun z => g z + q z) := by
  unfold Tested
  simp only [smul_add]
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, ?_⟩
  rw [integral_add h.1 h'.1, integral_add h.2.1 h'.2.1, h.2.2, h'.2.2]

set_option maxHeartbeats 800000 in
private theorem tested_product (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 T) (i : Fin 3) (a b : ℕ) (ha : a ≠ 1) (hb : 0 < b)
    (v : ℂ) :
    Tested T φ (fun z => (‖z.1‖^a * (‖z.2‖^b * z.2 i)) • v)
      (fun z => (a*((a:ℝ)+(2*k+3:ℕ)-2)*‖z.1‖^(a-2) * (‖z.2‖^b * z.2 i) +
        ‖z.1‖^a * (b*((b:ℝ)+3)*(if b = 1 then ‖z.2‖⁻¹ else ‖z.2‖^(b-2))*z.2 i)) • v) := by
  obtain ⟨I,J,E⟩ := cornerGreen_product (d := k)
    (cornerGreen_regular_pow a ha)
    (cornerGreen_regular_dipole (show ContDiff ℝ ∞ (fun t : ℝ => t^b) from
      contDiff_id.pow b) i) hφ hc hs
  have hx (x : MixedSobolev.PartialWaveSpace k) (hne : x ≠ 0) :
      Δ (fun t : MixedSobolev.PartialWaveSpace k => ‖t‖^a) x =
        a*((a:ℝ)+(2*k+3:ℕ)-2)*‖x‖^(a-2) := by
    by_cases h : a = 0
    · subst a; simp [laplacian_const]
    exact laplacian_norm_pow (k := a) hne (by omega)
  have hy (y : Phys) (hne : y ≠ 0) :
      Δ (fun t : Phys => ‖t‖^b * t i) y =
        b*((b:ℝ)+3)*(if b = 1 then ‖y‖⁻¹ else ‖y‖^(b-2))*y i := by
    let l : Phys →L[ℝ] ℝ := EuclideanSpace.proj i
    by_cases h : b = 1
    · subst b
      simpa [l, Real.rpow_neg_one, show (1:ℝ)-2 = -1 by norm_num] using
        laplacian_solid_dipole_power 1 l hne
    rw [ite_eq_right h]
    exact laplacian_norm_pow_mul_linear (k := b) l hne (by omega)
  unfold Tested
  simp only [smul_smul]
  refine ⟨I.smul_const v, (J.smul_const v).congr ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae (cornerGreen_ae_off_axes k)] with z hz
    simp only [hx _ hz.1, hy _ hz.2]
  · rw [integral_smul_const, E, ← integral_smul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (cornerGreen_ae_off_axes k)] with z hz
    simp only [hx _ hz.1, hy _ hz.2]

end Products

set_option maxHeartbeats 1200000 in
/-- The function `particular` solves the equation with the source `axialSource`, also across the
axes `X = 0` and `y = 0`. -/
theorem particular_weakPoisson (T : ℝ) : WeakPoissonOn (ball 0 T) P.particular P.axialSource := by
  intro φ hφ hc hs
  let n := 2*U.q+3
  let ζ := centreCharge M U.nucleus
  let f := fun (i : Fin 3) (z : Chart U.q) =>
    (ζ * (-(degreeFourCoeff n/2)*‖z.1‖^4*‖z.2‖ + degreeTwoCoeff n/18*‖z.1‖^2*‖z.2‖^3 - ‖z.2‖^5/360)
      * z.2 i) • P.dipole i
  let g := fun (i : Fin 3) (z : Chart U.q) =>
    (-2 * (ζ * degreeFourCoeff n * ‖z.1‖^4 * ‖z.2‖⁻¹) * z.2 i) • P.dipole i
  have row (i : Fin 3) : Tested T φ (f i) (g i) := by
    have term := tested_product hφ hc hs i
    have e := ((term 4 1 (by decide) (by decide) ((-ζ*degreeFourCoeff n/2) • P.dipole i)).add
      (term 2 3 (by decide) (by decide) ((ζ*degreeTwoCoeff n/18) • P.dipole i))).add
      (term 0 5 (by decide) (by decide) ((-ζ/360) • P.dipole i))
    convert e using 1
    · funext z
      simp only [f, smul_smul]
      module
    · funext z
      simp only [g, smul_smul, ← add_smul]
      congr 1
      generalize ‖z.2‖⁻¹ = t
      norm_num [degreeFourCoeff, degreeTwoCoeff, n]
      field_simp
      ring
  have all : Tested T φ (fun z => ∑ i, f i z) (fun z => ∑ i, g i z) := by
    simp only [Fin.sum_univ_three]
    exact ((row 0).add (row 1)).add (row 2)
  have eq : Tested T φ P.particular (fun z => (-2:ℝ) • P.axialSource z) := by
    convert all using 1 <;> funext z <;>
      simp only [particular, axialSource, f, g, ζ, n, corner_dipole_apply,
        Complex.real_smul, Finset.mul_sum] <;>
      apply Finset.sum_congr rfl <;> intro i _ <;> push_cast <;> ring
  rw [eq.2.2, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun z => smul_comm _ _ _)

private theorem particular_bound :
    ∃ C ≥ (0 : ℝ), ∀ z : Chart U.q, ‖P.particular z‖ ≤ C * radius z^(6:ℝ) := by
  let n := 2*U.q+3
  let ζ := centreCharge M U.nucleus
  let V := corner_dipole P.dipole
  let C := |degreeFourCoeff n/2| + |degreeTwoCoeff n/18| + 1/360
  have hc : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨|ζ| * C * ‖V‖,by positivity,?_⟩
  intro z
  let R := radius z
  let r := ‖z.1‖
  let s := ‖z.2‖
  have hr : r ≤ R := fst_le_radius z
  have hs : s ≤ R := snd_le_radius z
  have hr0 : 0 ≤ r := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have hR : 0 ≤ R := radius_nonneg _
  have hcoef : |-(degreeFourCoeff n/2)*r^4*s + degreeTwoCoeff n/18*r^2*s^3 - s^5/360| ≤ C*R^5 := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_mul, abs_neg, abs_pow, abs_div, abs_of_nonneg hr0, abs_of_nonneg hs0]
    calc
      _ ≤ |degreeFourCoeff n| / |2| * R^4*R + |degreeTwoCoeff n| / |18| * R^2*R^3 + R^5/|360| := by gcongr
      _ = C*R^5 := by dsimp [C]; norm_num [abs_div]; ring
  unfold particular
  rw [norm_smul, Real.norm_eq_abs, abs_mul, show radius z^(6:ℝ) = R^6 by
    exact_mod_cast Real.rpow_natCast (radius z) 6]
  have hV : ‖V z.2‖ ≤ ‖V‖*R := (V.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hcoef (abs_nonneg ζ)) hV
    (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

private theorem axialSource_integrable (T : ℝ) : IntegrableOn P.axialSource (ball 0 T) := by
  let f := fun z : Chart U.q =>
    (centreCharge M U.nucleus * degreeFourCoeff (2*U.q+3) * ‖z.1‖^4) • corner_dipole P.dipole z.2
  have hc : Continuous f := by unfold f; fun_prop
  have h := corner_poleSmul_locallyIntegrableOn isOpen_univ 0 1 hc.continuousOn
  have eq : P.axialSource = fun z : Chart U.q =>
      ((0:ℝ)*pole (2*U.q+1) z.1 + 1*pole 1 z.2) • f z := by
    funext z
    simp only [f, axialSource, zero_mul, zero_add, one_mul, pole, smul_smul]
    rw [mul_comm ‖z.2‖⁻¹]
  rw [eq]
  exact (h.integrableOn_compact_subset (subset_univ _) (isCompact_closedBall 0 T)).mono_set
    ball_subset_closedBall

/-- The mode after subtracting the radial primitive and before subtracting
the particular solution. -/
def primitiveRemainder (z : Chart U.q) : ℂ :=
  let Z := centreCharge M c
  let ζ := centreCharge M U.nucleus
  let r := ‖z.1‖
  let v := P.value U.q P.component ([],false)
  Real.exp (-(twoHoleKappa Z U.q*r + ζ*‖z.2‖)) • ((v z - v (z.1,-z.2)) / 2) -
    solutionFactor (2*U.q+3) Z (twoHoleKappa Z (U.q+1)) r •
      ((P.coupling z.2 - P.coupling (-z.2)) / 2)

set_option maxHeartbeats 800000 in
/-- The equation of `primitiveRemainder` cannot have the source `axialSource` up to an error
`o(T⁴)`. -/
theorem primitiveRemainder_not_weakPoisson
    {T : ℝ} (hT : 0 < T) (hsep : T < ‖c-U.nucleus‖) {g : Chart U.q → ℂ}
    (hf : IntegrableOn (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
      P.primitiveRemainder g P.axialSource) (ball 0 T))
    (hg : ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ᵐ z ∂volume.restrict (ball 0 r), ‖g z‖ ≤ δ*radius z^(4:ℝ)) :
    ¬ WeakPoissonOn (ball 0 T) P.primitiveRemainder
      (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
        P.primitiveRemainder g P.axialSource) := by
  intro eqn
  let Z := centreCharge M c
  let ζ := centreCharge M U.nucleus
  let W := fun z : Chart U.q => (Z*pole (2*U.q+1) z.1 + ζ*pole 1 z.2) • P.particular z
  have ic : Continuous P.particular := by unfold particular; fun_prop
  have hc : ContinuousOn P.primitiveRemainder (ball 0 T) := by
    have eq : P.primitiveRemainder = fun z => P.axisRemainder z + P.particular z :=
      funext fun z => (sub_add_cancel (P.primitiveRemainder z) (P.particular z)).symm
    rw [eq]
    exact ((P.axisRemainder_continuous hsep).mono ball_subset_closedBall).add ic.continuousOn
  have isrc := P.axialSource_integrable T
  have eq := corner_weakPoisson_sub isOpen_ball eqn (P.particular_weakPoisson T)
    (hc.locallyIntegrableOn measurableSet_ball)
    (ic.continuousOn.locallyIntegrableOn measurableSet_ball)
    hf.locallyIntegrableOn isrc.locallyIntegrableOn
  have split : (fun z => combinedSource Z ζ P.primitiveRemainder g P.axialSource z -
      P.axialSource z) = combinedSource Z ζ P.axisRemainder g W := by
    funext z
    change _ = (Z*pole (2*U.q+1) z.1 + ζ*pole 1 z.2) •
      (P.primitiveRemainder z - P.particular z) + g z + W z
    simp only [combinedSource, W, smul_sub]
    abel
  have integrable : IntegrableOn (combinedSource Z ζ P.axisRemainder g W) (ball 0 T) := by
    rw [← split]
    exact hf.sub isrc
  obtain ⟨C,hC,cap⟩ := P.particular_bound
  have bound : ∃ r > (0:ℝ), ∀ᵐ z ∂volume.restrict (ball 0 r),
      ‖W z‖ ≤ (|Z| + |ζ|) *C*radius z^(6:ℝ)*poles z := by
    refine ⟨T,hT,?_⟩
    have h := combinedSource_on (d := U.q) (u := P.particular) (g := 0) (W := 0)
      (q := 6) (p := 0) (h := 0) (A := C) (B := 0) (C := 0) (r := T) Z ζ
      (Eventually.of_forall cap) (by simp) (by simp)
    simpa only [SourceOn, combinedSource, W, Pi.zero_apply, zero_mul, add_zero] using h
  apply P.axisRemainder_not_weakPoisson hT hsep integrable hg (by positivity) bound
  rw [← split]
  exact eq

end ThermalCrystals.Ground.RetainedSequence.RetainedChart

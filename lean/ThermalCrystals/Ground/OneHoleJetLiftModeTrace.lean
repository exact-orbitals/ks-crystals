import ThermalCrystals.Ground.OneHoleJetLiftModeGlobal
import ThermalCrystals.Ground.LiftPhysicalModeEnergyEquation
import ThermalCrystals.Ground.LiftPhysicalModeTrace
import ThermalCrystals.Ground.LiftSecondTagForm

/-! # The physical shifted Laplacian passes through a single harmonic

The input has already been cut on physical space. The radius below
only bounds the support of a test. Uniqueness of the projected graph
by its value makes the equation global.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private readKinetic test_real_column from ThermalCrystals.Ground.LiftPhysicalModeEnergyEquation

-- Select the ordinary real submodule pairing before specializing to a
-- complex fibre with the identity as its real evaluation map.
private abbrev rawGraphInner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (n : ℕ) (I : K →L[ℝ] K) : Inner ℝ (energyGraph n I) :=
  inferInstance

section
variable {n : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private def rawBallTest (I : K →L[ℝ] K) (G : Column n K) (R : ℝ) (w : energyGraph n I) : Prop :=
  ∀ (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball 0 R → ∀ b : K,
    inner ℝ (∫ x, φ x • energyTransverse I w x) b +
      (1/2:ℝ)*(∑ i, inner ℝ (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) •
        energyGradient I i w x) (I b)) =
    inner ℝ (∫ x, φ x • G x) (I b)

-- Transport the whole test predicate along the graph equality, before
-- expanding its integrals or specializing to a lifted harmonic.
private theorem raw_global_of_balls (I : K →L[ℝ] K) (inj : Function.Injective I)
    (U G : Column n K)
    (rows : ∀ R : ℝ, 0 < R → ∃ v : energyGraph n I,
      energyValue I v = U ∧ rawBallTest I G R v) :
    ∃ w : energyGraph n I, energyValue I w = U ∧
      ∀ θ : energyGraph n I, inner ℝ w θ = inner ℝ G (energyValue I θ) := by
  obtain ⟨w,read,_⟩ := rows 1 zero_lt_one
  have same (R : ℝ) (hR : 0 < R) : rawBallTest I G R w := by
    obtain ⟨v,hv,test⟩ := rows R hR
    have eq : v = w := energyValue_injective (m := n) I inj (hv.trans read.symm)
    exact Eq.subst (motive := rawBallTest I G R) eq test
  refine ⟨w,read,oneHole_global_tensor_law I w G ?_⟩
  intro φ hs hc b
  obtain ⟨r,sub⟩ := hc.isCompact.isBounded.subset_ball (0 : Space n)
  exact same (max r 1) (zero_lt_one.trans_le (le_max_right r 1)) φ hs hc
    (sub.trans (ball_subset_ball (le_max_left r 1))) b

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- The same column as jetColumn (normalizedRealMode d a u), expressed
using the basic harmonic API so that no gauge module is needed here. -/
def oneHoleRawMode (d : ℕ) (a : Fin (2*d+1)) (u : Column 3 H) : Column (2*d+3) H :=
  jetColumn (fun X : PartialWaveSpace d => ‖X‖⁻¹^d • realModeCoefficient ⟨d,a⟩ u ‖X‖)

theorem oneHole_raw_mode_norm (d : ℕ) (a : Fin (2*d+1)) (u : Column 3 H)
    {B : ℝ} (hu : ‖u‖ ≤ B) :
    ‖oneHoleRawMode d a u‖ ≤ Real.sqrt ((partialWaveArea d).toReal * B^2) := by
  obtain ⟨mass,bd⟩ := realMode_form_mass d a u
  rw [lintegral_enorm_sq_eq mass,lintegral_enorm_sq_eq (Lp.memLp u),Lp.toLp_coeFn] at bd
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (partialWaveArea_ne_top d)
    ENNReal.ofReal_ne_top) bd
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)] at h
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    ENNReal.toReal_nonneg)
  simpa only [oneHoleRawMode,jetColumn,dif_pos mass] using h

private theorem raw_mode_zero (d : ℕ) (a : Fin (2*d+1)) :
    oneHoleRawMode d a (0 : Column 3 H) = 0 := by
  have h := oneHole_raw_mode_norm d a (0 : Column 3 H) (le_refl _)
  exact norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _))

/-- Shifted Laplacian on a global physical column with an actual Hessian. -/
def oneHoleShiftedTrace (u : Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H) : Column 3 H :=
  u - (1/2:ℝ) • ∑ i, p i i

private theorem shifted_trace_test (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (p : Fin 3 → Fin 3 → Column 3 H)
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (b : H) :
    inner ℝ (∫ x, φ x • u x) b + (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => g i)) b =
      inner ℝ (∫ x, φ x • oneHoleShiftedTrace u p x) b +
        inner ℝ (∫ x, φ x • (0 : Column 3 H) x) b := by
  refine physical_solid_test_of_trace (ContinuousLinearMap.id ℝ H) u 0
    (oneHoleShiftedTrace u p) g p grad univ ?_ φ hs hc (subset_univ _) b
  intro z
  filter_upwards [Lp.coeFn_sub u ((1/2:ℝ) • ∑ i, p i i),
    Lp.coeFn_smul (1/2:ℝ) (∑ i, p i i),Lp.coeFn_finsetSum Finset.univ (fun i => p i i),
    Lp.coeFn_zero H 2 volume] with x e s t h _
  simp only [oneHoleShiftedTrace,e,Pi.sub_apply,s,Pi.smul_apply,t,Finset.sum_apply,h,
    Pi.zero_apply,ContinuousLinearMap.id_apply,inner_sub_left,real_inner_smul_left,
    inner_zero_left,add_zero]

private theorem raw_id {n : ℕ} (u : Column n H) :
    (ContinuousLinearMap.id ℝ H).compLpL 2 volume u = u := by
  apply Lp.ext
  exact (ContinuousLinearMap.id ℝ H).coeFn_compLpL u

private theorem raw_mode_value (d : ℕ) (a : Fin (2*d+1)) (u : Column 3 H)
    (v : Column (2*d+3) H)
    (read : ⇑v =ᵐ[volume] fun x => ‖x‖⁻¹^d • realModeCoefficient ⟨d,a⟩ u ‖x‖) :
    (ContinuousLinearMap.id ℝ H).compLpL 2 volume v = oneHoleRawMode d a u :=
  (raw_id v).trans (Lp.ext (read.trans (jetColumn_ae (realMode_form_mass d a u).1).symm))

private theorem raw_mode_source_test (d : ℕ) (a : Fin (2*d+1)) (G : Column 3 H)
    (φ : PartialWaveSpace d → ℝ) (b : H) :
    let src := fun (v : Column 3 H) (x : PartialWaveSpace d) =>
      ‖x‖⁻¹^d • realModeCoefficient ⟨d,a⟩ v ‖x‖
    inner ℝ (∫ x, φ x • src G x) b + inner ℝ (∫ x, φ x • src 0 x) b =
      inner ℝ (∫ x, φ x • oneHoleRawMode d a G x) b := by
  intro src
  have test (v : Column 3 H) :
      (∫ x, φ x • src v x) = ∫ x, φ x • oneHoleRawMode d a v x :=
    (test_real_column (realMode_form_mass d a v).1 φ).symm
  have zero : (∫ x, φ x • src 0 x) = 0 := by
    rw [test 0,raw_mode_zero]
    exact integral_eq_zero_of_ae (by
      filter_upwards [Lp.coeFn_zero H 2 volume] with x hx
      simp only [hx,Pi.zero_apply,smul_zero])
  rw [test G,zero,inner_zero_left,add_zero]

private theorem raw_mode_solid (d : ℕ) (a : Fin (2*d+1))
    (u : Column 3 H) (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    {R : ℝ} (η : ℝ → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (sub : tsupport η ⊆ Ioo 0 R) (b : H) :
    let φ := radTest η (sphHarmPoly d a)
    inner ℝ (∫ x, φ x • u x) b + (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => g i)) b =
      inner ℝ (∫ x, φ x • oneHoleShiftedTrace u p x) b +
        inner ℝ (∫ x, φ x • (0 : Column 3 H) x) b := by
  have pos : tsupport η ⊆ Ioi 0 := fun _ h => (sub h).1
  let P := sphHarmPoly d a
  exact shifted_trace_test u g p grad (radTest η P) (contDiff_radTest sm pos cp P)
    (hasCompactSupport_radTest pos cp P) b

variable [TopologicalSpace.SeparableSpace H]

private theorem raw_mode_ball (d : ℕ) (a : Fin (2*d+1))
    (u : Column 3 H) (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) {R : ℝ} (hR : 0 < R) :
    let I := ContinuousLinearMap.id ℝ H
    ∃ w : energyGraph (2*d+3) I, energyValue I w = oneHoleRawMode d a u ∧
      ∀ (φ : PartialWaveSpace d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball 0 R → ∀ b : H,
        inner ℝ (∫ x, φ x • energyTransverse I w x) b +
          (1/2:ℝ)*(∑ i, inner ℝ (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) •
            energyGradient I i w x) (I b)) =
        inner ℝ (∫ x, φ x • oneHoleRawMode d a (oneHoleShiftedTrace u p) x) (I b) := by
  intro I
  let G := oneHoleShiftedTrace u p
  have base : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun i => g i) :=
    Eq.subst (motive := fun f : Column 3 H => HasHilbertWeakGradientN f (fun i => g i))
      (raw_id u).symm weak
  obtain ⟨w,read,_,law⟩ := physical_mode_cartesian_equation (F := H) (H := H)
    I d a u 0 g G base hR (raw_mode_solid d a u g p grad (R := R))
  refine ⟨w,raw_mode_value d a u (energyTransverse I w) read,?_⟩
  intro φ hs hc sub b
  have kin := readKinetic (n := 2*d+3) φ hs hc (fun i => energyGradient I i w) (I b)
  exact (congrArg (fun r : ℝ =>
    inner ℝ (∫ x, φ x • energyTransverse I w x) b + (1/2:ℝ)*r) kin.symm).trans
      ((law φ hs hc sub b).trans (raw_mode_source_test d a G φ b))

attribute [local instance 2200] rawGraphInner

/-- The exact global law, with the same angular index on the value and
on the signed physical shifted trace. -/
theorem oneHole_raw_mode_law (d : ℕ) (a : Fin (2*d+1))
    (u : Column 3 H) (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) :
    let I := ContinuousLinearMap.id ℝ H
    ∃ w : energyGraph (2*d+3) I, energyValue I w = oneHoleRawMode d a u ∧
      ∀ θ, inner ℝ w θ = inner ℝ (oneHoleRawMode d a (oneHoleShiftedTrace u p))
        (energyValue I θ) := by
  intro I
  exact raw_global_of_balls (n := 2*d+3) I (fun _ _ h => h)
    (oneHoleRawMode d a u) (oneHoleRawMode d a (oneHoleShiftedTrace u p))
    (fun R hR => raw_mode_ball d a u g p weak grad (R := R) hR)

end ThermalCrystals.Ground.LiftRegularity

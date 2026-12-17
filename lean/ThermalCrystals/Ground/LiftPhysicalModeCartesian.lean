import ThermalCrystals.Ground.LiftAllModeTests
import ThermalCrystals.Ground.LiftPhysicalModeEquation
import ThermalCrystals.Ground.LiftTransverseMask

/-! # All compact Cartesian tensor tests for one physical lifted mode -/

noncomputable section
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

open private radial_compact from ThermalCrystals.Ground.LiftPhysicalModeTests
open private pairing scalar_pair from ThermalCrystals.Ground.LiftAllModeTests
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance cartesianTestRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

private def obs {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (v : K) (u : Column n K) : Column n ℝ :=
  (innerSL ℝ v).compLpL 2 volume u

private theorem obs_test {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (v : K) (u : Column n K) {φ : Space n → ℝ} (m : MemLp φ 2 volume) :
    (∫ x, φ x * obs v u x)=inner ℝ (∫ x, φ x • u x) v := by
  rw [real_inner_comm]
  simpa only [probe_apply,obs,innerSL_apply_apply,smul_eq_mul] using probe_fiber (innerSL ℝ v) m u

private theorem obs_kin (v : H) (g : Fin n → Column n H) (φ : Space n → ℝ)
    (m : ∀ i, MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ))) 2 volume) :
    (∑ i, ∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ))*obs v (g i) x)=
      inner ℝ (modeKinetic φ (fun i => g i)) v := by
  let p := fun (i : Fin n) x => fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ))
  have mi (i : Fin n) : Integrable (fun x => p i x • g i x) :=
    memLp_one_iff_integrable.mp ((lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).memLp_of_bilin 1 (m i) (Lp.memLp (g i)))
  change (∑ i, ∫ x, p i x * obs v (g i) x) = inner ℝ (∫ x, ∑ i, p i x • g i x) v
  rw [integral_finsetSum _ (fun i _ => mi i),sum_inner]
  exact Finset.sum_congr rfl (fun i _ => obs_test v (g i) (m i))

private theorem obs_radial {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (v : K) (u : Column n K) {p : ℝ → K} (h : ⇑u=ᵐ[volume] fun x => p ‖x‖) :
    ⇑(obs v u)=ᵐ[volume] fun x => inner ℝ v (p ‖x‖) := by
  filter_upwards [h,(innerSL ℝ v).coeFn_compLpL u] with x hp hx
  exact hx.trans (congrArg (inner ℝ v) hp)

/-- Remove the scalar radial restriction for exactly the fibre directions in the input law. -/
theorem mode_cartesian_tests_on (D : F → Prop) (I : F →L[ℝ] H) (w : energyGraph n I) (G : Column n H) (S : Column n F)
    (hn : 2<n) {R : ℝ} (hR : 0<R)
    (U T : ℝ → F) (V J : ℝ → H)
    (uw : ⇑(energyTransverse I w)=ᵐ[volume] fun x => U ‖x‖)
    (vw : ⇑(energyValue I w)=ᵐ[volume] fun x => V ‖x‖)
    (gr : ⇑G=ᵐ[volume] fun x => J ‖x‖) (sr : ⇑S=ᵐ[volume] fun x => T ‖x‖)
    (rad : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η⊆Ioo 0 R → ∀ v : F, D v →
      inner ℝ (∫ x, η ‖x‖ • energyTransverse I w x) v+
      (1/2:ℝ)*inner ℝ (modeKinetic (fun x => η ‖x‖) (fun i => energyGradient I i w)) (I v)=
        inner ℝ (∫ x, η ‖x‖ • G x) (I v)+inner ℝ (∫ x, η ‖x‖ • S x) v) :
    ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 R → ∀ v : F, D v →
      inner ℝ (∫ x, φ x • energyTransverse I w x) v+
      (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => energyGradient I i w)) (I v)=
        inner ℝ (∫ x, φ x • G x) (I v)+inner ℝ (∫ x, φ x • S x) v := by
  intro φ smooth compact region v hv
  let g := fun j => obs (I v) (energyGradient I j w)
  let h := obs (I v) G + obs v S
  let f := (2:ℝ) • (h-obs v (energyTransverse I w))
  let p := fun r => 2*(inner ℝ (I v) (J r)+inner ℝ v (T r)-inner ℝ v (U r))
  have fr : ⇑f=ᵐ[volume] fun x => p ‖x‖ := by
    filter_upwards [Lp.coeFn_smul (2:ℝ) (h-obs v (energyTransverse I w)),Lp.coeFn_sub h (obs v (energyTransverse I w)),
      Lp.coeFn_add (obs (I v) G) (obs v S),obs_radial (I v) G gr,obs_radial v S sr,
      obs_radial v (energyTransverse I w) uw] with x a b c e q t
    change ((2:ℝ) • (h-obs v (energyTransverse I w)) : Column n ℝ) x=_
    simp only [a,Pi.smul_apply,b,Pi.sub_apply,h,c,Pi.add_apply,e,q,t,p,smul_eq_mul]
  have source (χ : Space n → ℝ) (mc : MemLp χ 2 volume) :
      (∫ x, χ x*f x)=2*(inner ℝ (∫ x, χ x • G x) (I v)+inner ℝ (∫ x, χ x • S x) v-
        inner ℝ (∫ x, χ x • energyTransverse I w x) v) := by
    rw [←obs_test (I v) G mc,←obs_test v S mc,←obs_test v (energyTransverse I w) mc,
      ←scalar_pair f mc,←scalar_pair (obs (I v) G) mc,←scalar_pair (obs v S) mc,←scalar_pair (obs v (energyTransverse I w)) mc]
    simp only [f,h,pairing,innerSL_apply_apply,real_inner_smul_left,inner_add_left,inner_sub_left]
  have ann (η : ℝ → ℝ) (sm : ContDiff ℝ ∞ η) (co : HasCompactSupport η) (sub : tsupport η⊆Ioo 0 R) :
      (∫ x : Space n, η ‖x‖*f x) = ∑ i, ∫ x, fderiv ℝ (fun z : Space n => η ‖z‖) x
        (EuclideanSpace.single i (1:ℝ))*g i x := by
    have pos := fun {x} (hx : x∈tsupport η) => (sub hx).1
    have sh : ContDiff ℝ ∞ (fun z : Space n => η ‖z‖) := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      by_cases hx : x=0
      · subst x
        have a : (0:ℝ)∉tsupport η := fun h => (lt_irrefl 0) (pos h)
        exact contDiffAt_const.congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.mp a).comp_tendsto
          (show Tendsto (fun z : Space n => ‖z‖) (𝓝 0) (𝓝 0) by simpa using (continuous_norm (E:=Space n)).tendsto 0))
      · exact sm.contDiffAt.comp x (contDiffAt_norm ℝ hx)
    have cc : HasCompactSupport (fun z : Space n => η ‖z‖) := radial_compact co
    rw [source _ (sh.continuous.memLp_of_hasCompactSupport cc)]
    change _ = ∑ i, ∫ x, _*obs (I v) (energyGradient I i w) x
    rw [obs_kin (I v) (fun i => energyGradient I i w) _ (fun i =>
      ((sh.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport (cc.fderiv_apply ℝ _))]
    linarith only [rad η sm co sub v hv]
  have scalar := all_tests_of_annular_mode hn hR (obs (I v) (energyValue I w)) f g
    (weakGradient_fiber (innerSL ℝ (I v)) _ _ (energyValue_gradient I w))
    (fun r => inner ℝ (I v) (V r)) p (obs_radial (I v) _ vw) fr ann φ smooth compact region
  have kin := obs_kin (I v) (fun i => energyGradient I i w) φ (fun i =>
    ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport (compact.fderiv_apply ℝ _))
  rw [source _ (smooth.continuous.memLp_of_hasCompactSupport compact)] at scalar
  dsimp only [g] at scalar
  rw [kin] at scalar
  linarith only [scalar]

end ThermalCrystals.Ground.LiftRegularity

module

public import ThermalCrystals.TaggedHessianRemoval

/-! # The commutator of a move with the potential -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Spectator
open Interacting
private def headRead (S : Lattice) {n : ℕ} (f : SpinOrbital S) (u : FermionSpace S (n+1)) (y : SectorConfig n) :=
  ∫ t, inner ℂ (f t) (u.val (placeTag 0 y t)) ∂spaceSpinMeasure S

private theorem pair_read (S : Lattice) {n : ℕ} (f g : SpinOrbital S) (u v : FermionSpace S (n+1)) :
    inner ℂ u (createMode g ((createMode f).adjoint v)) =
    ((n+1 : ℝ):ℂ) * ∫ y, inner ℂ (headRead S g u y) (headRead S f v y) ∂fermionConfigMeasure S n := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ ((createMode g).adjoint u).val ((createMode f).adjoint v).val = _
  rw [createMode_adjoint_val,createMode_adjoint_val,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,←mul_assoc,←Complex.ofReal_mul,←sq,Real.sq_sqrt (by positivity),L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [removeMode_ae S g u.val,removeMode_ae S f v.val] with y hu hv
  rw [hu,hv]
  rfl

private theorem head_pair_integrable (S : Lattice) {n : ℕ} (f g : SpinOrbital S) (u v : FermionSpace S (n+1)) :
    Integrable (fun y => inner ℂ (headRead S g u y) (headRead S f v y)) (fermionConfigMeasure S n) := by
  apply (L2.integrable_inner (𝕜:=ℂ) ((insertMode S n g).adjoint u.val) ((insertMode S n f).adjoint v.val)).congr
  filter_upwards [removeMode_ae S g u.val,removeMode_ae S f v.val] with y hu hv
  rw [hu,hv]
  rfl

private theorem tag_test_integrable (S : Lattice) {n : ℕ} (f : SpinOrbital S) (u : SpaceSpinL2 S (n+1)) :
    ∀ᵐ y ∂fermionConfigMeasure S n, Integrable (fun t => inner ℂ (f t) (u (placeTag 0 y t))) (spaceSpinMeasure S) := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SpaceSpin) 0).symm
  have he : MeasurePreserving e (μ.prod ν) (fermionConfigMeasure S (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have m := (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving he.quasiMeasurePreserving
  have sq := he.integrable_comp_of_integrable (Lp.memLp u).norm.integrable_sq
  filter_upwards [m.prodMk_right,sq.prod_left_ae] with y hm hsq
  let U t := u (placeTag 0 y t)
  have mU : MemLp U 2 μ := (memLp_two_iff_integrable_sq_norm hm).mpr hsq
  exact (L2.integrable_inner (𝕜:=ℂ) f (mU.toLp U)).congr (mU.coeFn_toLp.mono fun t ht => congrArg (inner ℂ (f t)) ht)

theorem fibre_ae {S : Lattice} {n : ℕ} {P : SectorConfig (n+1) → Prop}
    (h : ∀ᵐ q ∂fermionConfigMeasure S (n+1), P q) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ∀ᵐ t ∂spaceSpinMeasure S, P (placeTag 0 y t) := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SpaceSpin) 0).symm
  have he : MeasurePreserving e (μ.prod ν) (fermionConfigMeasure S (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ:=ν) (ν:=μ)).quasiMeasurePreserving.ae (he.quasiMeasurePreserving.ae h))

private theorem integral_difference_kernel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b : X → ℂ) (W : X → ℝ) (ha : Integrable a μ) (hb : Integrable b μ)
    (hWa : Integrable (fun t => (W t:ℂ)*a t) μ) (hWb : Integrable (fun t => (W t:ℂ)*b t) μ) :
    inner ℂ (∫ t, (W t:ℂ)*a t ∂μ) (∫ s,b s ∂μ) -
    inner ℂ (∫ t,a t ∂μ) (∫ s,(W s:ℂ)*b s ∂μ) =
      ∫ t, ∫ s, ((W t-W s : ℝ):ℂ) * conj (a t) * b s ∂μ ∂μ := by
  have step (t) : (∫ s, ((W t-W s : ℝ):ℂ) * conj (a t) * b s ∂μ) =
      conj ((W t:ℂ)*a t) * (∫ s,b s ∂μ) - conj (a t) * (∫ s,(W s:ℂ)*b s ∂μ) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_sub (hb.const_mul _) (hWb.const_mul _)]
    apply integral_congr_ae
    exact .of_forall fun s => by simp only [Complex.ofReal_sub,map_mul,Complex.conj_ofReal]; ring
  simp_rw [step]
  rw [integral_sub,integral_mul_const,integral_mul_const,integral_conj,integral_conj]
  · simp only [RCLike.inner_apply]; ring
  · exact ((@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr hWa).mul_const _
  · exact ((@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr ha).mul_const _

/-- **The commutator of a move with a potential** `V`, between two antisymmetric functions, is an
integral over the other electrons and the two positions `t`, `s` of the moved electron with the
factor `V(t) - V(s)`. -/
theorem replacement_potential_difference (S : Lattice) {n : ℕ} (f g : SpinOrbital S)
    (u v Vu Vv : FermionSpace S (n+1)) (V : SectorConfig (n+1) → ℝ)
    (hu : ∀ᵐ q ∂fermionConfigMeasure S (n+1), Vu.val q = (V q : ℂ)*u.val q)
    (hv : ∀ᵐ q ∂fermionConfigMeasure S (n+1), Vv.val q = (V q : ℂ)*v.val q) :
    inner ℂ Vu (createMode g ((createMode f).adjoint v)) -
      inner ℂ u (createMode g ((createMode f).adjoint Vv)) =
    ((n+1 : ℝ):ℂ) * ∫ y, ∫ t, ∫ s,
      ((V (placeTag 0 y t)-V (placeTag 0 y s) : ℝ):ℂ) *
        conj (inner ℂ (g t) (u.val (placeTag 0 y t))) * inner ℂ (f s) (v.val (placeTag 0 y s))
      ∂spaceSpinMeasure S ∂spaceSpinMeasure S ∂fermionConfigMeasure S n := by
  rw [pair_read,pair_read,←mul_sub,←integral_sub (head_pair_integrable ..) (head_pair_integrable ..)]
  congr 1
  apply integral_congr_ae
  filter_upwards [fibre_ae hu,fibre_ae hv,tag_test_integrable S g u.val,tag_test_integrable S f v.val,
    tag_test_integrable S g Vu.val,tag_test_integrable S f Vv.val] with y hu hv ha hb hVa hVb
  let W (t : SpaceSpin) := V (placeTag 0 y t)
  let a (t : SpaceSpin) := inner ℂ (g t) (u.val (placeTag 0 y t))
  let b (t : SpaceSpin) := inner ℂ (f t) (v.val (placeTag 0 y t))
  have left : (fun t => inner ℂ (g t) (Vu.val (placeTag 0 y t))) =ᵐ[spaceSpinMeasure S] fun t => (W t:ℂ)*a t := by
    filter_upwards [hu] with t ht
    simp only [ht,W,a,RCLike.inner_apply]; ring
  have right : (fun t => inner ℂ (f t) (Vv.val (placeTag 0 y t))) =ᵐ[spaceSpinMeasure S] fun t => (W t:ℂ)*b t := by
    filter_upwards [hv] with t ht
    simp only [ht,W,b,RCLike.inner_apply]; ring
  dsimp only [headRead]
  rw [integral_congr_ae left,integral_congr_ae right]
  exact integral_difference_kernel _ a b W ha hb (hVa.congr left) (hVb.congr right)

end ThermalCrystals.Spectator

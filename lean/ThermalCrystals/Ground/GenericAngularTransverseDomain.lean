import ThermalCrystals.Ground.GenericAngularPrimitiveDomain
import ThermalCrystals.Ground.GenericTwoTagExteriorHilbert
import ThermalCrystals.Ground.PartialWaveGradientLinearity

/-! # The physical transverse weak-derivative graph -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
namespace TransverseDomain

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "μ" => (volume : Measure Phys)
local notation "H" => Lp K 2 μ

/-- The Hilbert jet records the form coordinate and all original Cartesian derivatives in y. -/
abbrev Jet (Q K : Type*) [NormedAddCommGroup Q] [NormedAddCommGroup K] :=
  WithLp 2 (Q × PiLp 2 (fun _ : Fin 3 => Lp K 2 μ))

private def value : Jet Q K →L[ℂ] Q := WithLp.fstL 2 ℂ _ _
private def dy (i : Fin 3) : Jet Q K →L[ℂ] H :=
  (PiLp.proj 2 (fun _ : Fin 3 => H) i).comp (WithLp.sndL 2 ℂ _ _)

private def test (φ : Phys → ℝ) (hf : MemLp φ 2 μ) : H →L[ℂ] K :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E:=K)).lpPairing μ 2 2
    ((Complex.ofRealCLM.comp_memLp' hf).toLp (Complex.ofRealCLM ∘ φ))

private theorem test_apply (φ : Phys → ℝ) (hf : MemLp φ 2 μ) (u : H) :
    test φ hf u = ∫ y, φ y • u y := by
  rw [test,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(Complex.ofRealCLM.comp_memLp' hf).coeFn_toLp] with y e
  rw [e]
  exact Complex.coe_smul ..

private def direction (v : Phys) : Jet Q K →L[ℂ] H := ∑ i : Fin 3, (v i : ℂ) • dy i

omit [CompleteSpace Q] [CompleteSpace K] in
private theorem direction_ae (v : Phys) (w : Jet Q K) :
    ⇑(direction v w) =ᵐ[μ] fun y => ∑ i : Fin 3, v i • dy i w y := by
  simp only [direction,sum_apply,smul_apply]
  exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ =>
    (Lp.coeFn_smul (v i : ℂ) (dy i w)).trans (.of_forall fun y => Complex.coe_smul ..))

private def derivativeTest (E : Q →L[ℂ] H) (φ : Phys → ℝ) (hd : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Phys) : Jet Q K →L[ℂ] K :=
  let d := fun y => fderiv ℝ φ y v
  let hφ : MemLp φ 2 μ := hd.continuous.memLp_of_hasCompactSupport hc
  let hd' : MemLp d 2 μ := ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)
  (test d hd').comp (E.comp value) + (test φ hφ).comp (direction v)

/-- The graph is the intersection over all scalar tests and physical directions of
the kernels of the continuous weak-derivative equations. -/
def graph (E : Q →L[ℂ] H) : Submodule ℂ (Jet Q K) :=
  ⨅ (φ : Phys → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Phys),
    (derivativeTest E φ hd hc v).ker

instance (E : Q →L[ℂ] H) : InnerProductSpace ℂ (graph E) := (graph E).innerProductSpace

instance (E : Q →L[ℂ] H) : CompleteSpace (graph E) := by
  have closed : IsClosed (graph E : Set (Jet Q K)) := by
    simp only [graph,Submodule.coe_iInf]
    exact isClosed_iInter fun φ => isClosed_iInter fun hd => isClosed_iInter fun hc =>
      isClosed_iInter fun v => ContinuousLinearMap.isClosed_ker (derivativeTest E φ hd hc v)
  exact closed.completeSpace_coe

omit [CompleteSpace Q] in
/-- The closed Hilbert graph uses the actual Bochner distributional gradient. -/
theorem mem_graph_iff (E : Q →L[ℂ] H) (w : Jet Q K) : w ∈ graph E ↔
    HasHilbertWeakGradient (E w.fst) (fun j => (w.snd j : H)) := by
  simp only [graph,Submodule.mem_iInf,LinearMap.mem_ker]
  unfold HasHilbertWeakGradient
  refine forall_congr' fun φ => forall_congr' fun hd => forall_congr' fun hc => forall_congr' fun v => ?_
  simp only [derivativeTest,ContinuousLinearMap.coe_coe,add_apply,
    ContinuousLinearMap.comp_apply,test_apply]
  rw [add_eq_zero_iff_eq_neg]
  have eqn : (∫ y, φ y • direction v w y) = ∫ y, φ y • ∑ i, v i • dy i w y :=
    integral_congr_ae ((direction_ae v w).mono fun y h => congrArg (fun t : K => φ y • t) h)
  rw [eqn]
  rfl

omit [CompleteSpace Q] in
private theorem graph_projection_injective (E : Q →L[ℂ] H) :
    Function.Injective ((value (Q:=Q) (K:=K)).comp (graph E).subtypeL) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  rw [LinearMap.ker_eq_bot']
  intro w hx
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hx
  · apply PiLp.ext
    intro i
    let z : Jet Q K := 0
    have h0 : z ∈ graph E := (graph E).zero_mem
    have eqval : E w.val.fst = E z.fst := congrArg E hx
    have ae : ⇑(E w.val.fst) =ᵐ[μ] ⇑(E z.fst) := eqval ▸ .rfl
    have h := weakGradientN_unique ae (fun i => (Lp.memLp (w.val.snd i)).locallyIntegrable (by norm_num))
      (fun i => (Lp.memLp (z.snd i)).locallyIntegrable (by norm_num))
      ((mem_graph_iff E _).mp w.property) ((mem_graph_iff E _).mp h0) i
    exact Lp.ext h

/-- A genuine angular transverse chart with all three weak y derivatives, for any
injective spectator form embedding into the actual y-dependent kinetic Hilbert space. -/
def chart (E : Q →L[ℂ] H) (inj : Function.Injective E) : AngularChartDomain (graph E) Q H 3 where
  spectator := value.comp (graph E).subtypeL
  embed := E
  dy i := (dy i).comp (graph E).subtypeL
  spec_inj := graph_projection_injective E
  embed_inj := inj

omit [CompleteSpace Q] in
theorem chart_weak (E : Q →L[ℂ] H) (inj : Function.Injective E) (w : graph E) :
    HasHilbertWeakGradient (fun y => (E ((chart E inj).spectator w)) y)
      (fun i y => ((chart E inj).dy i w : H) y) :=
  (mem_graph_iff E w.val).mp w.property

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine

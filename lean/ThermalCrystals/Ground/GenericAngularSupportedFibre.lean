import ThermalCrystals.Ground.GenericAngularTransverseDomain

/-! # The supported physical spectator and transverse fibres -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "volY" => (volume : Measure Phys)

/-- A bounded scalar multiplier on the transverse variable, with a pointwise
representative independent of the choice of the Hilbert-valued L² class. -/
def scalarMul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (f : Phys → ℂ) (mf : MemLp f ∞ volY) : Lp B 2 volY →L[ℂ] Lp B 2 volY :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E:=B)).holderL volY ∞ 2 2 (mf.toLp f)

theorem scalarMul_ae {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (f : Phys → ℂ) (mf : MemLp f ∞ volY) (u : Lp B 2 volY) :
    ⇑(scalarMul f mf u) =ᵐ[volY] fun y => f y • u y := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ (E:=B)).coeFn_holder (r:=2) (mf.toLp f) u,
    mf.coeFn_toLp] with y hy he
  exact hy.trans (congrArg (· • u y) he)

private def outside {Y : Set Phys} (mY : MeasurableSet Y) : Lp Q 2 volY →L[ℂ] Lp Q 2 volY :=
  scalarMul (Yᶜ.indicator (fun _ => (1:ℂ))) ((memLp_top_const (μ:=volY) (1:ℂ)).indicator mY.compl.nullMeasurableSet)

/-- Zero-extended spectator-form vectors supported on the fixed transverse chart. -/
def supported (Q : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {Y : Set Phys} (mY : MeasurableSet Y) : Submodule ℂ (Lp Q 2 volY) :=
  (outside (Q:=Q) mY).ker

instance {Y : Set Phys} (mY : MeasurableSet Y) : CompleteSpace (supported Q mY) :=
  (outside (Q:=Q) mY).isClosed_ker.completeSpace_coe

omit [CompleteSpace Q] in
theorem mem_supported_iff {Y : Set Phys} (mY : MeasurableSet Y) (f : Lp Q 2 volY) :
    f ∈ supported Q mY ↔ ∀ᵐ y ∂volY, y∉Y → f y=0 := by
  let p := Yᶜ.indicator (fun _ => (1:ℂ))
  let mp : MemLp p ∞ volY := (memLp_top_const (μ:=volY) (1:ℂ)).indicator mY.compl.nullMeasurableSet
  have val := scalarMul_ae p mp f
  change scalarMul p mp f = 0 ↔ _
  constructor
  · intro h
    rw [h] at val
    filter_upwards [val,Lp.coeFn_zero (E:=Q) (p:=2) (μ:=volY)] with y hv h0
    intro no
    simpa [p,no,h0] using hv.symm
  · intro h
    apply Lp.ext
    filter_upwards [val,h,Lp.coeFn_zero (E:=Q) (p:=2) (μ:=volY)] with y hv hs h0
    by_cases yes : y∈Y
    · simpa [p,yes,h0] using hv
    · simpa [p,yes,hs yes,h0] using hv

/-- Lift a genuine spectator form embedding pointwise in y on the fixed chart. -/
def embed (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y) :
    supported Q mY →L[ℂ] Lp K 2 volY := (E.compLpL 2 volY).comp (supported Q mY).subtypeL

omit [CompleteSpace Q] [CompleteSpace K] in
theorem embed_ae (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y) (u : supported Q mY) :
    ⇑(embed E mY u) =ᵐ[volY] fun y => E (u.val y) := E.coeFn_compLp u.val

omit [CompleteSpace Q] [CompleteSpace K] in
theorem embed_injective (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y) :
    Function.Injective (embed E mY) := by
  intro u v same
  apply Subtype.ext
  apply Lp.ext
  have eqn : ⇑(embed E mY u) =ᵐ[volY] ⇑(embed E mY v) := same ▸ .rfl
  exact ((embed_ae E mY u).symm.trans (eqn.trans (embed_ae E mY v))).mono fun _ h => inj h

/-- An injective Hilbert form embedding into a separable kinetic fibre already
supplies separability of the form Hilbert space. -/
theorem separable_of_embedding [TopologicalSpace.SeparableSpace K] (E : Q →L[ℂ] K)
    (inj : Function.Injective E) : TopologicalSpace.SeparableSpace Q := by
  have closed : E.adjoint.range.topologicalClosure = ⊤ := by
    rw [←E.orthogonal_ker,LinearMap.ker_eq_bot.mpr inj,Submodule.bot_orthogonal_eq_top]
  have dense : DenseRange E.adjoint := Submodule.dense_iff_topologicalClosure_eq_top.mpr closed
  exact dense.separableSpace E.adjoint.continuous

/-- The native y-H¹ graph for a compactly supported spectator column. The form and
kinetic coordinates agree with their physical representatives almost everywhere. -/
def supportedChart (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y) :
    AngularChartDomain (graph (embed E mY)) (supported Q mY) (Lp K 2 volY) 3 :=
  chart (embed E mY) (embed_injective E inj mY)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

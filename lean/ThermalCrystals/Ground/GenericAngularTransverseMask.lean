import ThermalCrystals.Ground.GenericAngularSupportedFibre
import ThermalCrystals.Ground.GenericProductChartMultiplier

/-! # The physical transverse cutoff and spectator action on the common weak graph -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "volY" => (volume : Measure Phys)

section Multiplier
variable {B D : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The same bounded real cutoff multiplies an operator acting only on spectators. -/
def observe (T : B →L[ℂ] D) (f : Phys → ℝ) (mf : MemLp f ∞ volY) :
    Lp B 2 volY →L[ℂ] Lp D 2 volY :=
  (scalarMul (Complex.ofRealCLM ∘ f) (Complex.ofRealCLM.comp_memLp' mf)).comp (T.compLpL 2 volY)

theorem observe_ae (T : B →L[ℂ] D) (f : Phys → ℝ) (mf : MemLp f ∞ volY) (u : Lp B 2 volY) :
    ⇑(observe T f mf u) =ᵐ[volY] fun y => f y • T (u y) := by
  filter_upwards [scalarMul_ae _ (Complex.ofRealCLM.comp_memLp' mf) (T.compLp u),T.coeFn_compLp u] with y hy he
  exact hy.trans (by rw [he]; exact Complex.coe_smul ..)

end Multiplier

private def supportedObserve (T : Q →L[ℂ] Q) {Y : Set Phys} (mY : MeasurableSet Y)
    (f : Phys → ℝ) (mf : MemLp f ∞ volY) : supported Q mY →L[ℂ] supported Q mY :=
  ((observe T f mf).comp (supported Q mY).subtypeL).codRestrict _ fun u => by
    apply (mem_supported_iff ..).mpr
    filter_upwards [(mem_supported_iff ..).mp u.property,observe_ae T f mf u.val] with y out eqn
    intro no
    change observe T f mf u.val y = 0
    rw [eqn,out no,map_zero,smul_zero]

private theorem observe_selfAdjoint (T : K →L[ℂ] K) (ht : T.adjoint=T) (f : Phys → ℝ)
    (mf : MemLp f ∞ volY) : (observe T f mf).adjoint=observe T f mf := by
  apply LinearMap.IsSymmetric.clm_adjoint_eq
  intro u v
  simp only [ContinuousLinearMap.coe_coe,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [observe_ae T f mf u,observe_ae T f mf v] with y hy hz
  rw [hy,hz,←Complex.coe_smul,←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  rw [←T.adjoint_inner_left,ht]

omit [CompleteSpace K] in
private theorem observe_commute (T : K →L[ℂ] K) (f g : Phys → ℝ) (mf : MemLp f ∞ volY)
    (mg : MemLp g ∞ volY) (u : Lp K 2 volY) :
    observe T f mf (observe T g mg u) = observe T g mg (observe T f mf u) := by
  apply Lp.ext
  filter_upwards [observe_ae T f mf (observe T g mg u),observe_ae T g mg (observe T f mf u),
    observe_ae T f mf u,observe_ae T g mg u] with y a b c d
  rw [a,b,c,d,T.map_smul_of_tower,T.map_smul_of_tower,smul_comm]

/-- The transverse derivative of the fixed outer cutoff in physical coordinates. -/
def cutoffPartial (f : Phys → ℝ) (i : Fin 3) (y : Phys) := fderiv ℝ f y (EuclideanSpace.single i 1)

private theorem partial_mem {f : Phys → ℝ} (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : Fin 3) :
    MemLp (cutoffPartial f i) ∞ volY :=
  ((hd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
    (hc.fderiv_apply ℝ _) volume

private def liftJet {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (first : Jet V U →L[ℂ] V) (d : Fin 3 → Jet V U →L[ℂ] Lp U 2 volY) :
    Jet V U →L[ℂ] Jet V U :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V _).symm.toContinuousLinearMap.comp (first.prod
    ((PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi d)))

/-- On the physical transverse graph the operator is η(y) times the spectator
multiplier. Its transverse commutators are exactly (∂ᵢη)(y) times that same multiplier. -/
def mask (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
    (TQ : Q →L[ℂ] Q) (TK : K →L[ℂ] K) (same : ∀ q, E (TQ q)=TK (E q)) (self : TK.adjoint=TK)
    (f : Phys → ℝ) (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f) : (supportedChart E inj mY).Mask := by
  let F := supported Q mY
  let H := Lp K 2 volY
  let e := embed E mY
  let mf := smooth.continuous.memLp_top_of_hasCompactSupport compact volume
  let d i := cutoffPartial f i
  let md i := partial_mem smooth compact i
  let top := supportedObserve TQ mY f mf
  let base := observe TK f mf
  let deriv i := observe TK (d i) (md i)
  let first : Jet F K →L[ℂ] F := WithLp.fstL 2 ℂ _ _
  let grad i : Jet F K →L[ℂ] H := (PiLp.proj 2 (fun _ : Fin 3 => H) i).comp (WithLp.sndL 2 ℂ _ _)
  let L := liftJet (top.comp first) (fun i => base.comp (grad i)+(deriv i).comp (e.comp first))
  have bridge (q : F) : e (top q)=base (e q) := by
    apply Lp.ext
    filter_upwards [embed_ae E mY (top q),observe_ae TQ f mf q.val,observe_ae TK f mf (e q),
      embed_ae E mY q] with y ht hu hk hq
    change e (top q) y=base (e q) y
    rw [ht,hk,hq]
    change E (observe TQ f mf q.val y)=_
    rw [hu,E.map_smul_of_tower,same]
  have preserves (w : graph e) : L w.val ∈ graph e := by
    apply (mem_graph_iff ..).mpr
    let u := e w.val.fst
    let g i : H := w.val.snd i
    have weak := (mem_graph_iff e w.val).mp w.property
    have mapped := chartWeak_map TK (Lp.memLp u) (fun i => Lp.memLp (g i)) weak
    have applied := mapped.smooth_smul ((TK.comp_memLp' (Lp.memLp u)).locallyIntegrable (by norm_num))
      (fun i => (TK.comp_memLp' (Lp.memLp (g i))).locallyIntegrable (by norm_num)) smooth
    apply chartWeakGradient_congr_ae applied
    · change (fun y => f y • TK (u y)) =ᵐ[volY] ⇑(e (top w.val.fst))
      rw [bridge]; exact (observe_ae TK f mf u).symm
    · intro i
      change (fun y => d i y • TK (u y)+f y • TK (g i y)) =ᵐ[volY] ⇑(base (g i)+deriv i u)
      filter_upwards [Lp.coeFn_add (base (g i)) (deriv i u),observe_ae TK f mf (g i),observe_ae TK (d i) (md i) u]
        with y add one two
      rw [add]
      change _ = base (g i) y + deriv i u y
      rw [one,two,add_comm]
  let lift := (L.comp (graph e).subtypeL).codRestrict _ preserves
  exact {
    full := lift
    form := top
    value := base
    derivative := deriv
    spec := fun _ => rfl
    same := bridge
    selfAdjoint := observe_selfAdjoint TK self f mf
    leibniz := fun _ _ => rfl
    commute := fun i h => observe_commute TK (d i) f (md i) mf h }

section Readout

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
    (TQ : Q →L[ℂ] Q) (TK : K →L[ℂ] K) (same : ∀ q, E (TQ q)=TK (E q)) (self : TK.adjoint=TK)
    (f : Phys → ℝ) (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
local notation "J" => mask E inj mY TQ TK same self f smooth compact

omit [CompleteSpace Q] in
theorem mask_value_ae (u : Lp K 2 volY) :
    ⇑((J).value u) =ᵐ[volY] fun y => f y • TK (u y) :=
  observe_ae TK f (smooth.continuous.memLp_top_of_hasCompactSupport compact volume) u

omit [CompleteSpace Q] in
theorem mask_derivative_ae (i : Fin 3) (u : Lp K 2 volY) :
    ⇑((J).derivative i u) =ᵐ[volY] fun y => cutoffPartial f i y • TK (u y) :=
  observe_ae TK (cutoffPartial f i) (partial_mem smooth compact i) u

omit [CompleteSpace Q] in
theorem mask_form_ae (u : supported Q mY) :
    ⇑(((J).form u).val) =ᵐ[volY] fun y => f y • TQ (u.val y) :=
  observe_ae TQ f (smooth.continuous.memLp_top_of_hasCompactSupport compact volume) u.val

end Readout

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

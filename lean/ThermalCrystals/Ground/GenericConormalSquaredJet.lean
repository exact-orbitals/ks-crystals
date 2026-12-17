import ThermalCrystals.Ground.GenericConormalUnweightedCosts
import ThermalCrystals.Ground.GenericAngularTransverseMask

/-! # Full chart-graph norm of the physical twice-masked test -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
open private value dy from ThermalCrystals.Ground.GenericAngularTransverseDomain
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace F] in
/-- A fixed smooth scalar cutoff and a compatible spectator operator send any
true energy jet to its physical product-rule test graph. Its full graph norm costs
one fixed-volume constant, including the derivative of the scalar cutoff. -/
theorem masked_graph_retest (E : F →L[ℂ] H) (J : F →L[ℂ] F) (K : H →L[ℂ] H) (same : ∀ f, E (J f)=K (E f))
    {χ : Phys → ℝ} (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ) :
    ∃ B : ℝ, 0≤B ∧ ∀ (z : TransverseDomain.graph (E.compLpL 2 μ)) {O : Set Phys} {D : F → Prop}
      (w : ProductChartGraph 3 F H), w∈productChartCore E O D →
      (⇑w.1 =ᵐ[μ] fun x => χ x • J (z.val.fst x)) → ‖w‖≤B*‖z‖ := by
  let V := TransverseDomain.graph (E.compLpL 2 μ)
  let vx : V →L[ℂ] Lp F 2 μ := value.comp (TransverseDomain.graph (E.compLpL 2 μ)).subtypeL
  let dx (i : Fin 3) : V →L[ℂ] Lp H 2 μ := (dy i).comp (TransverseDomain.graph (E.compLpL 2 μ)).subtypeL
  let d (i : Fin 3) (x : Phys) := fderiv ℝ χ x (EuclideanSpace.single i (1:ℝ))
  have mg := smooth.continuous.memLp_top_of_hasCompactSupport compact volume
  have md (i : Fin 3) : MemLp (d i) ∞ μ := ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport (compact.fderiv_apply ℝ _) volume
  let val : V →L[ℂ] Lp F 2 μ := (TransverseDomain.observe J χ mg).comp vx
  let grad (i : Fin 3) : V →L[ℂ] Lp H 2 μ := ((TransverseDomain.observe K (d i) (md i)).comp ((E.compLpL 2 μ).comp vx))+
    ((TransverseDomain.observe K χ mg).comp (dx i))
  let A : V →L[ℂ] ProductChartGraph 3 F H := val.prod (ContinuousLinearMap.pi grad)
  refine ⟨‖A‖,A.opNorm_nonneg,?_⟩
  intro z O D w mem hw
  have hz := (TransverseDomain.mem_graph_iff (E.compLpL 2 μ) _).mp z.property
  let u := E.compLp z.val.fst
  let du := fun i : Fin 3 => z.val.snd i
  have hm := chartWeak_map K (Lp.memLp u) (fun i => Lp.memLp (du i)) hz
  have m := K.comp_memLp u
  have mn i := K.comp_memLp (du i)
  have jet := hm.smooth_smul (m.locallyIntegrable (by norm_num)) (fun i => (mn i).locallyIntegrable (by norm_num)) smooth
  have data : (fun x => χ x • K (u x)) =ᵐ[μ] ⇑(E.compLp w.1) := by
    filter_upwards [E.coeFn_compLp w.1,E.coeFn_compLp z.val.fst,hw] with x he hz hv
    change χ x • K (E.compLp z.val.fst x)=_
    rw [he,hv,E.map_smul_of_tower,hz,same]
  have derivative (i : Fin 3) : (fun x => d i x • K (u x)+χ x • K (du i x)) =ᵐ[μ] ⇑(grad i z) := by
    filter_upwards [TransverseDomain.observe_ae K (d i) (md i) u,TransverseDomain.observe_ae K χ mg (du i),
      Lp.coeFn_add (TransverseDomain.observe K (d i) (md i) u) (TransverseDomain.observe K χ mg (du i))] with x h₁ h₂ h
    exact (h.trans (congrArg₂ (·+·) h₁ h₂)).symm
  have zg := chartWeakGradient_congr_ae jet data derivative
  have wval : w.1=TransverseDomain.observe J χ mg z.val.fst := Lp.ext (hw.trans (Filter.EventuallyEq.symm (TransverseDomain.observe_ae J χ mg z.val.fst)))
  have wgrad (i : Fin 3) : w.2 i=grad i z := by
    apply Lp.ext
    exact weakGradientN_unique (.rfl : ⇑(E.compLp w.1) =ᵐ[μ] _) (fun i => (Lp.memLp (w.2 i)).locallyIntegrable (by norm_num))
      (fun i => (Lp.memLp (grad i z)).locallyIntegrable (by norm_num)) (productChartCore_weakGradient E mem) zg i
  have eq : w=A z := Prod.ext wval (funext wgrad)
  rw [eq]
  exact A.le_opNorm z

end ThermalCrystals.Ground.ColumnEngine

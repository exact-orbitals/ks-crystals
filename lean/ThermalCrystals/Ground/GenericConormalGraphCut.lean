import ThermalCrystals.Ground.GenericConormalSquaredJet

/-! # Relocalizing chart graph columns and their actual conormal derivative -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "X(" E ")" => TransverseDomain.graph (ContinuousLinearMap.compLpL 2 μ E)

namespace TransverseDomain
/-- Multiplication on a form graph by its bounded spectator mask and a smooth
compact scalar cutoff. The generator on the resulting graph is identified
with both terms of the actual conormal product rule. -/
theorem exists_conormal_cut (E : F →L[ℂ] H) (J : F →L[ℂ] F) (K : H →L[ℂ] H)
    (same : ∀ f, E (J f)=K (E f)) (χ : Phys → ℝ) (sm : ContDiff ℝ ∞ χ)
    (cp : HasCompactSupport χ) (z : X(E)) :
    ∃ w : X(E),
      (⇑w.val.fst =ᵐ[μ] fun x => χ x • J (z.val.fst x)) ∧
      ∀ V : ConormalGenerator, V.ofGradient (fun i => w.val.snd i) =ᵐ[μ] fun x =>
        V.testDerivative χ x • K (E (z.val.fst x))+χ x • K (V.ofGradient (fun i => z.val.snd i) x) := by
  let u := E.compLp z.val.fst
  let du := fun i : Fin 3 => z.val.snd i
  let d := fun (i : Fin 3) (x : Phys) => fderiv ℝ χ x (EuclideanSpace.single i (1:ℝ))
  let m := sm.continuous.memLp_top_of_hasCompactSupport cp volume
  have md (i : Fin 3) : MemLp (d i) ∞ μ :=
    ((sm.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport (cp.fderiv_apply ℝ _) volume
  let v := observe J χ m z.val.fst
  let g := fun i : Fin 3 => observe K (d i) (md i) u+observe K χ m (du i)
  have val := observe_ae J χ m z.val.fst
  have grad (i : Fin 3) : ⇑(g i) =ᵐ[μ] fun x => d i x • K (u x)+χ x • K (du i x) := by
    filter_upwards [Lp.coeFn_add (observe K (d i) (md i) u) (observe K χ m (du i)),
      observe_ae K (d i) (md i) u,observe_ae K χ m (du i)] with x hx ha hb
    exact hx.trans (congrArg₂ (·+·) ha hb)
  have weak := (mem_graph_iff (E.compLpL 2 μ) z.val).mp z.property
  have mapped := chartWeak_map K (Lp.memLp u) (fun i => Lp.memLp (du i)) weak
  have applied := mapped.smooth_smul ((K.comp_memLp u).locallyIntegrable (by norm_num))
    (fun i => (K.comp_memLp (du i)).locallyIntegrable (by norm_num)) sm
  have ev : (fun x => χ x • K (u x)) =ᵐ[μ] ⇑(E.compLp v) := by
    filter_upwards [val,E.coeFn_compLp v,E.coeFn_compLp z.val.fst] with x hv he hu
    change χ x • K (E.compLp z.val.fst x)=E.compLp v x
    rw [he,show v x=χ x • J (z.val.fst x) from hv, E.map_smul_of_tower,same,hu]
  let jet : Jet (Lp F 2 μ) H := WithLp.toLp 2 (v, WithLp.toLp 2 g)
  let w : X(E) := ⟨jet,(mem_graph_iff (E.compLpL 2 μ) jet).mpr (chartWeakGradient_congr_ae applied ev (fun i => (grad i).symm))⟩
  refine ⟨w,val,fun V => ?_⟩
  filter_upwards [ae_all_iff.mpr grad,E.coeFn_compLp z.val.fst] with x hx he
  change (∑ i : Fin 3, V.coeff i x • g i x)=_
  simp only [hx,smul_add,Finset.sum_add_distrib,smul_smul,ConormalGenerator.testDerivative,
    ConormalGenerator.ofGradient,map_sum,ContinuousLinearMap.map_smul_of_tower,Finset.smul_sum]
  rw [←Finset.sum_smul,show u x=E (z.val.fst x) from he]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine

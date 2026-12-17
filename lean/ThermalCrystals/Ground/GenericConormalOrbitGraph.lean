import ThermalCrystals.Ground.GenericConormalFormDifference
import ThermalCrystals.Ground.GenericConormalQuotientSection

/-! # Finite conormal flow in the original form and Cartesian gradient graph -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private norm_pull_unit from ThermalCrystals.Ground.GenericConormalDifferenceMass
open private scale_change from ThermalCrystals.Ground.GenericConormalMovedCoefficients
open private flow_norm from ThermalCrystals.Ground.GenericConormalQuotientBudget
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "X(" E ")" => TransverseDomain.graph (ContinuousLinearMap.compLpL 2 μ E)

/-- Physical Cartesian x-derivatives after a finite rotation or dilation. -/
def pulledDx (V : ConormalGenerator) (t : ℝ) (g : Fin 3 → Lp H 2 μ) (i : Fin 3) : Lp H 2 μ :=
  ∑ j : Fin 3, (V.flowMap t (EuclideanSpace.single i 1)) j • V.pullColumn t (g j)

omit [CompleteSpace H] in
private theorem pulledDx_ae (V : ConormalGenerator) (t : ℝ) (g : Fin 3 → Lp H 2 μ) (i : Fin 3) :
    ⇑(V.pulledDx t g i) =ᵐ[μ] V.flowGradient t (fun j => g j) i := by
  let c := fun j : Fin 3 => (V.flowMap t (EuclideanSpace.single i 1)) j
  let h := fun j : Fin 3 => c j • V.pullColumn t (g j)
  have rep (j : Fin 3) : ⇑(h j) =ᵐ[μ] fun x => c j • g j (V.flow t x) := by
    filter_upwards [Lp.coeFn_smul (c j) (V.pullColumn t (g j)), V.pullColumn_ae t (g j)] with x hs hp
    exact hs.trans (congrArg (c j • ·) hp)
  exact (Lp.coeFn_finsetSum Finset.univ h).trans (eventuallyEq_sum fun j _ => rep j)

/-- The original graph action of the finite flow, recording the carried value
and the Cartesian gradient of that same value. -/
def pullGraph (V : ConormalGenerator) (t : ℝ) (E : F →L[ℂ] H) (z : X(E)) : X(E) := by
  let d := V.pulledDx t (fun j => z.val.snd j)
  let p : TransverseDomain.Jet (Lp F 2 μ) H :=
    WithLp.toLp 2 (V.pullColumn t z.val.fst, WithLp.toLp 2 d)
  refine ⟨p,(TransverseDomain.mem_graph_iff (E.compLpL 2 μ) p).mpr ?_⟩
  have origin := (TransverseDomain.mem_graph_iff (E.compLpL 2 μ) z.val).mp z.property
  change HasHilbertWeakGradient (E.compLp (V.pullColumn t z.val.fst)) (fun j => d j)
  rw [V.pullColumn_comp]
  exact chartWeakGradient_congr_ae (V.weakGradient_flow t origin) (V.pullColumn_ae t _).symm
    (fun i => (V.pulledDx_ae t _ i).symm)

omit [CompleteSpace F] [CompleteSpace H] in
private theorem lp_injective (E : F →L[ℂ] H) (inj : Function.Injective E) :
    Function.Injective (E.compLpL 2 μ) := by
  intro a b eq
  apply Lp.ext
  filter_upwards [E.coeFn_compLp a,E.coeFn_compLp b,Lp.ext_iff.mp eq] with x ha hb hx
  exact inj (ha.symm.trans (hx.trans hb))

omit [CompleteSpace F] in
private theorem square (E : F →L[ℂ] H) (w : X(E)) :
    ‖w‖^2=‖w.val.fst‖^2+∑ i, ‖w.val.snd i‖^2 := by
  change ‖w.val‖^2=_
  rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]

omit [CompleteSpace F] in
private theorem graph_bound (V : ConormalGenerator) (E : F →L[ℂ] H) (d : X(E)) :
    ∃ M : ℝ, 0≤M ∧ ∀ t : ℝ, |t|≤1 → ‖V.pullGraph t E d‖≤M := by
  let b := Real.sqrt ((Real.exp 1)^3)
  let a := ∑ j : Fin 3, Real.exp 1*(b*‖d.val.snd j‖)
  let c := (b*‖d.val.fst‖)^2+3*a^2
  have b0 : 0≤b := Real.sqrt_nonneg _
  have a0 : 0≤a := Finset.sum_nonneg fun _ _ => by positivity
  have c0 : 0≤c := by dsimp [c];positivity
  refine ⟨Real.sqrt c,Real.sqrt_nonneg _,fun t ht => ?_⟩
  have entry (i j : Fin 3) : |(V.flowMap t (EuclideanSpace.single i 1)) j|≤Real.exp 1 := by
    have e := PiLp.norm_apply_le (V.flowMap t (EuclideanSpace.single i 1)) j
    rw [Real.norm_eq_abs,V.flowMap_apply,flow_norm,PiLp.norm_single,norm_one,mul_one] at e
    simpa only [V.flowMap_apply] using e.trans (scale_change V ht).1
  have dx (i : Fin 3) : ‖(V.pullGraph t E d).val.snd i‖≤a := by
    change ‖∑ j : Fin 3, (V.flowMap t (EuclideanSpace.single i 1)) j • V.pullColumn t (d.val.snd j)‖≤a
    apply (norm_sum_le _ _).trans (Finset.sum_le_sum _)
    intro j _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (entry i j) (norm_pull_unit V ht _) (norm_nonneg _) (Real.exp_pos _).le
  have g := Finset.sum_le_sum fun (i:Fin 3) (_ : i∈Finset.univ) =>
    pow_le_pow_left₀ (norm_nonneg _) (dx i) 2
  have gc : ∑ i : Fin 3, ‖(V.pullGraph t E d).val.snd i‖^2≤3*a^2 := by simpa using g
  apply (Real.le_sqrt (norm_nonneg _) c0).mpr
  rw [square]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_pull_unit V ht d.val.fst) 2) gc

/-- If the actual generator of an H¹ form column is itself in the chart
graph, its finite differences are uniformly bounded in the entire graph,
including every shifted kinetic gradient. The second Cartesian derivatives
of the original column are never taken individually. -/
theorem graph_difference_bound (V : ConormalGenerator) (E : F →L[ℂ] H) (inj : Function.Injective E)
    (u d : X(E)) (actual : ⇑(E.compLp d.val.fst) =ᵐ[μ] V.ofGradient (fun i => u.val.snd i)) :
    ∃ M : ℝ, 0≤M ∧ ∀ t : ℝ, |t|≤1 → ‖V.pullGraph t E u-u‖≤|t| *M := by
  let A := E.compLpL 2 μ
  let chart := TransverseDomain.chart A (lp_injective E inj)
  let B := A.comp chart.spectator
  have obs (w : X(E)) (t : ℝ) : B (V.pullGraph t E w)=V.pullColumn t (E.compLp w.val.fst) :=
    V.pullColumn_comp t E w.val.fst
  have injB : Function.Injective B := (lp_injective E inj).comp chart.spec_inj
  obtain ⟨M,hM,cap⟩ := V.graph_bound E d
  refine ⟨M,hM,fun t ht => ?_⟩
  have init : V.pullGraph 0 E u=u := by
    apply injB
    rw [obs]
    change V.pullColumn 0 (E.compLp u.val.fst)=E.compLp u.val.fst
    exact Lp.ext (by simpa only [flow_zero] using V.pullColumn_ae 0 (E.compLp u.val.fst))
  conv_lhs => arg 1;arg 2;rw [←init]
  exact V.difference_of_observed_orbit B injB ht (fun s => V.pullGraph s E u) (fun s => V.pullGraph s E d)
    cap (E.compLp u.val.fst) (E.compLp d.val.fst) (fun i => u.val.snd i)
    ((TransverseDomain.mem_graph_iff A u.val).mp u.property) actual (obs u) (obs d)

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator

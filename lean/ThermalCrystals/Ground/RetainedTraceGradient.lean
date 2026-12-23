module

public import ThermalCrystals.Ground.RetainedCuspTransport
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The weak gradient of the projected trace across the Coulomb pole -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport ColumnRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
    (P : U.RetainedChart)

private theorem compact_gradient {u : Phys → ℂ} (hu : ContDiff ℝ 1 u) :
    HasHilbertWeakGradientN u (fun i y => fderiv ℝ u y (EuclideanSpace.single i 1)) := by
  intro φ hφ hc v
  have h1 : Continuous (fun y => fderiv ℝ φ y v • u y) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul hu.continuous
  have h2 : Continuous (fun y => φ y • fderiv ℝ u y v) :=
    hφ.continuous.smul ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have e := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := φ) (g := u) (v := v)
    (h1.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).smul_right)
    (h2.integrable_of_hasCompactSupport hc.smul_right)
    ((hφ.continuous.smul hu.continuous).integrable_of_hasCompactSupport hc.smul_right)
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hu.differentiable_one x)
  have sum (y : Phys) : fderiv ℝ u y v =
      ∑ i, v i • fderiv ℝ u y (EuclideanSpace.single i 1) := by
    have hv : v = ∑ i, v i • EuclideanSpace.single i (1:ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul]
  simp_rw [sum] at e
  exact neg_eq_iff_eq_neg.mp e.symm

/-- Some continuous function with a locally integrable weak gradient agrees with the projected trace
near the second nucleus, and its gradient is `traceGradient` there. -/
theorem projectedTrace_gradient (j : Fin 3) :
    ∃ (u : Phys → ℂ) (du : Fin 3 → Phys → ℂ),
      Continuous u ∧ (∀ i, LocallyIntegrable (du i) volume) ∧
      HasHilbertWeakGradientN u du ∧
      ∀ y ∈ ball (0 : Phys) (P.r/2), u y = P.projectedTrace ([],false) j y ∧
        ∀ i, du i y = P.traceGradient j i y := by
  let ζ := centreCharge M U.nucleus
  let v := P.projectedTrace ([],false) j
  let G := fun y => cuspGauge ζ y • v y
  let B : ContDiffBump (0 : Phys) :=
    ⟨P.r/2,3*P.r/4,half_pos P.r_pos,by linarith [P.r_pos]⟩
  let F := fun y => B y • G y
  let dF := fun (i : Fin 3) (y : Phys) => fderiv ℝ F y (EuclideanSpace.single i 1)
  have hG : ContDiffOn ℝ 1 G (ball 0 P.r) := (P.projectedTrace_equation ([],false) j).1
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport (⇑B)
    · rw [B.tsupport_eq] at hy
      have hy' : y ∈ ball (0 : Phys) P.r :=
        closedBall_subset_ball (show B.rOut < P.r by dsimp [B]; linarith [P.r_pos]) hy
      exact (show ContDiff ℝ 1 (⇑B) from B.contDiff).contDiffAt.smul
        (hG.contDiffAt (isOpen_ball.mem_nhds hy'))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [F,hz]
  have hc : HasCompactSupport F := B.hasCompactSupport.smul_right
  have cd (i : Fin 3) : Continuous (dF i) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd (i : Fin 3) : HasCompactSupport (dF i) := hc.fderiv_apply ℝ _
  have ce : Continuous (cuspGauge (n := 3) (-ζ)) := by unfold cuspGauge; fun_prop
  have me : MemLp (fun y => cuspGauge (-ζ) y • F y) 2 volume :=
    (ce.smul hF.continuous).memLp_of_hasCompactSupport hc.smul_left
  have md (i : Fin 3) : MemLp (fun y => cuspGauge (-ζ) y • dF i y) 2 volume :=
    (ce.smul (cd i)).memLp_of_hasCompactSupport (hd i).smul_left
  obtain ⟨dg,weak⟩ := cuspGauge_weakGradient (n := 3) (by decide) (-ζ)
    (hF.continuous.memLp_of_hasCompactSupport hc)
    (fun i => (cd i).memLp_of_hasCompactSupport (hd i)) (compact_gradient hF) me md
  refine ⟨_,_,ce.smul hF.continuous,
    fun i => (dg i).locallyIntegrable (by norm_num),weak,?_⟩
  intro y hy
  have agree : F =ᶠ[𝓝 y] G := by
    filter_upwards [B.eventuallyEq_one_of_mem_ball hy] with z hz
    simp [F,hz]
  have eq : cuspGauge (-ζ) y • F y = v y := by
    rw [agree.self_of_nhds]
    simp only [G,cuspGauge,smul_smul,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_smul]
  refine ⟨eq,fun i => ?_⟩
  change (-ζ*cuspDirection i y) • (cuspGauge (-ζ) y • F y) +
    cuspGauge (-ζ) y • fderiv ℝ F y (EuclideanSpace.single i 1) = _
  rw [eq, agree.fderiv_eq (𝕜 := ℝ)]
  rfl

end ThermalCrystals.Ground.RetainedSequence.RetainedChart

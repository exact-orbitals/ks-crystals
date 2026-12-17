import ThermalCrystals.Ground.GenericConormalPhysicalQuotient

/-! # Actual finite conormal differences in the stronger form norm -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private tests tests_dense norm_pull_unit from ThermalCrystals.Ground.GenericConormalDifferenceMass
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A form- or graph-norm estimate from an injective kinetic observation.
Only the kinetic image of the original orbit is differentiated on scalar probes. -/
theorem difference_of_observed_orbit (V : ConormalGenerator) (B : F →L[ℂ] Lp H 2 μ)
    (inj : Function.Injective B) {t : ℝ} (ht : |t|≤1) (u d : ℝ → F)
    {M : ℝ} (bound : ∀ s : ℝ, |s|≤1 → ‖d s‖≤M)
    (a b : Lp H 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient a (fun i => du i))
    (actual : ⇑b =ᵐ[μ] V.ofGradient (fun i => du i))
    (observe : ∀ s, B (u s)=V.pullColumn s a) (derivative : ∀ s, B (d s)=V.pullColumn s b) :
    ‖u t-u 0‖≤|t| *M := by
  let P := B.adjoint '' tests H
  have dense : Dense (Submodule.span ℂ P : Set F) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
    apply le_antisymm _ bot_le
    intro z hz
    change z=0
    have orth : B z∈(Submodule.span ℂ (tests H))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro q hq
      induction hq using Submodule.span_induction with
      | mem a ha => exact (B.adjoint_inner_left z a).symm.trans (hz _ (Submodule.subset_span ⟨a,ha,rfl⟩))
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
      | smul c a _ ha => rw [inner_smul_left,ha,mul_zero]
    have full := (Submodule.dense_iff_topologicalClosure_eq_top.mp (tests_dense (H:=H)))
    have bz : B z=0 := (Submodule.topologicalClosure_eq_top_iff.mp full).le orth
    exact inj (bz.trans B.map_zero.symm)
  apply difference_of_orbit_probes ht u d bound P dense
  rintro q ⟨p,⟨φ,hs,hc,v,rfl⟩,rfl⟩ s
  simp_rw [B.adjoint_inner_left,observe,derivative]
  exact V.flow_probe_deriv s a b du weak actual φ hs hc v

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator

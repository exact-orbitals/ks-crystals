import ThermalCrystals.ContinuumTargetExactGround
import ThermalCrystals.FixedTargetCoolingEnergy

/-! An actual fixed-target cooling family has an occupied negative Γ
window, with constants fixed before its continuum representatives. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
open Passage Uniqueness
local notation "V" => Lp ℝ 2 μcell

private theorem physical_matrix_field {L : Lattice} {β : ℝ} (hβ : 0 < β)
    {v : V} {d : Cell → ℝ} (B : BlochFDRep L β 0 v d) :
    ∃ γ : (Fin 3 → ℝ) → DensityMatrix, ∃ kin : ∀ k, (γ k).FiniteKinetic L k,
      (∀ k ∈ BZ, ∃ hs : Summable fun i => fd β 0 ((B.E k).ε i), γ k = fdMatrix β 0 (B.E k) hs) ∧
      ∀ k ∈ BZ, (γ k).kineticEnergy L k (kin k) = kineticTrace β 0 (B.E k) := by
  classical
  let vac (k : Fin 3 → ℝ) : DensityMatrix := {
    φ := (B.E k).φ, n := fun _ => 0, memL2 := (B.E k).memL2, orthonormal := (B.E k).orthonormal,
    occ_nonneg := fun _ => le_rfl, occ_le_two := fun _ => by norm_num, trace_summable := summable_zero }
  let F k (hk : k ∈ BZ) := finite_fibre_kinetic (μ:=0) hβ (Lp.memLp v) hk (B.E k)
  let γ k := if h : k ∈ BZ then fdMatrix β 0 (B.E k) (F k h).choose else vac k
  have kin k : (γ k).FiniteKinetic L k := by
    by_cases h : k ∈ BZ
    · simpa only [γ,dite_eq_left h] using (F k h).choose_spec
    · simp [γ,h,vac,DensityMatrix.FiniteKinetic,DensityMatrix.kineticENN]
  refine ⟨γ,kin,fun k hk => ⟨(F k hk).choose,dite_eq_left hk⟩,fun k hk => ?_⟩
  dsimp only [DensityMatrix.kineticEnergy]
  rw [show γ k = _ from dite_eq_left hk]
  rfl

/-- Uniform negativity of the true Γ ground energy below chemical level
zero for every representation of the fixed density at low temperatures. -/
theorem fixed_target_occupied_gamma (L : Lattice) {d l : Cell → ℝ} (hl : IsLaplacian L d l)
    {m M K : ℝ} (hm : 0 < m) (box : ∀ x, m ≤ d x ∧ d x ≤ M)
    (hK : eLpNorm l 2 μcell ≤ ENNReal.ofReal K) :
    ∃ δ > (0:ℝ), ∃ β₀ > (0:ℝ), ∃ a > (0:ℝ), ∀ {β : ℝ}, β₀ ≤ β → ∀ {v : V}
      (B : BlochFDRep L β 0 v d), ∃ (i : ℕ) (g : Cell → ℝ), (B.E 0).ε i + δ ≤ 0 ∧
      (∀ x, g x = ‖(B.E 0).φ i x‖) ∧ (∫ x, (g x)^2 ∂μcell) = 1 ∧
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) ∧
      (∀ k ∈ BZ, ∀ n, (B.E 0).ε i ≤ (B.E k).ε n) ∧ (∀ᵐ x ∂μcell, a ≤ g x) := by
  let N := L.vol * ∫ x, d x ∂μcell
  have hN : 0 < N := mul_pos (vol_pos L) (hm.trans_le (by
    simpa using integral_mono_ae (integrable_const m) hl.1 (.of_forall fun x => (box x).1)))
  have hM := hm.le.trans ((box 0).1.trans (box 0).2)
  obtain ⟨_,_,a,ha,ground⟩ := uniform_exact_gamma_floor L (K:=K) (M:=M) zero_lt_one hm
  obtain ⟨T,hT,budget⟩ := exact_target_energy_budget L (K:=K) (M:=M) zero_lt_one hm
  obtain ⟨δ,hδ,b,hb,window⟩ := FixedTargetCooling.uniform_negative_gamma_window L hN hT ha hM
  refine ⟨δ,hδ,max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),a,ha,?_⟩
  intro β hβ v B
  have bβ := (le_max_left _ _).trans hβ
  have hp := zero_lt_one.trans_le bβ
  obtain ⟨i,g,_,gid,_,gn,ge,bottom,floor⟩ := ground bβ v hl box hK B
  obtain ⟨ki,kt,_,_⟩ := budget bβ (Lp.memLp v) hl box hK B
  obtain ⟨γ,kin,occ,term⟩ := physical_matrix_field hp B
  have point : (fun k => (γ k).kineticEnergy L k (kin k)) =ᵐ[volume.restrict BZ]
      (fun k => kineticTrace β 0 (B.E k)) := (ae_restrict_mem measurableSet_BZ).mono term
  have top k (hk : k ∈ BZ) j : MemLp ((B.E k).φ j) ∞ μcell :=
    ((continuousOrbital (B.E k) j).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)).ae_eq
      (continuousOrbital_ae (k:=⟨k,hk⟩) (Lp.memLp v) _ _)
  have gtop : MemLp (fun x => (g x : ℂ)) ∞ μcell := by
    apply memLp_top_of_bound (C:=‖continuousOrbital (B.E 0) i‖) ge.1.1.1.aestronglyMeasurable
    filter_upwards [continuousOrbital_ae (k:=⟨0,by simp [BZ,Set.mem_pi]⟩) (Lp.memLp v) (B.E 0) i] with x hx
    simpa only [Complex.norm_real,Real.norm_eq_abs,gid,abs_norm,←hx] using (continuousOrbital (B.E 0) i).norm_coe_le_norm x
  have htop : MemLp d ∞ μcell := memLp_top_of_bound hl.1.aestronglyMeasurable M (.of_forall fun x => by
    rw [Real.norm_of_nonneg (hm.trans_le (box x).1).le]; exact (box x).2)
  refine ⟨i,g,?_,gid,gn,ge,bottom,floor⟩
  apply window B ((le_max_right _ _).trans hβ) ge gtop floor gn hl.1 (.of_forall fun x => (box x).2)
    rfl top γ kin ((ae_restrict_mem measurableSet_BZ).mono occ) (ki.congr point.symm)
  · rwa [integral_congr_ae point]
  · filter_upwards [ae_restrict_mem measurableSet_BZ] with k hk
    simpa only [mul_comm] using ((GibbsFormBounds.of_memLp_two (L:=L) (Lp.memLp v)).occupation hk (B.E k) hp 0).2.1
  · exact (integrated_signed_moment hp (Lp.memLp v) htop B ki).1

end ThermalCrystals.ContinuumTarget

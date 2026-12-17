import ThermalCrystals.ContinuumTargetGroundBudget
import ThermalCrystals.ContinuumTargetMajorant
import ThermalCrystals.GroundMoserFloor
import ThermalCrystals.PhysicalResponseSources.ForwardEigen

/-! A single positive lower bound for the actual normalized Γ ground across
all represented targets with the specified positive-potential budget. -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open GridMinimizer

theorem exact_ground_floor_of_positive_norm (L : Lattice) {b m M K P : ℝ}
    (hb : 0 < b) (hm : 0 < m) (hP : 0 ≤ P) :
    ∃ A ≥ (0:ℝ), ∃ a > (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      eLpNorm (fun x => max (v x) 0) 2 μcell ≤ ENNReal.ofReal P →
      ∀ B : BlochFDRep L β 0 v d, ∃ (i : ℕ) (g : Cell → ℝ),
      |(B.E 0).ε i| ≤ A ∧ (∀ x, g x = ‖(B.E 0).φ i x‖) ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, (g x)^2 ∂μcell) = 1 ∧ IsWeakEigen L v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) ∧
      (∀ k ∈ BZ, ∀ n, (B.E 0).ε i ≤ (B.E k).ε n) ∧ ∀ᵐ x ∂μcell, a ≤ g x := by
  obtain ⟨A,hA,ground⟩ := exact_target_ground_energy L (M:=M) (K:=K) hb hm
  obtain ⟨a,ha,moser⟩ := uniform_torus_ground_floor L (p:=2) (W:=2*(P+A)) (by norm_num) (by positivity)
  refine ⟨A,hA,a,ha,fun {β} hbβ {v d l} hv hl hbox hK hp B => ?_⟩
  obtain ⟨i,g,he,hg,hpos,hn,hweak,hmin⟩ := ground hbβ hv hl hbox hK B
  have hp' : eLpNorm (fun x => max (v x) 0) (ENNReal.ofReal 2) μcell ≤ ENNReal.ofReal P := by simpa using hp
  have maj := (groundMajorant_norm (t:=2) (by norm_num) hP he (hp'.trans_lt ENNReal.ofReal_lt_top) hp').2
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ,Set.mem_pi]
  obtain ⟨U,_,bound⟩ := ForwardRegularity.eigenbasis_uniform_bound L hv
  have top : MemLp g ∞ μcell := by
    have idg : g = fun x => ‖(B.E 0).φ i x‖ := funext hg
    rw [idg]
    apply memLp_top_of_bound (B.E 0 |>.memL2 i).aestronglyMeasurable.norm (U*(1+|(B.E 0).ε i|))
    simpa only [norm_norm] using bound ⟨0,h0⟩ (B.E 0) i
  exact ⟨i,g,he,hg,hpos,hn,hweak,hmin,moser v g _ (hv.integrable (by norm_num)) hweak hpos hn top maj⟩

end ThermalCrystals.ContinuumTarget

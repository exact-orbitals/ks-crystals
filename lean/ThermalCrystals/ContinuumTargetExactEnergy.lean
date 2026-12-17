import ThermalCrystals.ContinuumTargetBudget
import ThermalCrystals.ContinuumTargetMoment

/-! Uniform energy control on represented H² targets. In particular these
bounds are uniform along cooling at the fixed physical target. -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget

/-- The same real potential and full-zone FD state have a uniform kinetic
budget and a two-sided bound on the physical potential mean. The signed
first energy moment is bounded below uniformly for every β ≥ b > 0. -/
theorem exact_target_energy_budget (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ C ≥ (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ B : BlochFDRep L β 0 v d,
      IntegrableOn (fun k => kineticTrace β 0 (B.E k)) BZ ∧
      (∫ k in BZ, kineticTrace β 0 (B.E k)) ≤ C ∧
      |∫ x, v x * d x ∂cellMeasure L| ≤ C ∧
      -C ≤ ∫ k in BZ, ∑' i, fd β 0 ((B.E k).ε i) * (B.E k).ε i := by
  obtain ⟨A,hA,low⟩ := scaled_kinetic_budget L (t:=1/2) (M:=M) (K:=K) hb (by norm_num) hm
  obtain ⟨D,hD,high⟩ := scaled_kinetic_budget L (t:=3/2) (M:=M) (K:=K) hb (by norm_num) hm
  refine ⟨2*(A+D),by positivity,fun {β} hβ {v d l} hv hl hbox hK B => ?_⟩
  obtain ⟨ki,lo⟩ := low hβ hv hl hbox hK B
  have up := (high hβ hv hl hbox hK B).2
  have hT : 0 ≤ ∫ k in BZ, kineticTrace β 0 (B.E k) :=
    integral_nonneg fun _ => ENNReal.toReal_nonneg
  have htop : MemLp d ∞ μcell := memLp_top_of_bound hl.1.aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hm.trans_le (hbox x).1).le]; exact (hbox x).2)
  have signed := (integrated_signed_moment (hb.trans_le hβ) hv htop B ki).2
  rw [signed]
  refine ⟨ki,by linarith only [lo,up,hA,hD],abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
    linarith only [lo,up,hA,hD,hT]

end ThermalCrystals.ContinuumTarget

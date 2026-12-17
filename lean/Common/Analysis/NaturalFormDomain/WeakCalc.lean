import Common.Analysis.NaturalFormDomain.Weighted

/-! # Shared analysis lemmas: NaturalFormDomain.WeakCalc

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace
noncomputable section
namespace CoulombSystems.NaturalFormDomain
open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- Subtraction on the canonical H¹ predicate, from the verified weak-gradient core. -/
theorem isH1Gradient_sub {ψ χ : R3 → ℝ} {g h : R3 → R3}
    (hψ : IsH1Gradient ψ g) (hχ : IsH1Gradient χ h) : IsH1Gradient (ψ - χ) (g - h) := by
  have hn : HasWeakGradient (fun x => -χ x) (fun x => -h x) := by
    simpa only [Pi.neg_apply, neg_one_mul, neg_one_smul] using hχ.2.2.smul (-1)
  refine ⟨hψ.1.sub hχ.1, hψ.2.1.sub hχ.2.1, ?_⟩
  change HasWeakGradient (fun x => ψ x - χ x) (fun x => g x - h x)
  simpa only [sub_eq_add_neg] using hψ.2.2.add_l2 hn hψ.1 hχ.1.neg hψ.2.1 hχ.2.1.neg

end CoulombSystems.NaturalFormDomain

import ThermalCrystals.Ground.GenericAngularFormLocalization

/-! # The differentiated spectator and selected-pair form on a preceding word -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
local notation "μ" => (volume : Measure Phys)
local notation "V" => Lp Q 2 μ
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- An actual form coefficient which vanishes at the chosen x-centre. Its raw scalar
jets provide both the linear gain at the origin and the lower-degree Taylor remainders. -/
structure AngularChartIncrement (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℂ Q] (U : Set Phys) (k : ℕ) (C : ℝ) where
  val : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ
  zero : ∀ f h, val 0 f h=0
  smooth : ∀ f h, ContDiffOn ℝ (max k 1) (fun x => val x f h) U
  jet : ∀ j ≤ max k 1, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => val y f h) x‖ ≤ C*‖f‖*‖h‖

namespace AngularChartIncrement
variable {U : Set Phys} {k : ℕ} {C : ℝ} (B : AngularChartIncrement Q U k C)
omit [CompleteSpace Q] in
theorem bounded (x : Phys) (hx : x∈U) (f h : Q) : ‖B.val x f h‖≤C*‖f‖*‖h‖ := by
  simpa only [norm_iteratedFDeriv_zero] using B.jet 0 (Nat.zero_le _) x hx f h

omit [CompleteSpace Q] in
/-- The linear radial gain is derived from the first scalar jet rather than assumed. -/
theorem linear_bound (ho : IsOpen U) {R : ℝ} (inside : closedBall (0:Phys) R ⊆ U)
    (x : Phys) (hx : ‖x‖≤R) (f h : Q) : ‖B.val x f h‖≤(C*‖x‖)*‖f‖*‖h‖ := by
  have leN : (1 : WithTop ℕ∞) ≤ (max k 1 : ℕ) := by exact_mod_cast (Nat.le_max_right k 1)
  have seg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : t • x∈U := by
    apply inside (mem_closedBall_zero_iff.mpr _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx
  have b := angularTaylor_remainder ho 0 ((B.smooth f h).of_le leN) x seg
    (fun t ht => B.jet 1 (Nat.le_max_right _ _) _ (seg t ht) f h)
  simp [angularTaylorTerm,B.zero] at b
  calc _ ≤ (C*‖f‖*‖h‖)*‖x‖ := b
       _ = _ := by ring

end AngularChartIncrement

end ThermalCrystals.Ground.ColumnEngine

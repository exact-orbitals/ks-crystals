import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftIntegrate

/-! Normalized transverse differences preserve measurable joint jets.
Each difference spends one available order and one shift of room. -/

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure Phys)

/-- Keep the transverse L² inputs fixed when taking the difference
of the coefficient. This is the sign of yQuotientForm. -/
def physicalPairDiff (h : Phys) (c : ℝ) (f : Phys → P → ℂ) (y : Phys) (z : P) : ℂ :=
  (c : ℂ) • (f y z - f y (z + ((0 : Phys), h)))

structure PhysicalPairJets (V : Set Phys) (b : ℝ) (B : Phys → ℕ → ℝ) (f : Phys → P → ℂ) : Prop where
  smooth : ∀ y ∈ V, ∀ z : P, ‖z‖ ≤ b → ContDiffAt ℝ ∞ (f y) z
  size : ∀ y ∈ V, ∀ i (z : P), ‖z‖ ≤ b → ‖iteratedFDeriv ℝ i (f y) z‖ ≤ B y i
  path : ∀ i (z : Phys → P), Continuous z → (∀ y ∈ V, ‖z y‖ ≤ b) →
    AEStronglyMeasurable (fun y => iteratedFDeriv ℝ i (f y) (z y)) ((μ).restrict V)

namespace PhysicalPairJets

variable {V : Set Phys} {b r : ℝ} {B : Phys → ℕ → ℝ} {f : Phys → P → ℂ}

private theorem slope (d : PhysicalPairJets V b B f) (y : Phys) (hy : y ∈ V)
    (i : ℕ) (z w : P) (hz : ‖z‖ ≤ b) (hw : ‖w‖ ≤ b) :
    ‖iteratedFDeriv ℝ i (f y) z - iteratedFDeriv ℝ i (f y) w‖ ≤ B y (i+1) * ‖z-w‖ := by
  let g := iteratedFDeriv ℝ i (f y)
  have diff (x : P) (hx : x ∈ closedBall 0 b) : DifferentiableAt ℝ g x :=
    ((d.smooth y hy x (mem_closedBall_zero_iff.mp hx)).iteratedFDeriv_right
      (m := 1) (by simp)).differentiableAt (by simp)
  have bd (x : P) (hx : x ∈ closedBall 0 b) : ‖fderiv ℝ g x‖ ≤ B y (i+1) := by
    unfold g
    rw [norm_fderiv_iteratedFDeriv]
    exact d.size y hy (i+1) x (mem_closedBall_zero_iff.mp hx)
  exact (convex_closedBall (0 : P) b).norm_image_sub_le_of_norm_fderiv_le diff bd
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)

theorem difference (d : PhysicalPairJets V b B f) (mV : MeasurableSet V)
    (h : Phys) (c : ℝ) (room : r + ‖h‖ ≤ b) (scale : |c| * ‖h‖ ≤ 1) :
    PhysicalPairJets V r (fun y i => B y (i+1)) (physicalPairDiff h c f) := by
  let t : P := (0,h)
  have nt : ‖t‖ = ‖h‖ := by simp [t, Prod.norm_def]
  have rb : r ≤ b := (le_add_of_nonneg_right (norm_nonneg h)).trans room
  have inside {z : P} (hz : ‖z‖ ≤ r) : ‖z+t‖ ≤ b :=
    (norm_add_le z t).trans ((add_le_add hz nt.le).trans room)
  have reg (y : Phys) (hy : y ∈ V) {z : P} (hz : ‖z‖ ≤ r) :
      ContDiffAt ℝ ∞ (f y) z ∧ ContDiffAt ℝ ∞ (fun p => f y (p+t)) z :=
    ⟨d.smooth y hy z (hz.trans rb),
      (d.smooth y hy (z+t) (inside hz)).comp z (contDiff_id.add contDiff_const).contDiffAt⟩
  have jet (y : Phys) (hy : y ∈ V) (i : ℕ) {z : P} (hz : ‖z‖ ≤ r) :
      iteratedFDeriv ℝ i (physicalPairDiff h c f y) z =
        (c : ℂ) • (iteratedFDeriv ℝ i (f y) z - iteratedFDeriv ℝ i (f y) (z+t)) := by
    have h₀ := (reg y hy hz).1.of_le (show (i : WithTop ℕ∞) ≤ ∞ by simp)
    have h₁ := (reg y hy hz).2.of_le (show (i : WithTop ℕ∞) ≤ ∞ by simp)
    change iteratedFDeriv ℝ i (fun p => (c : ℂ) • (f y p - f y (p+t))) z = _
    rw [iteratedFDeriv_const_smul_apply' (h₀.sub h₁),
      show (fun p => f y p - f y (p+t)) = f y - (fun p => f y (p+t)) from rfl,
      iteratedFDeriv_sub_apply h₀ h₁, iteratedFDeriv_comp_add_right]
  constructor
  · intro y hy z hz
    exact ((reg y hy hz).1.sub (reg y hy hz).2).const_smul (c : ℂ)
  · intro y hy i z hz
    rw [jet y hy i hz, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have delta := slope d y hy i z (z+t) (hz.trans rb) (inside hz)
    rw [show z-(z+t) = -t by abel, norm_neg, nt] at delta
    have nn : 0 ≤ B y (i+1) := (norm_nonneg _).trans (d.size y hy (i+1) z (hz.trans rb))
    calc
      _ ≤ |c| * (B y (i+1) * ‖h‖) := mul_le_mul_of_nonneg_left delta (abs_nonneg _)
      _ = |c| * ‖h‖ * B y (i+1) := by ring
      _ ≤ B y (i+1) := mul_le_of_le_one_left nn scale
  · intro i z hz cap
    have m := d.path i z hz (fun y hy => (cap y hy).trans rb)
    have n := d.path i (fun y => z y + t) (hz.add continuous_const) (fun y hy => inside (cap y hy))
    apply ((m.sub n).const_smul (c : ℂ)).congr
    filter_upwards [ae_restrict_mem mV] with y hy
    exact (jet y hy i (cap y hy)).symm

end PhysicalPairJets
end ThermalCrystals.Ground.GroundCell

import ThermalCrystals.Ground.LiftColumnTransport
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraph
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox

/-! # Scalar tests of a cut receiver column

The cutoff can act on either the column or the test. When a value is
specified only locally, the support of the test determines which values
are needed. Both facts apply before taking any derivatives.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open private probe_box_cut from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox

namespace ColumnTransport
variable {m n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Absorb the receiver cutoff in the scalar test. -/
theorem probe_cut (η : Cutoff m) {φ : Space m → ℝ} (b : MemLp φ 2 volume)
    (c : MemLp (φ * ⇑η) 2 volume) (v : Column m H) :
    probe b (cutColumn η v) = probe c v :=
  probe_box_cut η v b c

/-- The same identity as a map, for use under an outer column. -/
theorem probe_cut_comp (η : Cutoff m) {φ : Space m → ℝ} (b : MemLp φ 2 volume)
    (c : MemLp (φ * ⇑η) 2 volume) :
    (probe (H := H) b).comp (tagCutMap η) = probe c :=
  ContinuousLinearMap.ext fun v => probe_cut η b c v

/-- The test sees only values on its support. -/
theorem probe_local {φ : Space m → ℝ} (b : MemLp φ 2 volume) (v : Column m H)
    (f : Space m → H) (agree : ∀ᵐ y ∂volume, y ∈ tsupport φ → v y = f y) :
    probe b v = ∫ y, φ y • f y := by
  rw [probe_apply]
  apply integral_congr_ae
  filter_upwards [agree] with y e
  by_cases hy : y ∈ tsupport φ
  · rw [e hy]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]

/-- At a fixed outer point the outer cutoff is a single scalar. -/
theorem probe_weighted {φ : Space m → ℝ} (b : MemLp φ 2 volume)
    (η : Cutoff m) (a : ℝ) (f : Space m → H) (v : Column m H)
    (rep : ⇑v =ᵐ[volume] fun y => η y • a • f y) :
    probe b v = a • ∫ y, (φ * ⇑η) y • f y := by
  rw [probe_apply, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [rep] with y e
  change v y = η y • a • f y at e
  rw [e, Pi.mul_apply]
  simp only [smul_smul, mul_assoc, mul_comm, mul_left_comm]

/-- Testing the inner variable gives an equality of outer columns.
The exceptional set may depend on the chosen test. -/
theorem ext_of_inner_probes {u v : Column n (Column m H)}
    (h : ∀ (φ : Space m → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
      let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
      (probe (H := H) b).compLpL 2 volume u = (probe b).compLpL 2 volume v) : u = v := by
  refine topZero_probe_ext (m := n) (H := Column m H) ?_
  intro ψ sψ cψ a
  refine topZero_probe_ext (m := m) (H := H) ?_
  intro φ hs hc b
  let L : Column m H →L[ℝ] H := probe b
  exact (probe_map L a u).symm.trans
    ((congrArg (probe (H := H) a) (h φ hs hc)).trans (probe_map L a v))

end ColumnTransport
end ThermalCrystals.Ground.LiftRegularity

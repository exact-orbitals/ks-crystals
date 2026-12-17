import ThermalCrystals.Ground.TwoHoleTailPhysicalDoublePaths
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleTranslate
import ThermalCrystals.Ground.TwoHoleTailPhysicalKernelCarrier

/-! Read the actual iterated spectator difference on the common
inner support. The reference pair has the same carrier arguments
at all four evaluation points. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine TransverseDomain PhysicalBoundary
open private physical_reference_zero_left from ThermalCrystals.Ground.TwoHoleTailPhysicalKernelCarrier

local notation "μ" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

def physicalDoubleKernel (Q : Γ.NormingExteriorForm hN gr X Y δ C) (V : Set Phys)
    (h k : Phys) (c d : ℝ) (u v : Lp Q.Carrier 2 μ) (x : Phys) : ℂ :=
  let p := fun y => referenceChartPair Q (u y) (v y)
  ∫ y in V, physicalPairDiff k d (physicalPairDiff h c p) y (x,y)

/-- Apply to the two one-step reads with arguments (u, Sₖ v) and
(Rₖ u, v). The test has to survive the second translation. -/
theorem physical_double_carrier
    (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K) (ba : b ≤ a)
    {V : Set Phys} (mV : MeasurableSet V) {r : ℝ} (cap : V ⊆ ball (0:Phys) r)
    (η : Phys → ℝ) (h k : Phys) (room : r + ‖h‖ ≤ b)
    (m : MemLp (fun y => (η y : ℂ)) ⊤ μ) (o : MemLp (fun y => (η (y-k) : ℂ)) ⊤ μ)
    (u v : Lp Q.Carrier 2 μ) (x : Phys) (hx : ‖x‖ ≤ b) (c d : ℝ)
    (survive : ∀ᵐ y ∂μ, u y ≠ 0 → y ∈ V ∧ y+k ∈ V ∧
      η y = 1 ∧ η (y+h) = 1 ∧ η (y+k) = 1) :
    let w := cutShift _ m h (cutShift _ m k v)
    (d : ℂ) • (physicalShiftKernel Q V h c u w x -
      physicalShiftKernel Q V h c (cutShift _ o (-k) u) (cutShift _ m h v) x) =
      physicalDoubleKernel Q V h k c d u w x := by
  intro w
  let P := fun (y : Phys) (p q : Q.Carrier) =>
    (c : ℂ) • (referenceChartPair Q p q (x,y) - referenceChartPair Q p q (x,y+h))
  have zero (y : Phys) (q : Q.Carrier) : P y 0 q = 0 := by
    simp only [P, physical_reference_zero_left, sub_zero, smul_zero]
  have inside (z : Phys) (hz : z ∈ V) : ‖z‖ ≤ b ∧ ‖z+h‖ ≤ b := by
    have small := (mem_ball_zero_iff.mp (cap hz)).le
    exact ⟨by linarith [norm_nonneg h], (norm_add_le _ _).trans (by linarith)⟩
  have orig : IntegrableOn (fun y => P y (u y) (w y)) V μ := by
    have inp : ∀ᵐ y ∂μ, u y ≠ 0 → ‖y+(0:Phys)‖ ≤ b ∧ ‖y+0+h‖ ≤ b := by
      filter_upwards [survive] with y hy hn
      simpa only [add_zero] using inside y (hy hn).1
    simpa only [P, add_zero] using
      (physical_double_path_difference F field ba u w x h 0 hx c inp).integrableOn (s := V)
  have tr : IntegrableOn (fun y => P (y+k) (u y) (w y)) V μ :=
    (physical_double_path_difference F field ba u w x h k hx c
      (survive.mono fun y hy hn => inside (y+k) (hy hn).2.1)).integrableOn
  have move := physical_double_translate mV η h k m o u v P zero survive
  change (d : ℂ) • ((∫ y in V, P y (u y) (w y)) -
    ∫ y in V, P y (cutShift _ o (-k) u y) (cutShift _ m h v y)) = _
  rw [move]
  change (d : ℂ) • ((∫ y in V, P y (u y) (w y)) - ∫ y in V, P (y+k) (u y) (w y)) = _
  rw [← integral_sub orig tr, ← integral_smul]
  unfold physicalDoubleKernel
  apply integral_congr_ae
  filter_upwards with y
  simp only [physicalPairDiff, P, Prod.mk_add_mk, add_zero]

end ThermalCrystals.Ground.GroundCell

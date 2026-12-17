import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleJets
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftMeasurable

/-! Integrability of the four spectator paths, with both carrier
arguments held fixed after moving the test. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine TransverseDomain PhysicalBoundary

local notation "μ" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

theorem physical_double_reference_path (F : PhysicalSecondTagFields Q a D K)
    (field : FullSpectatorFields Q b K) (ba : b ≤ a) (u v : Lp Q.Carrier 2 μ)
    (z : Phys → Phys × Phys) (hz : Continuous z)
    (inside : ∀ᵐ y ∂μ, u y ≠ 0 → ‖z y‖ ≤ b) :
    Integrable (fun y => referenceChartPair Q (u y) (v y) (z y)) μ := by
  have zero (p : Phys × Phys) (w : Q.Carrier) : referenceChartPair Q 0 w p = 0 := by
    simpa using referenceChartPair_smul_real Q p 0 1 (0 : Q.Carrier) w
  have meas := field.reference_pair_aestronglyMeasurable z hz u v (by
    filter_upwards [inside] with y hy
    by_cases h : u y = 0
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hy h))
  have prod : Integrable (fun y => ‖u y‖ * ‖v y‖) μ := (Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm
  refine (prod.const_mul (K 0)).mono' meas ?_
  filter_upwards [inside] with y hy
  by_cases h : u y = 0
  · simp [h, zero]
  · have bound := F.chart.jets 0 (u y) (v y) (z y) ((hy h).trans ba)
    rw [norm_iteratedFDeriv_zero] at bound
    exact bound

theorem physical_double_path_difference (F : PhysicalSecondTagFields Q a D K)
    (field : FullSpectatorFields Q b K) (ba : b ≤ a) (u v : Lp Q.Carrier 2 μ)
    (x h p : Phys) (hx : ‖x‖ ≤ b) (c : ℝ)
    (inside : ∀ᵐ y ∂μ, u y ≠ 0 → ‖y+p‖ ≤ b ∧ ‖y+p+h‖ ≤ b) :
    Integrable (fun y => (c : ℂ) • (referenceChartPair Q (u y) (v y) (x,y+p) -
      referenceChartPair Q (u y) (v y) (x,y+p+h))) μ := by
  have first := physical_double_reference_path F field ba u v (fun y => (x,y+p))
    (continuous_const.prodMk (continuous_id.add continuous_const))
    (inside.mono fun y hy hn => max_le hx (hy hn).1)
  have last := physical_double_reference_path F field ba u v (fun y => (x,y+p+h))
    (continuous_const.prodMk ((continuous_id.add continuous_const).add continuous_const))
    (inside.mono fun y hy hn => max_le hx (hy hn).2)
  exact Integrable.smul (c : ℂ) (first.sub' last)

end ThermalCrystals.Ground.GroundCell

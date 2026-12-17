import ThermalCrystals.Ground.TwoHoleTailPhysicalPairJets

/-! Joint jets of the integrated four-corner spectator difference.
The statement concerns the coefficient with its transverse carrier
arguments fixed. The drift term requires a separate estimate. -/

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine PhysicalBoundary LiftRegularity

local notation "μ" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

/-- No inverse step survives in the bound. Use r = 31 b / 32 and
each step of length at most b / 64 on the common support. -/
theorem PhysicalSecondTagFields.integrated_double_y_jets
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (ba : b ≤ a)
    (nn : ∀ i, 0 ≤ K i) {r : ℝ} (h k : Phys) (room : r + ‖k‖ + ‖h‖ ≤ b)
    (c d : ℝ) (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    {V : Set Phys} (mV : MeasurableSet V) (cap : V ⊆ ball 0 r)
    (u v : Lp Q.Carrier 2 μ) :
    let p := fun y => referenceChartPair Q (u y) (v y)
    let f := physicalPairDiff k d (physicalPairDiff h c p)
    let H := fun x : Phys => ∫ y in V, f y (x,y)
    ContDiffOn ℝ ∞ H (ball 0 r) ∧ ∀ i x, ‖x‖ < r →
      ‖iteratedFDeriv ℝ i H x‖ ≤ K (i+2) * (‖u‖ * ‖v‖) := by
  intro p f H
  have orig : PhysicalPairJets V b (fun y i => K i * (‖u y‖ * ‖v y‖)) p := by
    constructor
    · exact fun y _ z hz => F.chart.regular (u y) (v y) z (hz.trans ba)
    · exact fun y _ i z hz => F.chart.jets i (u y) (v y) z (hz.trans ba)
    · exact fun i z hz bound => F.reference_jointJets_path_measurable G ba i z hz mV bound u v
  have first := orig.difference mV h c room hs
  have both := first.difference mV k d (r := r) le_rfl ks
  refine integrate_transverse_jets (K := fun i => K (i+2)) (fun i => nn (i+2)) mV cap u v f ?_ ?_ ?_
  · intro y hy z hz
    exact (both.smooth y hy z (mem_ball_zero_iff.mp hz).le).contDiffWithinAt
  · intro y hy i z hz
    exact both.size y hy i z (mem_ball_zero_iff.mp hz).le
  · intro i x hx
    refine both.path i (fun y => (x,y)) (continuous_const.prodMk continuous_id) ?_
    intro y hy
    exact max_le hx.le (mem_ball_zero_iff.mp (cap hy)).le

end ThermalCrystals.Ground.GroundCell

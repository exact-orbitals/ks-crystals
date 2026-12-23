module

public import ThermalCrystals.Ground.RetainedSequence
public import ThermalCrystals.Ground.ContactBound

/-! # The contact as a value of the two-tag column

The contact of a retained sequence is at most the norm of the masked trace of the two-tag column at
the second nucleus (`RetainedSequence.axis`). -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace ThermalCrystals.Ground

open Interacting Transport

theorem twoHoleRetainedTrace_congr_count (S : Lattice) {n m m' : ℕ} (h : n = m + 1) (h' : n = m' + 1)
    {r : ℝ} (hr : 0 < r) (c R : Phys) (ρ : ℝ) (l : ℕ) (v : ColumnSpace S n)
    (hsum : Summable fun k => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (nuclearChartCutoff S hr R θ : ℂ) • holdOneMoreL2 S h v θ) k‖) :
    cutoffSecondElectronDensity S h hr c R ρ l v = cutoffSecondElectronDensity S h' hr c R ρ l v ∧
    Summable (fun k => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (nuclearChartCutoff S hr R θ : ℂ) • holdOneMoreL2 S h' v θ) k‖) := by
  have he : m' = m := by omega
  subst m'
  exact ⟨rfl, hsum⟩

namespace RetainedSequence

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : RetainedSequence M c)

local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The norm of the leading trace of the two-tag column at `y = 0`, with the holes of width
`32 s`. -/
def axis (s : ℝ) (j : ℕ) : ℝ :=
  ‖(T.seq.ensemble j).twoHoleSmoothMask c R (32 * s)
    ((T.seq.ensemble j).twoHoleSecondTrace (T.two j) c R Z (M.charge T.p.1) s
      (T.q + 1) (T.a j) 0)‖

end RetainedSequence
end ThermalCrystals.Ground

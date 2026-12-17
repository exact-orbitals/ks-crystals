import ThermalCrystals.Ground.CFinalGDRetained
import ThermalCrystals.Ground.RetainedSelectionLocal

/-! Compare the selected Fourier readout with the physical axis of the retained record. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

private theorem retained_readout (S : Lattice) {n m m' : ℕ} (h : n = m + 1) (h' : n = m' + 1)
    {r : ℝ} (hr : 0 < r) (c R : Phys) (ρ : ℝ) (l : ℕ) (v : ColumnSpace S n)
    (hsum : Summable fun k => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr R θ : ℂ) • singleSelection S h v θ) k‖) :
    twoHoleRetainedTrace S h hr c R ρ l v = twoHoleRetainedTrace S h' hr c R ρ l v ∧
    Summable (fun k => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr R θ : ℂ) • singleSelection S h' v θ) k‖) := by
  have he : m' = m := by omega
  subst m'
  exact ⟨rfl, hsum⟩

namespace CFinalGDRetained

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)

local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The actual width-`32s` K norm at the origin, before Hessian inversion. -/
def axis (s : ℝ) (j : ℕ) : ℝ :=
  ‖(T.seq.ensemble j).twoHolePhysicalSmoothMask c R (32 * s)
    ((T.seq.ensemble j).twoHoleSecondTrace (T.two j) c R Z (M.charge T.p.1) s
      (T.q + 1) (T.a j) 0)‖

end CFinalGDRetained
end ThermalCrystals.Ground

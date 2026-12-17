import ThermalCrystals.Ground.AuxTests
import ThermalCrystals.Ground.ShortImageInt
import ThermalCrystals.Ground.ShortMaskEight
import ThermalCrystals.Ground.TheoremJSecondTraceMask

/-! The finite auxiliary law uses the same exterior form as the detector and image. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

def auxRaw (green : T.TestGreen) (s : ℝ) (j : ℕ) (x : T.TestColumn j)
    (d : ℕ) (a : Fin (2*d+1)) (z : Chart d) : ℂ :=
  let E := T.seq.ensemble j;
  -E.twoHoleRegularFormPair (Nat.sub_add_cancel (T.two j)).symm (green j)
    (cellPoint S(j) c) (cellPoint S(j) R) Z (M.charge T.p.1) 0 z.2 x
    (E.twoHolePhysicalSmoothMask c R (2*s)
      (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2)) -
    E.twoHoleTestedBSource (T.two j) (green j) c R s d a x z

end ThermalCrystals.Ground.CFinalGDRetained

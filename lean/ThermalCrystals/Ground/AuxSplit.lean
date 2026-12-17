import ThermalCrystals.Ground.AuxLaw
import ThermalCrystals.Ground.OriginFrozen

/-! The auxiliary test needs form membership, without a graph image. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary PhysicalSpectator Transport
open private GroundCell.unmask_increment from ThermalCrystals.Ground.OriginFrozen

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Freeze only the form. Keep the receiver coordinate of the harmonic column. -/
def auxFrozen (green : T.TestGreen) (s : ℝ) (j : ℕ) (x : T.TestColumn j)
    (d : ℕ) (a : Fin (2*d+1)) (z : Chart d) : ℂ :=
  let E := T.seq.ensemble j;
  -E.twoHoleRegularFormPair (Nat.sub_add_cancel (T.two j)).symm (green j)
    (cellPoint S(j) c) (cellPoint S(j) R) Z (M.charge T.p.1) 0 0 x
    (E.twoHolePhysicalSmoothMask c R (2*s)
      (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2))

set_option linter.unusedVariables false in
def auxMove (green : T.TestGreen) (s : ℝ) (j : ℕ) (x : T.TestColumn j)
    (d : ℕ) (a : Fin (2*d+1)) (z : Chart d) : ℂ :=
  let E := T.seq.ensemble j
  E.frozenIncrement (green j) (cellPoint S(j) c) (cellPoint S(j) R) z.2 x
    (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2)

def auxDisp (green : T.TestGreen) (s : ℝ) (j : ℕ) (x : T.TestColumn j)
    (d : ℕ) (a : Fin (2*d+1)) (z : Chart d) : ℂ :=
  T.auxMove green s j x d a z +
    (T.seq.ensemble j).twoHoleTestedBSource (T.two j) (green j) c R s d a x z

theorem aux_split {green : T.TestGreen} {s U L : ℝ} {j : ℕ} {x : T.TestColumn j}
    (hs : 0 < s) (fit : ‖toCoordCLM S(j)‖ * L < 1/2)
    (test : T.axisTest s U j x)
    (dom : TwoHoleFormDomain (cellPoint S(j) c) (cellPoint S(j) R)
      (2*s/(T.seq.size j : ℝ)) x)
    (d : ℕ) (a : Fin (2*d+1)) {A : ℝ}
    (inc : ∀ y ∈ ball (0 : Phys) L, ∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 →
      |twoHoleOneTagIncrement M _ (T.seq.size_pos j) (green j) (cellPoint S(j) R) y p.2.2.2| ≤ A) :
    T.auxRaw green s j x d a =ᵐ[volume.restrict (ball (0 : Chart d) L)]
      fun z => T.auxFrozen green s j x d a z - T.auxDisp green s j x d a z := by
  let E := T.seq.ensemble j
  have pos : 0 < 2*s := by positivity
  filter_upwards [E.frozen_coeff_domain (T.two j) c R pos fit d a,
    ae_restrict_mem measurableSet_ball] with z hz mem
  have h := E.regularPair_zero_split (Nat.sub_add_cancel (T.two j)).symm (green j)
    (cellPoint S(j) c) (cellPoint S(j) R) z.2
    (div_pos pos (Nat.cast_pos.mpr (T.seq.size_pos j))) dom hz
    (inc z.2 (mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem))))
  rw [twoHoleSiteCharge_cellPoint_nucleus M _ (T.seq.size_pos j) T.p,
    twoHoleSiteCharge_cellPoint M _ (T.seq.size_pos j) c] at h
  have unmask := GroundCell.unmask_increment E (green j) (cellPoint S(j) c)
    (cellPoint S(j) R) z.2 (2*s/(T.seq.size j : ℝ)) x
    (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2) test.2
  dsimp only [auxRaw, auxFrozen, auxDisp, auxMove]
  rw [h, ← unmask]
  unfold GroundCell.frozenIncrement GroundCell.twoHolePhysicalSmoothMask
  abel

end CFinalGDRetained
end ThermalCrystals.Ground

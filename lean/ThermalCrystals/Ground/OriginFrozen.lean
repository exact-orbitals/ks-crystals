import ThermalCrystals.Ground.TheoremJInstancePotential
import ThermalCrystals.Ground.OriginFrozenDomain
import ThermalCrystals.Ground.OriginFrozenDefs
import ThermalCrystals.Ground.OriginPairLocal

/-! The frozen graph reads the actual harmonic column on the selected test.
Only the first-tag increment retains its original exterior restriction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary PhysicalSpectator Transport

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S n

/-- The second slot is localized, but the first slot is already on the
plateau. This equality needs no integrability or size assumption. -/
private theorem unmask_increment (g : GreenLocalRepresentative S E.cell.green)
    (X Y : Cell) (y : Phys) (b : ℝ) (ξ v : K) (fix : twoHoleSmoothMask S n X Y b ξ = ξ) :
    E.frozenIncrement g X Y y ξ (twoHoleSmoothMask S n X Y b v) =
      E.frozenIncrement g X Y y ξ v := by
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_twoHoleSmoothMask S n X Y b)
  have mass : inner ℂ ξ (twoHoleSmoothMask S n X Y b v) = inner ℂ ξ v :=
    (sym ξ v).symm.trans (congrArg (fun t => inner ℂ t v) fix)
  unfold frozenIncrement
  rw [mass]
  congr 1
  apply integral_congr_ae
  have he := twoHoleSmoothMask_coe S n X Y b ξ
  rw [fix] at he
  filter_upwards [he,twoHoleSmoothMask_coe S n X Y b v] with p hp hv
  by_cases zero : ξ p = 0
  · simp [zero]
  have one := mul_right_cancel₀ zero (hp.symm.trans (one_mul (ξ p)).symm)
  rw [hv,one,one_mul]

private theorem frozen_eval {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative S E.cell.green}
    {X Y : Cell} {b C : ℝ} (Q : E.NormingExteriorForm hn g X Y b C)
    (t : Q.Carrier) {ξ υ : K} (ev : Q.evaluation t = ξ)
    (graph : ∀ z, inner ℂ t z = inner ℂ υ (Q.evaluation z))
    (fξ : twoHoleSmoothMask S n X Y b ξ = ξ) (fυ : twoHoleSmoothMask S n X Y b υ = υ)
    (v : K) (hv : TwoHoleFormDomain X Y b (twoHoleSmoothMask S n X Y b v))
    (Z ζ : ℝ) (y : Phys) (raw : ℂ)
    (hb : 0 < b) (hZ : twoHoleSiteCharge M l hl X = Z) (hζ : twoHoleSiteCharge M l hl Y = ζ)
    {A : ℝ} (cap : ∀ᵐ p ∂columnMeasure' S n, ξ p ≠ 0 →
      |twoHoleOneTagIncrement M l hl g Y y p.2.2.2| ≤ A) :
    let w := twoHoleSmoothMask S n X Y b v
    (-E.twoHoleRegularFormPair hn g X Y Z ζ 0 y ξ w - raw) =
      (C : ℂ) * inner ℂ ξ v - inner ℂ υ v - E.frozenIncrement g X Y y ξ v - raw := by
  intro w
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_twoHoleSmoothMask S n X Y b)
  have mass : inner ℂ ξ w = inner ℂ ξ v :=
    (sym ξ v).symm.trans (congrArg (fun t => inner ℂ t v) fξ)
  have form : E.twoHoleShiftedFormPair hn g X Y C 0 0 ξ w = inner ℂ υ v := by
    obtain ⟨z,hz⟩ := (Q.mem_domain_iff _).mp hv
    have ez : Q.evaluation z = w := hz
    calc _ = inner ℂ t z := by rw [Q.represents,ev,ez]
         _ = inner ℂ υ w := (graph z).trans (congrArg (inner ℂ υ) hz)
         _ = _ := (sym υ v).symm.trans (congrArg (fun t => inner ℂ t v) fυ)
  have inc : E.frozenIncrement g X Y y ξ v = E.frozenIncrement g X Y y ξ w :=
    (E.unmask_increment g X Y y b ξ v fξ).symm
  rw [inc]
  have ht : TwoHoleFormDomain X Y b ξ := (Q.mem_domain_iff _).mpr ⟨t,ev⟩
  have h := E.regularPair_zero_split hn g X Y y hb ht (show TwoHoleFormDomain X Y b w from hv) cap
  unfold twoHoleShiftedFormPair at form
  rw [mass] at form
  rw [← hZ,← hζ,h]
  unfold frozenIncrement
  linear_combination -form

end GroundCell

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

def frozenSource (green : T.TestGreen) (s C : ℝ) (j : ℕ)
    (ξ υ : T.TestColumn j) (d : ℕ) (a : Fin (2*d+1)) (z : Chart d) : ℂ :=
  let E := T.seq.ensemble j
  (C : ℂ) * E.twoHoleTestedScalar (T.two j) c R d a ξ z -
    E.twoHoleTestedScalar (T.two j) c R d a υ z -
    E.frozenIncrement (green j) (cellPoint S(j) c) (cellPoint S(j) R) z.2 ξ
      (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2) -
    E.twoHoleTestedBSource (T.two j) (green j) c R s d a ξ z

theorem frozen_raw {green : T.TestGreen} {s C U L : ℝ} {j : ℕ} {ξ υ : T.TestColumn j}
    (hs : 0 < s) (fit : ‖toCoordCLM S(j)‖ * L < 1/2)
    (pair : T.axisPair green s C U j ξ υ) (d : ℕ) (a : Fin (2*d+1)) {A : ℝ}
    (inc : ∀ y ∈ ball (0 : Phys) L, ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 →
      |twoHoleOneTagIncrement M _ (T.seq.size_pos j) (green j) (cellPoint S(j) R) y p.2.2.2| ≤ A) :
    let E := T.seq.ensemble j
    let hn : M.q * T.seq.size j ^ 3 = N(j)+2 := (Nat.sub_add_cancel (T.two j)).symm
    (fun z : Chart d => -E.twoHoleRegularFormPair hn (green j) (cellPoint S(j) c)
      (cellPoint S(j) R) Z (M.charge T.p.1) 0 z.2 ξ
        (E.twoHolePhysicalSmoothMask c R (2*s)
          (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2)) -
      E.twoHoleTestedBSource (T.two j) (green j) c R s d a ξ z) =ᵐ[
        volume.restrict (ball (0 : Chart d) L)] T.frozenSource green s C j ξ υ d a := by
  intro E hn
  obtain ⟨fξ,fυ,Q,t,_,ev,_,_,_,graph⟩ := pair
  have pos : 0 < 2*s := by positivity
  filter_upwards [E.frozen_coeff_domain (T.two j) c R pos fit d a,
    ae_restrict_mem measurableSet_ball] with z hz mem
  exact GroundCell.frozen_eval E Q t ev graph fξ.2 fυ.2
    (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2) hz Z (M.charge T.p.1) z.2
    (E.twoHoleTestedBSource (T.two j) (green j) c R s d a ξ z)
    (div_pos pos (Nat.cast_pos.mpr (T.seq.size_pos j)))
    (twoHoleSiteCharge_cellPoint M _ (T.seq.size_pos j) c)
    (twoHoleSiteCharge_cellPoint_nucleus M _ (T.seq.size_pos j) T.p)
    (inc z.2 (mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem))))

end CFinalGDRetained
end ThermalCrystals.Ground

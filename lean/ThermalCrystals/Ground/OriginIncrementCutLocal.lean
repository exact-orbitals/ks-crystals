import ThermalCrystals.Ground.OriginFrozenDefs
import ThermalCrystals.Ground.OriginPairLocal
import ThermalCrystals.Ground.LocalGateCollar

/-! A single terminal cutoff for rows 1–3. The pointwise C6 region stays at 3K.
The propagation gate uses 2K so its plateau includes that entire region. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport GateKinetic SpectatorSymbol
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Substitute χ v into sourcePair_increment. Its masked second slot is
exactly χ v and the unmasked frozen source is unchanged on both tests. -/
theorem sourcePair_localization {green : T.TestGreen} {η : NeutralSmear} {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) {r s C K U : ℝ} {j : ℕ} {ξ υ : T.TestColumn j}
    (hs : 0 < s) (hK : 0 < K) (pair : T.sourcePair green η r s C K U j ξ υ) :
  let l := T.seq.size j
  let hl := T.seq.size_pos j
  let S := Λ.supercell l hl
  let E := T.seq.ensemble j
  let N := M.q * l ^ 3 - 2
  let hn : M.q * l ^ 3 = N+2 := (Nat.sub_add_cancel (T.two j)).symm
  let hI : ContDiffOn ℝ 1 (twoHoleRestoredIonic M l hl E.cell.green η c Z) (closedBall c r) :=
    ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c Z).contDiffOn).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
  let hJ : ContDiffOn ℝ 1 (twoHoleRestoredIonic M l hl E.cell.green η R (M.charge T.p.1)) (closedBall R r) :=
    ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη R (M.charge T.p.1)).contDiffOn).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
  let sf := rep S _ (countSmooth S l (greenProjection S c) (greenProjection S R) N)
  let mf := rep S _ (patchAmplitude_smooth E.cell.green_eq η hI hJ
    (isCompact_closedBall c r) (isCompact_closedBall R r) (n := N))
  let f := normingPhysicalPair sf mf
  let X := cellPoint S c
  let Y := cellPoint S R
  let g := LocalGate.physical X Y s l (2*K) f
  let χ := twoHoleColumnMult S (LocalGate.terminal g)
  (∀ᵐ p ∂columnMeasure' S N, ξ p ≠ 0 ∨ υ p ≠ 0 → LocalGate.terminal g p.2.2.2 = 1) ∧
  ∀ v : T.TestColumn j,
    E.twoHolePhysicalSmoothMask c R (2*s) (χ v) = χ v ∧
    inner ℂ ξ (χ v) = inner ℂ ξ v ∧ inner ℂ υ (χ v) = inner ℂ υ v ∧
    ∀ y, E.frozenIncrement (green j) X Y y ξ (χ v) = E.frozenIncrement (green j) X Y y ξ v := by
  intro l hl S E N hn hI hJ sf mf f X Y g χ
  have joint : ∀ᵐ p ∂columnMeasure' S N, ξ p ≠ 0 ∨ υ p ≠ 0 → LocalGate.terminal g p.2.2.2 = 1 := by
    filter_upwards [pair.2] with p hp nz
    obtain ⟨sharp,u,w⟩ := hp nz
    apply LocalGate.terminal_one
    apply LocalGate.test_one hl hs (show 0 < 2*K by positivity) f p sharp
    have u' : sf p.2.2.2 ≤ 3*K := u
    have w' : mf p.2.2.2 ≤ 3*K := w
    have u0 : 0 ≤ sf p.2.2.2 := zero_le_one.trans (one_le_twoHoleCountMajorant ..)
    have w0 : 0 ≤ mf p.2.2.2 := Real.sqrt_nonneg _
    simp only [f,normingJointSquare,Fin.sum_univ_two]
    change sf p.2.2.2 ^ 2 + mf p.2.2.2 ^ 2 < _
    nlinarith only [pow_le_pow_left₀ u0 u' 2, pow_le_pow_left₀ w0 w' 2, sq_pos_of_pos hK]
  refine ⟨joint,?_⟩
  intro v
  have eq : ∀ᵐ p ∂columnMeasure' S N, ξ p ≠ 0 ∨ υ p ≠ 0 → χ v p = v p := by
    filter_upwards [joint,twoHoleColumnMult_ae (LocalGate.terminal g) v] with p hp he nz
    change twoHoleColumnMult S (LocalGate.terminal g) v p = _
    rw [he,hp nz,Complex.ofReal_one,one_mul]
  have mass (t : T.TestColumn j) (sub : ∀ p, t p ≠ 0 → ξ p ≠ 0 ∨ υ p ≠ 0) :
      inner ℂ t (χ v) = inner ℂ t v := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [eq] with p hp
    by_cases z : t p = 0
    · simp [z]
    rw [hp (sub p z)]
  have a := mass ξ (fun _ => Or.inl)
  refine ⟨?_,a,mass υ (fun _ => Or.inr),?_⟩
  · have lp : (0:ℝ) < l := Nat.cast_pos.mpr hl
    let b := 2*s/(l:ℝ)
    have small : 2*b ≤ 8*s/(l:ℝ) := by
      unfold b
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) lp.le
    change twoHoleSmoothMask S N X Y b (χ v) = χ v
    apply Lp.ext
    filter_upwards [twoHoleSmoothMask_coe S N X Y b (χ v),
      twoHoleColumnMult_ae (LocalGate.terminal g) v] with p hp hχ
    rw [hp]
    by_cases z : LocalGate.terminal g p.2.2.2 = 0
    · change χ v p = _ at hχ
      rw [hχ,z,Complex.ofReal_zero,zero_mul,mul_zero]
    have h : 0 < g p.2.2.2 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4)
      (LocalGate.terminal_source z)
    rw [LocalGate.exact_plateau hl hs (show 0 < b by unfold b; positivity) small p h,
      Complex.ofReal_one,one_mul]
  · intro y
    unfold GroundCell.frozenIncrement
    rw [a]
    congr 1
    apply integral_congr_ae
    filter_upwards [eq] with p hp
    by_cases z : ξ p = 0
    · simp [z]
    rw [hp (Or.inl z)]

end ThermalCrystals.Ground.CFinalGDRetained

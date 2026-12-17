import ThermalCrystals.Ground.ShortImageInt
import ThermalCrystals.Ground.PhysicalSource
import ThermalCrystals.Ground.FrozenLocality
import ThermalCrystals.Ground.OriginIncrementCutLocal
import ThermalCrystals.Ground.OriginDataLocal

/-! The image row of the same retained detector. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary PhysicalSpectator Transport GateKinetic SpectatorSymbol
open private GroundCell.unmask_increment from ThermalCrystals.Ground.OriginFrozen

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S n

/-- Read the frozen pairing on the supported form representative before
taking a limit. The test is itself allowed to be the graph image. -/
private theorem image_eval {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative S E.cell.green}
    {X Y : Cell} {b C : ℝ} (Q : E.NormingExteriorForm hn g X Y b C)
    (t : Q.Carrier) {υ : K} (ev : Q.evaluation t = υ)
    (fix : twoHoleSmoothMask S n X Y b υ = υ)
    {χ : Rep n} (D : FirstDerivatives S χ)
    (perm : ∀ (π : Equiv.Perm (Fin n)) q, χ (q ∘ π) = χ q)
    (test : ∀ᵐ p ∂columnMeasure' S n, υ p ≠ 0 → LocalGate.terminal χ p.2.2.2 = 1)
    (v : K) (hv : TwoHoleFormDomain X Y b (twoHoleSmoothMask S n X Y b v))
    (Z ζ : ℝ) (y : Phys) (raw : ℂ)
    (hb : 0 < b) (hZ : twoHoleSiteCharge M l hl X = Z) (hζ : twoHoleSiteCharge M l hl Y = ζ)
    {A : ℝ} (cap : ∀ᵐ p ∂columnMeasure' S n, υ p ≠ 0 →
      |twoHoleOneTagIncrement M l hl g Y y p.2.2.2| ≤ A) :
    let w := twoHoleSmoothMask S n X Y b v
    let p := twoHoleColumnMult S (LocalGate.tighten χ) w
    (-E.twoHoleRegularFormPair hn g X Y Z ζ 0 y υ w - raw) =
      (C : ℂ)*inner ℂ υ v - (E.twoHoleShiftedFormPair hn g X Y C 0 0 υ p +
        E.frozenIncrement g X Y y υ v + raw) := by
  intro w p
  have sym (π : Equiv.Perm (Fin n)) (q : SectorConfig n) :
      LocalGate.terminal χ (q ∘ π) = LocalGate.terminal χ q := by
    change Real.smoothTransition (8*χ (q ∘ π)-6) = Real.smoothTransition (8*χ q-6)
    rw [perm]
  have htest : ∀ᵐ i ∂columnMeasure' S n, Q.evaluation t i ≠ 0 →
      LocalGate.terminal χ i.2.2.2 = 1 := by rw [ev]; exact test
  obtain ⟨a,ha⟩ := (Q.mem_domain_iff w).mp hv
  obtain ⟨z,hz⟩ := (Q.mem_domain_iff p).mp
    (hv.mult (LocalGate.tightenFirst D) (LocalGate.symm perm))
  have agree : ∀ᵐ i ∂columnMeasure' S n, 3/4 ≤ χ i.2.2.2 →
      Q.evaluation a i = Q.evaluation z i := by
    rw [ha,hz]
    filter_upwards [twoHoleColumnMult_ae (LocalGate.tighten χ) w] with i hi good
    change w i = twoHoleColumnMult S (LocalGate.tighten χ) w i
    rw [hi,LocalGate.plateau good,Complex.ofReal_one,one_mul]
  have loc := E.frozen_pair_local Q (LocalGate.terminalFirst D) sym t a z htest agree
  rw [Q.represents,Q.represents,ev,ha,hz] at loc
  have mass : inner ℂ υ w = inner ℂ υ v := by
    have adj := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleSmoothMask S n X Y b)
    exact (adj υ v).symm.trans (congrArg (fun t => inner ℂ t v) fix)
  have inc : E.frozenIncrement g X Y y υ v = E.frozenIncrement g X Y y υ w :=
    (GroundCell.unmask_increment E g X Y y b υ v fix).symm
  have ht : TwoHoleFormDomain X Y b υ := (Q.mem_domain_iff _).mpr ⟨t,ev⟩
  have split := E.regularPair_zero_split hn g X Y y hb ht (show TwoHoleFormDomain X Y b w from hv) cap
  rw [← loc,inc,← hZ,← hζ,split]
  unfold twoHoleShiftedFormPair frozenIncrement
  rw [mass]
  ring

end GroundCell

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- The common collar of sourcePair_localization. -/
def imageGate {η : NeutralSmear} {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r s K : ℝ) (j : ℕ) : Rep N(j) :=
  let l := T.seq.size j
  let hl := T.seq.size_pos j
  let S := Λ.supercell l hl
  let E := T.seq.ensemble j
  let N := M.q * l ^ 3 - 2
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
  LocalGate.physical X Y s l (2*K) f

private theorem image_gate_first {η : NeutralSmear} {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r s K : ℝ) (j : ℕ) :
    ∃ _D : FirstDerivatives S(j) (T.imageGate hη r s K j),
      ∀ (π : Equiv.Perm (Fin N(j))) q,
        T.imageGate hη r s K j (q ∘ π) = T.imageGate hη r s K j q := by
  let l := T.seq.size j
  let hl := T.seq.size_pos j
  let S := Λ.supercell l hl
  let E := T.seq.ensemble j
  let N := M.q * l ^ 3 - 2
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
  let ds := first (countSmooth S l (greenProjection S c) (greenProjection S R) N)
  let dm := first (patchAmplitude_smooth E.cell.green_eq η hI hJ
    (isCompact_closedBall c r) (isCompact_closedBall R r) (n := N))
  let F : ∀ k, FirstDerivatives S (f k) :=
    Fin.cases ds (Fin.cases dm (fun i : Fin 0 => i.elim0))
  let b := (32*s/(l:ℝ))/4
  let G := twoHoleSmoothFirstDerivatives S N X Y b
  let D := normingFieldDerivatives f F (3*(2*K))
  let d : FirstDerivatives S (twoHoleSmoothRep N X Y b * normingFieldGate f (3*(2*K))) :=
    { d := fun i j => G.d i j * normingFieldGate f (3*(2*K)) + twoHoleSmoothRep N X Y b * D.d i j
      first := fun i j q t => (G.first i j q t).mul (D.first i j q t) }
  refine ⟨LocalGate.tightenFirst d,LocalGate.symm ?_⟩
  intro π q
  have sym (k : Fin 2) : f k (q ∘ π) = f k q := by
    fin_cases k
    · exact twoHoleCountMajorant_perm l X Y (fun i => (q i).1) π
    · exact patchAmplitude_perm E.cell.green_eq η hI hJ (isCompact_closedBall c r)
        (isCompact_closedBall R r) π q
  change twoHoleSmoothRep N X Y b (q ∘ π) * upperCountGate ((3*(2*K))^2) (∑ k, (f k (q ∘ π))^2) =
    twoHoleSmoothRep N X Y b q * upperCountGate ((3*(2*K))^2) (∑ k, (f k q)^2)
  rw [twoHoleSmoothRep_perm]
  simp only [sym]

/-- The two terms left after reading off the test and its graph image. -/
def displacement (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  let E := T.seq.ensemble j
  let S := Λ.supercell (T.seq.size j) (T.seq.size_pos j)
  E.frozenIncrement (green j) (cellPoint S c) (cellPoint S R) z.2 ξ
    (E.twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2) +
    E.twoHoleTestedBSource (T.two j) (green j) c R s T.q b ξ z

/-- Only this term uses the form norm on the wider plateau. -/
def imageForm (green : T.TestGreen) {η : NeutralSmear} {t : ℝ}
    (hη : GreenSmear t η.profile) (r s C K : ℝ) (j : ℕ)
    (υ : T.TestColumn j) (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  let E := T.seq.ensemble j
  let hn : M.q * T.seq.size j ^ 3 = N(j)+2 := (Nat.sub_add_cancel (T.two j)).symm
  let X := cellPoint S(j) c
  let Y := cellPoint S(j) R
  let v := E.twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2
  let w := E.twoHolePhysicalSmoothMask c R (2*s) v
  let p := twoHoleColumnMult S(j) (LocalGate.tighten (T.imageGate hη r s K j)) w
  E.twoHoleShiftedFormPair hn (green j) X Y C 0 0 υ p

def imageCorrection (green : T.TestGreen) {η : NeutralSmear} {t : ℝ}
    (hη : GreenSmear t η.profile) (r s C K : ℝ) (j : ℕ)
    (υ : T.TestColumn j) (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  T.imageForm green hη r s C K j υ b z + T.displacement green s j υ b z

/-- The input columns are already selected. A common tail threshold suffices
for any of the principal row's subsequent refinements. -/
theorem image_weak :
    ∃ sMax > (0:ℝ), ∀ s > (0:ℝ), s ≤ sMax → ∃ ρ > (0:ℝ),
    ∀ {green : T.TestGreen} {η : NeutralSmear} {t : ℝ} (hη : GreenSmear t η.profile)
      {r C K U L : ℝ} {φ : ℕ → ℕ} {Ξ Υ : ∀ n, T.TestColumn (φ n)},
    0 < K → 0 < L → L ≤ ρ → StrictMono φ →
    (∀ᶠ n in atTop, T.sourcePair green η r s C K U (φ n) (Ξ n) (Υ n)) →
    ∀ (b : Fin (2*T.q+1)) (v : JOrigin.Row T.q L),
    (∀ᶠ n in atTop, v.u n =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R T.q b (Υ n)) →
    ∀ᶠ n in atTop, WeakPoissonOn (ball (0 : Chart T.q) L) (v.u n)
      (physicalSource Z (M.charge T.p.1) (v.u n) (fun z => (C:ℂ)*v.u n z -
        T.imageCorrection green hη r s C K (φ n) (Υ n) b z) 0) ∧
      IntegrableOn (fun z => (C:ℂ)*v.u n z -
        T.imageCorrection green hη r s C K (φ n) (Υ n) b z) (ball 0 L) := by
  obtain ⟨sMax,positive,law⟩ := T.axisCarrier_weak
  refine ⟨sMax,positive,?_⟩
  intro s hs small
  obtain ⟨ρ,hρ,tail⟩ := law s hs small
  refine ⟨ρ,hρ,?_⟩
  intro green η t hη r C K U L φ Ξ Υ hK hL hρL mono pair b v rep
  let H := fun n => T.imageCorrection green hη r s C K (φ n) (Υ n) b
  have eqn : ∀ᶠ n in atTop, WeakPoissonOn (ball (0 : Chart T.q) L) (v.u n)
      (physicalSource Z (M.charge T.p.1) (v.u n) (fun z => (C:ℂ)*v.u n z - H n z) 0) ∧
      IntegrableOn (fun z => (C:ℂ)*v.u n z - H n z) (ball 0 L) := by
    obtain ⟨N,hN⟩ := exists_nat_gt (2 * (‖toCoordCLM Λ‖ * L))
    filter_upwards [pair,rep,mono.tendsto_atTop.eventually tail,
      (T.seq.size_tendsto.comp mono.tendsto_atTop).eventually_ge_atTop N]
      with n both eq cell big
    let j := φ n
    let E := T.seq.ensemble j
    have fit : ‖toCoordCLM S(j)‖ * L < 1/2 := by
      rw [toCoordCLM_supercell_norm,div_mul_eq_mul_div,
        div_lt_iff₀ (Nat.cast_pos.mpr (T.seq.size_pos j) : (0:ℝ) < _)]
      have h : (N : ℝ) ≤ T.seq.size j := Nat.cast_le.mpr big
      linarith
    obtain ⟨_,mask,Q,_,y,_,ev,_⟩ := both.1
    obtain ⟨A,inc,weak⟩ := cell green C (Υ n) Q y ev mask.2
    obtain ⟨D,perm⟩ := T.image_gate_first hη r s K j
    have supp : ∀ᵐ p ∂columnMeasure' S(j) N(j), Υ n p ≠ 0 →
        LocalGate.terminal (T.imageGate hη r s K j) p.2.2.2 = 1 :=
      (T.sourcePair_localization hη hs hK both).1.mono fun _ h nz => h (Or.inr nz)
    refine regular_congr (weak hρL b v n eq) ?_
    have pos : 0 < 2*s := by positivity
    filter_upwards [eq,E.frozen_coeff_domain (T.two j) c R pos fit T.q b,
      ae_restrict_mem measurableSet_ball] with z hz dom mem
    have h := GroundCell.image_eval E Q y ev mask.2 D perm supp
      (E.twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2) dom Z (M.charge T.p.1) z.2
      (E.twoHoleTestedBSource (T.two j) (green j) c R s T.q b (Υ n) z)
      (div_pos pos (Nat.cast_pos.mpr (T.seq.size_pos j)))
      (twoHoleSiteCharge_cellPoint M _ (T.seq.size_pos j) c)
      (twoHoleSiteCharge_cellPoint_nucleus M _ (T.seq.size_pos j) T.p)
      (A := A) (inc z.2 (mem_ball_zero_iff.mpr
        ((norm_snd_le z).trans_lt ((mem_ball_zero_iff.mp mem).trans_le hρL))))
    have read : -E.twoHoleRegularFormPair (Nat.sub_add_cancel (T.two j)).symm
        (green j) (cellPoint S(j) c) (cellPoint S(j) R) Z (M.charge T.p.1) 0 z.2 (Υ n)
        (E.twoHolePhysicalSmoothMask c R (2*s)
          (E.twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2)) -
        E.twoHoleTestedBSource (T.two j) (green j) c R s T.q b (Υ n) z =
        (C:ℂ)*v.u n z - H n z := by
      rw [hz]
      dsimp only [H,imageCorrection,displacement]
      rw [← add_assoc]
      exact h
    exact read
  exact eqn

end CFinalGDRetained
end ThermalCrystals.Ground

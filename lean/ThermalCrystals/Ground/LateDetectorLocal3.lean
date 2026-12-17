import ThermalCrystals.Ground.PaddedDetectorLocal2
import ThermalCrystals.Ground.SmearUniformLocal3
import ThermalCrystals.Ground.LocalGateTests
import ThermalCrystals.Ground.TheoremJTestsGlue

/-! One fixed physical test package on the original retained subsequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol Transport

-- TheoremJNormingLate:25–46, with exactly the original binder order.
def LateTestInput {Λ : Lattice} (M : NeutralMotif Λ) : Prop := ∀ {c R : Phys}
    (hne : c≠R) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r₁ r₂ a : ℝ) (ha : 0<a)
    {ε : ℝ} (hε : 0<ε),
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ C ≥ (0:ℝ), ∃ l₀ : ℕ, ∀ H : ℝ, 0≤H →
    ∃ K ≥ (1:ℝ), ∃ τ > (0:ℝ), ∃ U ≥ (0:ℝ),
    ∀ l (hl : 1≤l), l₀≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
        (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    let b := a/(l:ℝ)
    ∃ Q : Γ.NormingExteriorForm hN gr X Y (δ/(l:ℝ)) C,
    ∀ {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V), O ⊆ closedBall c r₁ → V ⊆ closedBall R r₂ →
    ∀ {I J : Phys → Phys} (hI : ContDiffOn ℝ 1 I O) (hJ : ContDiffOn ℝ 1 J V),
    let s := rep S _ (countSmooth S l X Y n)
    let m := rep S _ (patchAmplitude_smooth Γ.cell.green_eq η hI hJ hO hV (n:=n))
    let f := normingPhysicalPair s m
    ∀ (w : ColumnSpace' S n) (z : Q.Carrier),
    let u := twoHoleSmoothMask S n X Y (2*b) w
    let v := twoHoleColumnMult S (normingFieldGate f K) u
    Q.evaluation z=u → ε/2≤‖u‖ → ‖z‖≤H → ‖twoHoleSmoothMask S n X Y (b/2) w‖≤H →
    ‖twoHoleColumnMult S (s+m) u‖≤H → Nonempty (PhysicalNormingTest Q b K τ ε U f v w)

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Choose the physical shift and averaging ball before the component bound.
After fixing H, a single late test on the given sequence detects the actual
leading vector. Both of its graph columns lie on the same terminal plateau. -/
theorem late_detector (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (base : GroundCell.SmearBaseCap Λ) (moving : GroundCell.SmearMovingMass Λ)
    (late : LateTestInput M) :
    ∃ sMax > (0 : ℝ), ∀ s : ℝ, 0 < s → s ≤ sMax → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r : ℝ, r < a →
    ∀ (green : ∀ j, GreenLocalRepresentative (Λ.supercell (T.seq.size j) (T.seq.size_pos j))
      (T.seq.ensemble j).cell.green)
      (b : Fin (2*T.q+1)) (i : Fin 3) {ε : ℝ}, 0 < ε → ∀ {φ : ℕ → ℕ}, StrictMono φ →
    (∀ n, ε ≤ ‖(T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (32*s)
      ((T.seq.ensemble (φ n)).twoHoleNormingVector (T.two (φ n)) (green (φ n)) c R Z (M.charge T.p.1) s T.q b i)‖) →
    ∃ β > (0 : ℝ), β ≤ s/2 ∧ ∃ C ≥ (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ τ > (0 : ℝ),
    ∃ U ≥ (0 : ℝ), ∀ᶠ n in atTop,
      let j := φ n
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
      let w := E.twoHoleNormingVector (T.two j) (green j) c R Z (M.charge T.p.1) s T.q b i
      let χ := twoHoleColumnMult S
        (LocalGate.physical (cellPoint S c) (cellPoint S R) s l K f)
      ∃ Q : E.NormingExteriorForm hn (green j) (cellPoint S c) (cellPoint S R) (β/(l:ℝ)) C,
      ∃ v : ColumnSpace' S N, ‖v‖ ≤ 3*ε/4 ∧ ∃ test : PhysicalNormingTest Q (16*s/(l:ℝ)) K τ ε U f v w,
        (χ (Q.evaluation test.test) = Q.evaluation test.test ∧
         χ (Q.evaluation test.image) = Q.evaluation test.image) ∧
        ∀ᵐ p ∂columnMeasure' S N,
          Q.evaluation test.test p ≠ 0 ∨ Q.evaluation test.image p ≠ 0 →
          E.twoHoleCountSymbol c R p ≤ 3*K ∧ E.twoHoleFieldSymbol η c R Z (M.charge T.p.1) r p ≤ 3*K := by
  obtain ⟨sMax,hMax,step⟩ := T.padded_detector jet h4 base
  refine ⟨sMax,hMax,?_⟩
  intro s hs small
  obtain ⟨a,ha,obs⟩ := step s hs small
  refine ⟨a,ha,?_⟩
  intro η ρ hη hρ r hr green b i ε hε φ mono lead
  have ne : c ≠ R := T.pair.ne_centre.symm
  obtain ⟨β₀,hβ₀,energy⟩ := GroundCell.smear_frozen_uniform M ne moving
  obtain ⟨δ₀,hδ₀,forms⟩ := late ne η hη r r (16*s) (by positivity)
    (by positivity : 0 < 3*ε/2)
  let β := min (s/2) (min δ₀ β₀)
  have hβ : 0 < β := lt_min (half_pos hs) (lt_min hδ₀ hβ₀)
  have hβs : β ≤ s/2 := min_le_left _ _
  have hβ' : β ≤ min δ₀ β₀ := min_le_right _ _
  have hσ : β ≤ 32*s := by linarith only [hs,hβs]
  obtain ⟨C,hC,L,tests⟩ := forms β hβ (hβ'.trans (min_le_left _ _))
  obtain ⟨cap,hcap,L',frozen⟩ := energy β hβ (hβ'.trans (min_le_right _ _))
    (32*s) (by positivity) hσ
  obtain ⟨h,_,hsmall,onBall⟩ := obs η hη hρ r hr green b i hε mono lead cap hcap
  obtain ⟨D,hD,budget⟩ := frozen C
  obtain ⟨H,hH,detector⟩ := onBall D hD
  obtain ⟨K,hK,τ,hτ,U,hU,run⟩ := tests H hH
  refine ⟨β,hβ,hβs,C,hC,K,hK,τ,hτ,U,hU,?_⟩
  filter_upwards [detector, mono.tendsto_atTop.eventually
    (T.seq.size_tendsto.eventually_ge_atTop (max L L'))] with n detect large
  intro j l hl S E N hn hI hJ sf mf f w χ
  have hL : L ≤ l := (le_max_left _ _).trans large
  have hL' : L' ≤ l := (le_max_right _ _).trans large
  obtain ⟨Q,probe⟩ := run l hl hL E (n := N) hn (green j)
  have hole := div_le_div_of_nonneg_right hσ (Nat.cast_nonneg l : 0 ≤ (l:ℝ))
  have bound := budget l hL' hl E (T.two j) (green j) hsmall hn
  have trial := probe (isCompact_closedBall c r) (isCompact_closedBall R r) subset_rfl subset_rfl hI hJ
  obtain ⟨v,hv,⟨test⟩⟩ := detect (K := K) (τ := τ) (U := U) Q f hole bound trial
  refine ⟨Q,v,hv,test,?_,?_⟩
  · refine LocalGate.fix_tests hl hs (zero_lt_one.trans_le hK) f _ _ ?_
    filter_upwards [test.support] with p hp
    exact fun nz => ⟨(hp nz).1,(hp nz).2.1⟩
  · filter_upwards [test.support] with p hp
    intro nz
    exact normingPhysicalPair_le_of_jointSquare sf mf (zero_lt_one.trans_le hK)
      p.2.2.2 (hp nz).2.1

end CFinalGDRetained
end ThermalCrystals.Ground

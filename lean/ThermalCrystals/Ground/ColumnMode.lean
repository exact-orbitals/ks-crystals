module

public import ThermalCrystals.Ground.ModeSlice
public import ThermalCrystals.Ground.ColumnTest
public import ThermalCrystals.Ground.SharpMultiplier
public import ThermalCrystals.Ground.TwoTagLiftedForms
public import ThermalCrystals.Ground.TwoTagRegularity

/-! # The part of one angular degree of the two-tag column

`ModeBounds` states, for one ground ensemble, one weighted mask `T` and one degree `d`, what the
lifted modes need: the jets of the part of degree `d` of the masked column in the gauge
`exp (κ_d ‖x‖)`, and its source (`ModeSource`). The angular coefficients of the source are those of
`- exp (κ_d ‖x‖) T B(x, y) h(x, y)`, where `B` is the increment of the potential from the axis
`x = 0`. Against a form vector that `T` fixes, the part of degree `d` solves an equation with this
source and with the potential on the axis. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground

namespace LiftRegularity

attribute [local instance] InnerProductSpace.complexToReal

/-- A mask that the operator absorbs does not change the part of one degree. -/
theorem modeColumn_absorb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {K N : H →L[ℝ] H} {u v : Column 6 H}
    {r : ℝ} (d : ℕ) (Z : ℝ) (absorb : ∀ x, K (N x) = K x)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → v z = N (u z)) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
      modeColumn K d Z u z = modeColumn K d Z v z := by
  filter_upwards [maskedTail_absorb (d := d) absorb same,
    maskedTail_absorb (d := d + 1) absorb same] with z h₁ h₂ hz
  rw [modeColumn, modeColumn, h₁ hz, h₂ hz]

/-- `C` bounds the part of degree `d` in the cusp gauge, and its source, in every two-tag system
with the given constants. -/
def ModeConstant (d : ℕ) (r c M κ ζ Z C : ℝ) : Prop :=
  ∀ {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H} {N : H →L[ℝ] H}
    {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ} {w : energyGraph 6 I}
    (S : TwoTagSystem I N K L R r r c M κ ζ Z w)
    (small : r / 2 ^ (d + 5) ≤ r), d + 6 ≤ L → 2 * d + 5 ≤ R →
    SquareBound (tagBall r r) B (fun z => K 0 (energyValue I w z)) →
    EnergyJets I (tagBall (r / 2 ^ (d + 6)) (r / 2 ^ (d + 6))) (d + 3) (C * B)
      (modeColumn (K (d + 6)) d Z (energyValue I w)) ∧
    JetBound (tagBall (r / 2 ^ (d + 6)) (r / 2 ^ (d + 6))) (tagOrder (d + 2) 2) (C * B)
      (fun z => gauge (Z / (d + 1)) z • K (d + 6) ((S.mono small small).forcing d z))

/-- The mode constant bounds the mixed derivatives of the gauged mode and its source. -/
theorem ModeConstant.bounds {d : ℕ} {r c M κ ζ Z C : ℝ} (h : ModeConstant d r c M κ ζ Z C)
    {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H} {N : H →L[ℝ] H}
    {K : ℕ → H →L[ℝ] H} {R : ℕ} {B : ℝ} {w : energyGraph 6 I}
    (S : TwoTagSystem I N K (d + 6) R r r c M κ ζ Z w)
    (small : r / 2 ^ (d + 5) ≤ r) (hR : 2 * d + 5 ≤ R)
    (mass : SquareBound (tagBall r r) B (fun z => K 0 (energyValue I w z)))
    {T : H →L[ℝ] H} (last : K (d + 6) = T) :
    EnergyJets I (tagBall (r / 2 ^ (d + 6)) (r / 2 ^ (d + 6))) (d + 3) (C * B)
      (modeColumn T d Z (energyValue I w)) ∧
    JetBound (tagBall (r / 2 ^ (d + 6)) (r / 2 ^ (d + 6))) (tagOrder (d + 2) 2) (C * B)
      (fun z => gauge (Z / (d + 1)) z • T ((S.mono small small).forcing d z)) :=
  last ▸ h S small le_rfl hR mass

private theorem swap_of_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T A B : H →L[ℝ] H} {x : H} (h : A = B) (swap : T (B x) = B (T x)) : T (A x) = A (T x) :=
  h ▸ swap

section Law

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
  {I : F →L[ℝ] H} {N T : H →L[ℝ] H} {Θ : F}

/-- A test vector that the mask `T` fixes is a test vector for every mask that `T` absorbs. -/
theorem LocalTest.absorb (t : LocalTest I T T Θ) (absorb : ∀ x, T (N x) = T x)
    (comm : ∀ x, N (T x) = T (N x)) : LocalTest I N T Θ where
  fixed := by rw [← t.fixed, comm, absorb]
  sym := t.sym
  form := t.form

/-- The equation of the part of degree `d` of a two-tag system on a smaller ball. -/
theorem TwoTagSystem.ball_modeLaw {K : ℕ → H →L[ℝ] H} {L R : ℕ} {ρ r c M κ ζ Z : ℝ}
    {w : energyGraph 6 I} (S : TwoTagSystem I N K L R ρ ρ c M κ ζ Z w) (d : ℕ) (small : r ≤ ρ)
    (t : LocalTest I T T Θ) (absorb : ∀ x, T (N x) = T x) (swap : ∀ x, N (T x) = T (N x))
    (comm : ∀ z x, T (S.regularField z x) = S.regularField z (T x)) {A : Phys → H →L[ℝ] H}
    (axis : ∀ y, S.regularField (jointTagCoords.symm (0, y)) = A y) {f : Euclid 6 → H}
    (value : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
      modeColumn T d Z (energyValue I w) z = f z) :
    ModeLaw I (tagBall r r) A κ ζ (Z / (d + 1)) d f
      (fun z => gauge (Z / (d + 1)) z • T (S.forcing d z)) Θ := by
  obtain ⟨-, χ, -, -, one⟩ := exists_ball_cutoffs (lt_add_one r) (lt_add_one r)
  exact funext axis ▸ S.modeLaw d (t.absorb absorb swap) (isOpen_tagBall r r)
    (tagBall_mono small small) one comm value

end Law

end LiftRegularity

namespace GroundCell
open Interacting Transport SmoothMultiplier SpectatorSymbol LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q * l ^ 3 - 2

attribute [local instance] InnerProductSpace.complexToReal

/-- `G` is the source of the part of degree `d` of the column under the mask `T`, in the cusp gauge,
and `A` is the potential on the axis of the first tag. -/
structure ModeSource (hn : 2 ≤ M.q * l ^ 3)
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} (c R : Phys) {w C' : ℝ}
    (Q : Γ.TagForm hn gr c R w C')
    (T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) (d : ℕ) (Z ζ r C : ℝ)
    (G : Euclid 6 → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (A : Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) : Prop where
  bound : JetBound (tagBall r r) (tagOrder (d + 2) 2) C G
  coeff : ∀ a : Fin (2 * d + 1), ∀ᵐ p ∂radiusMeasure, p.1 < r → ‖p.2‖ < r →
    angCoeff ⟨d, a⟩ (tagSliceAt G p.2) p.1 = -Real.exp (Z / (d + 1) * p.1) •
      T (angCoeff ⟨d, a⟩ (fun x => Γ.twoHoleBMultiplier hn gr c R w x p.2
        (Γ.twoHoleGaugedColumn hn c R ζ (x, p.2))) p.1)
  axis : Γ.AxisPotential Q T r A
  law : ∀ Θ : Q.Carrier, LocalTest (realEvaluation Q) T T Θ →
    ModeLaw (realEvaluation Q) (tagBall r r) A (C' + ζ ^ 2 / 2) ζ (Z / (d + 1)) d
      (modeColumn T d Z (Γ.nearColumn hn c R r)) G Θ

/-- The bounds for the part of degree `d` of the column under the mask `T`, in the cusp gauge, and
for its source. -/
structure ModeBounds (hn : 2 ≤ M.q * l ^ 3)
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} (c R : Phys) {w C' : ℝ}
    (Q : Γ.TagForm hn gr c R w C')
    (T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) (d : ℕ) (Z ζ r C : ℝ) : Prop where
  mode : EnergyJets (realEvaluation Q) (tagBall r r) (d + 3) C
    (modeColumn T d Z (Γ.nearColumn hn c R r))
  source : ∃ G A, Γ.ModeSource hn c R Q T d Z ζ r C G A

section Cell

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (r_obs δ : ℝ)
variable {a b C C' r c₁ B κ ζ Z : ℝ} {K last : ℕ} {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {F : Phys × Phys → C(HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ last), ℝ)}

/-- The coefficients of the source of a system. -/
theorem forcing_coeff
    {Q : Γ.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN gr (reducePosition (Λ.supercell l hl) c)
      (reducePosition (Λ.supercell l hl) R) (((8 * δ) / (2:ℝ) ^ last) / (l:ℝ)) C'}
    (hn : 2 ≤ M.q * l ^ 3) (hδ : 0 < δ)
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F)
    (p q : ℝ) {i m : ℕ} (him : i + 1 ≤ m) (hm : m ≤ last) (hi : i + 1 ≤ last) (hra : r ≤ a)
    {N : ColumnSpace' S nₛ →L[ℝ] ColumnSpace' S nₛ}
    {Ks : ℕ → ColumnSpace' S nₛ →L[ℝ] ColumnSpace' S nₛ} {L J : ℕ} {c₂ C₂ : ℝ}
    {w : energyGraph 6 (realEvaluation Q)}
    (sys : TwoTagSystem (realEvaluation Q) N Ks L J r r c₂ C₂ κ ζ Z w)
    (field : ∀ z, sys.regularField z =
      -exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) (F (jointTagCoords z)))
    (value : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
      energyValue (realEvaluation Q) w z =
        symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ last))
          (Γ.twoHoleGaugedColumn hn c R ζ (jointTagCoords z)))
    {u : Column 6 (ColumnSpace' S nₛ)}
    (column : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
      u z = Γ.twoHoleGaugedColumn hn c R ζ (jointTagCoords z)) {d : ℕ} (e : Fin (2 * d + 1)) :
    ∀ᵐ s ∂radiusMeasure, s.1 < r → ‖s.2‖ < r →
      angCoeff ⟨d, e⟩ (tagSliceAt (fun z => LiftRegularity.gauge (Z / (d + 1)) z •
        symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i) (sys.forcing d z)) s.2) s.1 =
      -Real.exp (Z / (d + 1) * s.1) • symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)
        (angCoeff ⟨d, e⟩ (fun x => Γ.twoHoleBMultiplier hn gr c R ((8 * δ) / (2:ℝ) ^ last) x s.2
          (Γ.twoHoleGaugedColumn hn c R ζ (x, s.2))) s.1) := by
  refine sys.gauged_forcing_coeff d e (Z / (d + 1))
    (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i))
    (Γ.twoHoleBMultiplier hn gr c R ((8 * δ) / (2:ℝ) ^ last)) (Γ.twoHoleGaugedColumn hn c R ζ) u
    ?_ column ?_
  · exact fun y hy => (Γ.continuousOn_twoTagBMultiplier η c R r_obs δ hn jets y).mono fun x hx =>
      show (x, y) ∈ ball (0 : Phys × Phys) a from
        mem_ball_zero_iff.mpr ((max_lt (mem_ball_zero_iff.mp hx) hy).trans_le hra)
  · refine value.mono fun z h hz => ?_
    have near : (tagX z, tagY z) ∈ ball (0 : Phys × Phys) a :=
      mem_ball_zero_iff.mpr ((max_lt hz.1 hz.2).trans_le hra)
    have key := Γ.tagWeightedMask_increment η hη c R r_obs δ hn hδ jets p q him hm hi near
      (Γ.twoHoleGaugedColumn hn c R ζ (jointTagCoords z))
    have inc := sys.increment_eq (P := fun z => -exteriorMult S
      (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) (F (jointTagCoords z))) field (h hz)
    refine (congrArg _ (inc.trans ?_)).trans key
    rw [axisPoint, jointTagCoords.apply_symm_apply]
    rfl

/-- At one cell size: the constant of the abstract theorem bounds the part of degree `d` of the
column under one weighted mask, and its source. -/
theorem cell_modeBounds {d : ℕ}
    (Q : Γ.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN gr (reducePosition (Λ.supercell l hl) c)
      (reducePosition (Λ.supercell l hl) R) (((8 * δ) / (2:ℝ) ^ last) / (l:ℝ)) C')
    (hn : 2 ≤ M.q * l ^ 3) (hδ : 0 < δ) (hC : 0 ≤ C) (hc₁ : 1 ≤ c₁)
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C (2 * d + 5) F)
    (mat : JointPotentialMatrix Q b) (p q : ℝ) {i : ℕ} (depth : i + (d + 6) + 2 ≤ last)
    (first : ∀ n < d + 6, ∀ x : SectorConfig (M.q * l ^ 3 - 2),
      (∑ s, ∑ k, ((Γ.twoHoleWeightedMaskFirst η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
        (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs (p + n) (q + n) δ (i + n)).d s k x) ^ 2) ≤
        c₁ ^ 2 * (Γ.tagWeightedMask η hη c R r_obs δ (p + n + 1) (q + n + 1) (i + n + 1) x) ^ 2)
    (hr : 0 < r) (hra : r ≤ a) (hrb : r ≤ b)
    (tags : FieldTagLadder (Λ.supercell l hl) 0 c R r (2 * r) B)
    (hκ : κ = C' + ζ ^ 2 / 2) (hζ : ζ = twoHoleSiteCharge M l hl (reducePosition S R))
    (hZ : Z = twoHoleSiteCharge M l hl (reducePosition S c)) {B₀ Cs : ℝ}
    (mass : SquareBound (tagBall r r) B₀ fun z =>
      symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ (p + (d + 6 : ℕ)) (q + (d + 6 : ℕ)) (i + (d + 6)))
        (Γ.twoHoleGaugedColumn hn c R (twoHoleSiteCharge M l hl (reducePosition S R))
          (jointTagCoords z)))
    (const : ModeConstant d r c₁ C κ ζ Z Cs)
    (column : ∀ ρ ≤ r, ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ ρ →
      Γ.nearColumn hn c R ρ z = Γ.twoHoleGaugedColumn hn c R
        (twoHoleSiteCharge M l hl (reducePosition S R)) (jointTagCoords z)) :
    Γ.ModeBounds hn c R Q (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)) d Z ζ
      (r / 2 ^ (d + 6)) (Cs * B₀) := by
  have small : r / 2 ^ (d + 5) ≤ r := div_le_self hr.le (one_le_pow₀ one_le_two)
  have small' : r / 2 ^ (d + 6) ≤ r / 2 ^ (d + 5) :=
    div_le_div_of_nonneg_left hr.le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have cell := Γ.exists_cell_system η hη c R r_obs δ Q hn hδ hC hc₁ jets mat p q (i := i)
    (L := d + 6) depth (fun j _ => first _ (by omega)) hra hrb tags hκ hζ hZ mass
  refine cell.elim fun w sys => sys.2.1.elim fun system field => ?_
  have bounds := const.bounds system small le_rfl sys.2.2
    (Γ.tagLadder_last η hη c R r_obs δ p q i (d + 6))
  have value : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      z ∈ tagBall (r / 2 ^ (d + 6)) (r / 2 ^ (d + 6)) →
        modeColumn (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)) d Z
          (Γ.nearColumn hn c R (r / 2 ^ (d + 6))) z =
        modeColumn (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)) d Z
          (energyValue (realEvaluation Q) w) z := by
    refine modeColumn_absorb d Z
      (N := symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ last)))
      (Γ.tagWeightedMask_absorb η hη c R r_obs δ hδ p q (by omega)) ?_
    filter_upwards [sys.1, column _ (small'.trans small)] with z h₁ h₂ hz
    exact (h₁ (tagBall_mono (small'.trans small) (small'.trans small) hz)).trans
      (congrArg _ (h₂ hz).symm)
  constructor
  · exact bounds.1.congr (isOpen_tagBall _ _) value
  · refine ⟨_, fun y => -exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ
      (show i + (d + 6) + 1 ≤ last by omega)) (F (0, y)), bounds.2, fun e => ?_, ?_, fun Θ t => ?_⟩
    · have coeff := Γ.forcing_coeff η hη c R r_obs δ hn hδ jets p q (i := i)
        (m := i + (d + 6) + 1) (by omega) (by omega) (by omega) (small.trans hra)
        (system.mono small small) field
        (sys.1.mono fun z h hz => (h (tagBall_mono small small hz)).trans (by rw [hζ]))
        ((column _ small).mono fun z h hz => (h hz).trans (by rw [hζ])) e
      exact coeff.mono fun s h h₁ h₂ => h (h₁.trans_le small') (h₂.trans_le small')
    · exact Γ.axisPotential η hη c R r_obs δ Q hδ hC jets mat p q (by omega) (by omega)
        ((small'.trans small).trans hra) ((small'.trans small).trans hrb)
    · refine hκ ▸ (system.mono small small).ball_modeLaw d small' t
        (Γ.tagWeightedMask_absorb η hη c R r_obs δ hδ p q (by omega)) (fun x => symbolMult_comm _ _ x)
        (fun z x => ?_) (fun y => ?_) (value.mono fun z h hz => (h hz).symm)
      · exact swap_of_eq (field z) (Γ.symbol_potential_comm η hη c R r_obs δ hδ p q
          (show i + (d + 6) + 1 ≤ last by omega) _ x)
      · exact (field _).trans (by rw [jointTagCoords.apply_symm_apply])

end Cell

private theorem exists_fine_widths (x : ℝ) {δ₁ : ℝ} (h₁ : 0 < δ₁) (m : ℕ) :
    ∃ n₀ : ℕ, m ≤ n₀ ∧ ∀ n ≥ n₀, x / (2:ℝ) ^ n ≤ δ₁ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (x / δ₁) one_lt_two
  refine ⟨m + k, Nat.le_add_right _ _, fun n hn => ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ h₁] at hk
  have grow : (2:ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
  nlinarith

/-- The mixed Sobolev bounds for the gauged modes of the two-tag column. The part of degree `d ≤ d₀`
of the column of every ground ensemble in every large cell, under every weighted mask of depth at
most `I₀`, satisfies `ModeBounds` with one radius and one bound. The form space may have the width
`8δ / 2 ^ n` of any deep enough mask, any shift, and any radius `b` on which its potential is
represented. -/
theorem exists_mode_bounds (M : NeutralMotif Λ) {c R : Phys} (ne : c ≠ R) {δ : ℝ} (hδ : 0 < δ)
    (d₀ I₀ : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C' : ℝ, ∀ b : ℝ, 0 < b →
    ∃ a > (0:ℝ), ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r_obs : ℝ, 0 < r_obs → r_obs < a → ∀ d ≤ d₀,
    ∃ r > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
      (Q : Γ.TagForm hn g c R ((8 * δ) / (2:ℝ) ^ n) C'), JointPotentialMatrix Q b →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → Γ.nearColumn hn c R r z =
        Γ.twoHoleGaugedColumn hn c R (centreCharge M R) (jointTagCoords z)) ∧
      ∀ i ≤ I₀, ∀ p q : ℝ, |p| ≤ I₀ → |q| ≤ I₀ →
        Γ.ModeBounds hn c R Q (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ p q i)) d
          (centreCharge M c) (centreCharge M R) r C := by
  -- the constants before the smear
  obtain ⟨δ₁, h₁, jets⟩ := exists_increment_jets M ne
  obtain ⟨n₀, deep, width⟩ := exists_fine_widths (8 * δ) h₁ (I₀ + (d₀ + 6) + 2)
  refine ⟨n₀, fun n hn₀ C' b hb => ?_⟩
  have hw : 0 < (8 * δ) / (2:ℝ) ^ n := by positivity
  obtain ⟨a₁, ha₁, ρ₁, hρ₁, jets⟩ := jets _ hw (width n hn₀)
  obtain ⟨a₂, ha₂, mass⟩ := exists_mask_mass M ne hδ (I₀ + (d₀ + 6)) (I₀ + (d₀ + 6))
  obtain ⟨r, hr, hr₁, hra₁, hrb, hra₂⟩ : ∃ r > (0:ℝ), r ≤ 1 ∧ r ≤ a₁ ∧ r ≤ b ∧ r ≤ a₂ :=
    ⟨min (min 1 a₁) (min b a₂), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨A, -, l₂, tags⟩ := exists_fieldTagLadder Λ 0 hr (show r < 2 * r by linarith)
  refine ⟨min ρ₁ a₂, by positivity, fun η ρ hη hρ r_obs hro hroa d hd => ?_⟩
  -- the constants after the smear and the observation radius
  obtain ⟨C₁, hC₁, l₃, jets⟩ := jets η hη (hρ.trans (min_le_left _ _)) r_obs hro (2 * d + 5)
  obtain ⟨c₁, hc₁, l₄, first⟩ := exists_weightedMask_le M η hη r_obs ((I₀ + (d₀ + 6) : ℕ) : ℝ) hδ
    (I₀ + (d₀ + 6))
  obtain ⟨B, hB, l₅, mass⟩ := mass η hη (hρ.trans (min_le_right _ _)) r_obs hro
    (hroa.trans_le (min_le_right _ _))
  obtain ⟨Ct, hCt, const⟩ : ∃ Ct : ℝ, 0 ≤ Ct ∧ ModeConstant d r c₁ C₁
      (C' + centreCharge M R ^ 2 / 2) (centreCharge M R) (centreCharge M c) Ct :=
    exists_system_mode.{0, 0} d hr hr₁ c₁ C₁ _ _ _ (zero_le_one.trans hc₁) hC₁
  refine ⟨r / 2 ^ (d + 6), by positivity, Ct * B, mul_nonneg hCt hB,
    max l₂ (max l₃ (max l₄ l₅)), ?_⟩
  intro l hL hl Γ hn gr Q mat
  simp only [ge_iff_le, max_le_iff] at hL
  have small : r / 2 ^ (d + 6) ≤ r := div_le_self hr.le (one_le_pow₀ one_le_two)
  obtain ⟨tags⟩ := tags l hL.1 hl c R
  have column (s : ℝ) (hs : s ≤ r) : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall s s →
      Γ.nearColumn hn c R s z = Γ.twoHoleGaugedColumn hn c R
        (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R)) (jointTagCoords z) := by
    obtain ⟨B', bound⟩ := Γ.exists_gauged_squareBound hn (tags.cut 0)
      ((tags.core 0).1.mono (closedBall_subset_closedBall hs))
      ((tags.core 0).2.mono (closedBall_subset_closedBall hs))
      (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R))
    exact columnOn_eq bound (isOpen_tagBall _ _).measurableSet
  refine ⟨by simpa only [twoHoleSiteCharge_reducePosition] using column _ small,
    fun i hi p q hp hq => ?_⟩
  obtain ⟨F, jets⟩ := jets l hL.2.1 hl Γ (Nat.sub_add_cancel hn).symm gr
  have weight {x : ℝ} (hx : |x| ≤ I₀) {n : ℕ} (hn : n ≤ d₀ + 6) :
      |x + n| ≤ ((I₀ + (d₀ + 6) : ℕ) : ℝ) := by
    have h : (n:ℝ) ≤ ((d₀ + 6 : ℕ) : ℝ) := by exact_mod_cast hn
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hx ((Nat.abs_cast n).trans_le h))
  exact Γ.cell_modeBounds η hη c R r_obs δ Q hn hδ hC₁ hc₁ jets mat p q (by omega)
    (fun n hn' => first l hL.2.2.1 hl Γ c R _ _ _ _ (weight hp (by omega)) (weight hq (by omega))
      _ (by omega)) hr hra₁ hrb tags rfl (twoHoleSiteCharge_reducePosition M l hl R).symm
    (twoHoleSiteCharge_reducePosition M l hl c).symm
    (mass l hL.2.2.2 hl Γ hn gr _ (by omega) _ _
      ((le_abs_self _).trans (weight hp (by omega))) ((le_abs_self _).trans (weight hq (by omega)))
        r hra₂) const column

end GroundCell

end ThermalCrystals.Ground

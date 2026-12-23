module

public import ThermalCrystals.Ground.TagIncrementSystem
public import ThermalCrystals.Ground.TailBound
public import ThermalCrystals.Ground.WeightedMass

/-! # Regularity of the two-tag column

Let `v` be the column of a ground ensemble near two tags, with the cusp of the second tag removed
by the gauge, and let `T_d v` be its part of angular degrees at least `d` in the first tag `x`.
Under a weighted mask `J_i 𝔐^p 𝔖^q` the derivatives of `T_d v` of order `j ≤ d₀ + 3` in the first
tag and of order at most two in the second are square integrable with the weight
`‖x‖ ^ (j - d - 2)₊`, for `d ≤ d₀ + 1`. The bounds and the radius do not depend on the cell size
(`exists_two_tag_regularity`). The first order with a weight is `j = d + 3`. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section Abstract

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {K N : H →L[ℝ] H} {u v : Column 6 H} {f g : Euclid 6 → H}
  {J m d : ℕ} {r r' B B' : ℝ}

/-- A mask that the operator absorbs does not change the masked tail. -/
theorem maskedTail_absorb (absorb : ∀ x, K (N x) = K x)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → v z = N (u z)) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
      maskedTail K d u z = maskedTail K d v z := by
  have near : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
      v z = N.compLpL 2 volume u z := by
    filter_upwards [same, N.coeFn_compLpL u] with z h₁ h₂ hz
    rw [h₁ hz, h₂]
  filter_upwards [twoTagTail_local (d := d) (tagProduct_tagBall r r) near,
    twoTagTail_fibre (d := d) N u] with z h₁ h₂ hz
  rw [maskedTail, maskedTail, h₁ hz, h₂, absorb]

theorem TailState.of_eq (h : TailState K v J d r r' B)
    (eq : K = N) : TailState N v J d r r' B := eq ▸ h

/-- `C` bounds the tails of degree at most `D`, for the order `J` in the first tag, in every two-tag
system with the given constants. -/
def StateConstant (D J : ℕ) (r c M κ ζ Z C : ℝ) : Prop :=
  ∀ {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H} {N : H →L[ℝ] H}
    {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ} {w : energyGraph 6 I},
    TwoTagSystem I N K L R r r c M κ ζ Z w → J + 2 ≤ L → J + 1 + D ≤ R →
    SquareBound (tagBall r r) B (fun z => K 0 (energyValue I w z)) →
    ∀ d ≤ D, TailState (K (J + 2)) (energyValue I w) J d (r / 2 ^ (J + 3)) (r / 2 ^ (J + 3)) (C * B)

end Abstract

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open Interacting Transport SmoothMultiplier SpectatorSymbol LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q * l ^ 3 - 2

/-- The gauged two-tag column within the distance `r` of the two centres. -/
def nearColumn (hn : 2 ≤ M.q * l ^ 3) (c R : Phys) (r : ℝ) :
    Column 6 (ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) :=
  columnOn (tagBall r r) fun z => Γ.twoHoleGaugedColumn hn c R
    (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R)) (jointTagCoords z)

section Cell

attribute [local instance] InnerProductSpace.complexToReal

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (r_obs δ : ℝ)

theorem tagLadder_last (p q : ℝ) (i L : ℕ) : Γ.tagLadder η hη c R r_obs δ p q i L L =
    symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i) := by
  rw [tagLadder, Nat.sub_self, Nat.cast_zero, add_zero, add_zero, add_zero]

/-- A weighted mask absorbs a finer mask. -/
theorem tagWeightedMask_absorb (hδ : 0 < δ) (p q : ℝ) {i m : ℕ} (him : i + 1 ≤ m) (x : ColumnSpace' S nₛ) :
    symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)
        (symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ m)) x) =
      symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i) x := by
  rw [← symbolMult_mul]
  refine congrArg (fun g => symbolMult S g x) (ContinuousMap.ext fun y => ?_)
  exact (mul_comm _ _).trans (Γ.maskRep_mul_weightedMask η hη c R _ _ r_obs p q δ hδ him y)

variable {a b C C' r c₁ B κ ζ Z : ℝ} {K last : ℕ} {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {F : Phys × Phys → C(HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ last), ℝ)}

/-- At one cell size, one weighted mask and one order: the system of the column, and the bound that
starts the induction. -/
theorem exists_cell_system
    (Q : Γ.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN gr (reducePosition (Λ.supercell l hl) c)
      (reducePosition (Λ.supercell l hl) R) (((8 * δ) / (2:ℝ) ^ last) / (l:ℝ)) C')
    (hn : 2 ≤ M.q * l ^ 3) (hδ : 0 < δ) (hC : 0 ≤ C) (hc₁ : 1 ≤ c₁)
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F)
    (mat : JointPotentialMatrix Q b) (p q : ℝ) {i L : ℕ} (depth : i + L + 2 ≤ last)
    (first : ∀ j < L, ∀ x : SectorConfig (M.q * l ^ 3 - 2),
      (∑ s, ∑ k, ((Γ.twoHoleWeightedMaskFirst η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
        (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs (p + (L - (j + 1) : ℕ))
          (q + (L - (j + 1) : ℕ)) δ (i + (L - (j + 1)))).d s k x) ^ 2) ≤
        c₁ ^ 2 * (Γ.tagWeightedMask η hη c R r_obs δ (p + (L - (j + 1) : ℕ) + 1)
          (q + (L - (j + 1) : ℕ) + 1) (i + (L - (j + 1)) + 1) x) ^ 2)
    (hra : r ≤ a) (hrb : r ≤ b) (tags : FieldTagLadder (Λ.supercell l hl) 0 c R r (2 * r) B)
    (hκ : κ = C' + ζ ^ 2 / 2) (hζ : ζ = twoHoleSiteCharge M l hl (reducePosition S R))
    (hZ : Z = twoHoleSiteCharge M l hl (reducePosition S c)) {B₀ : ℝ}
    (mass : SquareBound (tagBall r r) B₀ fun z =>
      symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ (p + L) (q + L) (i + L))
        (Γ.twoHoleGaugedColumn hn c R (twoHoleSiteCharge M l hl (reducePosition S R))
          (jointTagCoords z))) :
    ∃ w : energyGraph 6 (realEvaluation Q),
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → energyValue (realEvaluation Q) w z =
        symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ last))
          (Γ.twoHoleGaugedColumn hn c R (twoHoleSiteCharge M l hl (reducePosition S R))
            (jointTagCoords z))) ∧
      (∃ sys : TwoTagSystem (realEvaluation Q)
        (symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + L + 1))))
        (Γ.tagLadder η hη c R r_obs δ p q i L) L K r r c₁ C κ ζ Z w,
        ∀ z, sys.regularField z = -exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ
          (show i + L + 1 ≤ last by omega)) (F (jointTagCoords z))) ∧
      SquareBound (tagBall r r) B₀ fun z =>
        Γ.tagLadder η hη c R r_obs δ p q i L 0 (energyValue (realEvaluation Q) w z) := by
  subst hκ hζ hZ
  have geo := tags.tensor_chart 0
  have near (z) (hz : z ∈ tagBall r r) : ‖jointTagCoords z‖ < r := max_lt hz.1 hz.2
  have system := Γ.exists_tagIncrementSystem Q hn hδ hC hc₁ jets mat p q depth first (tags.cut 0)
    geo.1 geo.2.1 (r := r)
    (fun z hz => ⟨mem_ball_zero_iff.mpr ((near z hz).trans_le hra), (near z hz).le.trans hrb⟩)
    fun z hz => ⟨geo.2.2.1 _ (mem_ball_zero_iff.mpr hz.1), geo.2.2.2 _ (mem_ball_zero_iff.mpr hz.2)⟩
  refine system.elim fun w sys => ⟨w, sys.1, sys.2, mass.congr ?_⟩
  filter_upwards [ae_restrict_of_ae sys.1, ae_restrict_mem (isOpen_tagBall r r).measurableSet]
    with z h hz
  rw [h hz]
  exact Γ.tagWeightedMask_absorb η hη c R r_obs δ hδ (p + L) (q + L) (by omega) _

/-- At one cell size: the constants of the abstract theorem bound the tails of the column. -/
theorem cell_tailBound {d₀ : ℕ}
    (Q : Γ.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN gr (reducePosition (Λ.supercell l hl) c)
      (reducePosition (Λ.supercell l hl) R) (((8 * δ) / (2:ℝ) ^ last) / (l:ℝ)) C')
    (hn : 2 ≤ M.q * l ^ 3) (hδ : 0 < δ) (hC : 0 ≤ C) (hc₁ : 1 ≤ c₁)
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C
      (d₀ + 3 + 1 + (d₀ + 1)) F)
    (mat : JointPotentialMatrix Q b) (p q : ℝ) {i : ℕ} (depth : i + (d₀ + 5) + 2 ≤ last)
    (first : ∀ n < d₀ + 5, ∀ x : SectorConfig (M.q * l ^ 3 - 2),
      (∑ s, ∑ k, ((Γ.twoHoleWeightedMaskFirst η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
        (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs (p + n) (q + n) δ (i + n)).d s k x) ^ 2) ≤
        c₁ ^ 2 * (Γ.tagWeightedMask η hη c R r_obs δ (p + n + 1) (q + n + 1) (i + n + 1) x) ^ 2)
    (hr : 0 < r) (hra : r ≤ a) (hrb : r ≤ b)
    (tags : FieldTagLadder (Λ.supercell l hl) 0 c R r (2 * r) B)
    (hκ : κ = C' + ζ ^ 2 / 2) (hζ : ζ = twoHoleSiteCharge M l hl (reducePosition S R))
    (hZ : Z = twoHoleSiteCharge M l hl (reducePosition S c)) {B₀ Cs : ℝ} (hB₀ : 0 ≤ B₀)
    (mass : ∀ n ≤ d₀ + 5, SquareBound (tagBall r r) B₀ fun z =>
      symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ (p + n) (q + n) (i + n))
        (Γ.twoHoleGaugedColumn hn c R (twoHoleSiteCharge M l hl (reducePosition S R))
          (jointTagCoords z)))
    (states : ∀ J < d₀ + 3, ∃ Ct ≤ Cs, StateConstant (d₀ + 1) (J + 1) r c₁ C κ ζ Z Ct)
    (column : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      z ∈ tagBall (r / 2 ^ (d₀ + 6)) (r / 2 ^ (d₀ + 6)) →
        Γ.nearColumn hn c R (r / 2 ^ (d₀ + 6)) z = Γ.twoHoleGaugedColumn hn c R
          (twoHoleSiteCharge M l hl (reducePosition S R)) (jointTagCoords z)) {d : ℕ}
    (hd : d ≤ d₀ + 1) :
    TailBound (d₀ + 3) d (r / 2 ^ (d₀ + 6)) (Cs * B₀) (maskedTail
      (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)) d
        (Γ.nearColumn hn c R (r / 2 ^ (d₀ + 6)))) := by
  have small : r / 2 ^ (d₀ + 6) ≤ r := div_le_self hr.le (one_le_pow₀ one_le_two)
  refine TailBound.of_states (K := symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i))
    (fun J hJ hJm => ?_) (by omega)
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le' hJ
  obtain ⟨Ct, le, states⟩ := states J (by omega)
  have cell := Γ.exists_cell_system η hη c R r_obs δ Q hn hδ hC hc₁ jets mat p q (i := i)
    (L := J + 1 + 2) (by omega) (fun j _ => first _ (by omega)) hra hrb tags hκ hζ hZ
    (mass _ (by omega))
  refine cell.elim fun w sys => sys.2.1.elim fun system _ =>
    ⟨energyValue (realEvaluation Q) w, ?_, ?_⟩
  · have state := states system le_rfl (by omega) sys.2.2 d hd
    have radius : r / 2 ^ (d₀ + 6) ≤ r / 2 ^ (J + 1 + 3) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    exact (state.of_eq (Γ.tagLadder_last η hη c R r_obs δ p q i (J + 1 + 2))).mono radius radius
      (mul_le_mul_of_nonneg_right le hB₀)
  · refine maskedTail_absorb (N := symbolMult S (twoHoleMaskRep (M := M) (hl := hl)
      c R ((8 * δ) / (2:ℝ) ^ last))) (Γ.tagWeightedMask_absorb η hη c R r_obs δ hδ p q (by omega)) ?_
    filter_upwards [sys.1, column] with z h₁ h₂ hz
    exact (h₁ (tagBall_mono small small hz)).trans (congrArg _ (h₂ hz).symm)

end Cell

section Uniform

attribute [local instance] InnerProductSpace.complexToReal

theorem exists_fine_rung (x : ℝ) {δ₁ δ₂ : ℝ} (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) (m : ℕ) :
    ∃ last : ℕ, m ≤ last ∧ x / (2:ℝ) ^ last ≤ δ₁ ∧ x / (2:ℝ) ^ last ≤ δ₂ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (x / min δ₁ δ₂) one_lt_two
  have pos : 0 < min δ₁ δ₂ := lt_min h₁ h₂
  have le : x / (2:ℝ) ^ (m + k) ≤ min δ₁ δ₂ := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ pos] at hk
    have grow : (2:ℝ) ^ k ≤ 2 ^ (m + k) := pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)
    nlinarith
  exact ⟨m + k, Nat.le_add_right _ _, le.trans (min_le_left _ _), le.trans (min_le_right _ _)⟩

/-- The uniform weighted Sobolev bounds for the two-tag column. The centres
`c ≠ R`, the width `δ` of the masks, the degree `d₀` and the depth `I₀` come first, then the smear,
then the observation radius; the radius `r`, the bound `C` and the size `L₀` depend only on these.
They serve every cell of size at least `L₀`, every ground ensemble, every weighted mask
`J_i 𝔐^p 𝔖^q` of depth at most `I₀`, and all angular degrees at once. -/
theorem exists_two_tag_regularity (M : NeutralMotif Λ) {c R : Phys} (ne : c ≠ R) {δ : ℝ}
    (hδ : 0 < δ) (d₀ I₀ : ℕ) :
    ∃ a > (0:ℝ), ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r_obs : ℝ, 0 < r_obs → r_obs < a →
    ∃ r > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q * l ^ 3), GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → Γ.nearColumn hn c R r z =
        Γ.twoHoleGaugedColumn hn c R (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R))
          (jointTagCoords z)) ∧
      ∀ i ≤ I₀, ∀ p q : ℝ, |p| ≤ I₀ → |q| ≤ I₀ → ∀ d ≤ d₀ + 1,
        TailBound (d₀ + 3) d r C (maskedTail
          (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ p q i)) d
            (Γ.nearColumn hn c R r)) := by
  -- the constants before the smear
  obtain ⟨δ₁, h₁, jets⟩ := exists_increment_jets M ne
  obtain ⟨δ₂, h₂, forms⟩ := exists_jointPotentialMatrix M ne
  obtain ⟨last, deep, w₁, w₂⟩ : ∃ last : ℕ, I₀ + (d₀ + 5) + 2 ≤ last ∧
      (8 * δ) / (2:ℝ) ^ last ≤ δ₁ ∧ (8 * δ) / (2:ℝ) ^ last ≤ δ₂ :=
    exists_fine_rung (8 * δ) h₁ h₂ _
  have hw : 0 < (8 * δ) / (2:ℝ) ^ last := by positivity
  obtain ⟨a₁, ha₁, ρ₁, hρ₁, jets⟩ := jets _ hw w₁
  obtain ⟨b, hb, C', hC', l₁, forms⟩ := forms _ hw w₂
  obtain ⟨a₂, ha₂, mass⟩ := exists_mask_mass M ne hδ (I₀ + (d₀ + 5)) (I₀ + (d₀ + 5))
  obtain ⟨r, hr, hr₁, hra₁, hrb, hra₂⟩ : ∃ r > (0:ℝ), r ≤ 1 ∧ r ≤ a₁ ∧ r ≤ b ∧ r ≤ a₂ :=
    ⟨min (min 1 a₁) (min b a₂), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨A, -, l₂, tags⟩ := exists_fieldTagLadder Λ 0 hr (show r < 2 * r by linarith)
  refine ⟨min ρ₁ a₂, by positivity, fun η ρ hη hρ r_obs hro hroa => ?_⟩
  -- the constants after the smear and the observation radius
  obtain ⟨C₁, hC₁, l₃, jets⟩ := jets η hη (hρ.trans (min_le_left _ _)) r_obs hro
    (d₀ + 3 + 1 + (d₀ + 1))
  obtain ⟨c₁, hc₁, l₄, first⟩ := exists_weightedMask_le M η hη r_obs ((I₀ + (d₀ + 5) : ℕ) : ℝ) hδ
    (I₀ + (d₀ + 5))
  obtain ⟨B, hB, l₅, mass⟩ := mass η hη (hρ.trans (min_le_right _ _)) r_obs hro
    (hroa.trans_le (min_le_right _ _))
  have constant (J : ℕ) : ∃ Ct : ℝ, 0 ≤ Ct ∧ StateConstant (d₀ + 1) (J + 1) r c₁ C₁
      (C' + centreCharge M R ^ 2 / 2) (centreCharge M R) (centreCharge M c) Ct :=
    exists_tail_state.{0, 0} (d₀ + 1) (J + 1) (by omega) hr hr₁ hr c₁ C₁ _ _ _
      (zero_le_one.trans hc₁) hC₁
  choose Ct hCt states using constant
  have total : 0 ≤ ∑ J ∈ Finset.range (d₀ + 3), Ct J := Finset.sum_nonneg fun J _ => hCt J
  refine ⟨r / 2 ^ (d₀ + 6), by positivity, (∑ J ∈ Finset.range (d₀ + 3), Ct J) * B,
    mul_nonneg total hB, max (max l₁ l₂) (max l₃ (max l₄ l₅)), ?_⟩
  intro l hL hl Γ hn gr
  simp only [ge_iff_le, max_le_iff] at hL
  have small : r / 2 ^ (d₀ + 6) ≤ r := div_le_self hr.le (one_le_pow₀ one_le_two)
  obtain ⟨tags⟩ := tags l hL.1.2 hl c R
  have column : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall (r / 2 ^ (d₀ + 6))
      (r / 2 ^ (d₀ + 6)) →
      Γ.nearColumn hn c R (r / 2 ^ (d₀ + 6)) z = Γ.twoHoleGaugedColumn hn c R
        (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R)) (jointTagCoords z) := by
    obtain ⟨B', bound⟩ := Γ.exists_gauged_squareBound hn (tags.cut 0)
      ((tags.core 0).1.mono (closedBall_subset_closedBall small))
      ((tags.core 0).2.mono (closedBall_subset_closedBall small))
      (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R))
    exact columnOn_eq bound (isOpen_tagBall _ _).measurableSet
  refine ⟨column, fun i hi p q hp hq d hd => ?_⟩
  have hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
  obtain ⟨F, jets⟩ := jets l hL.2.1 hl Γ hN gr
  have weight {x : ℝ} (hx : |x| ≤ I₀) {n : ℕ} (hn : n ≤ d₀ + 5) :
      |x + n| ≤ ((I₀ + (d₀ + 5) : ℕ) : ℝ) := by
    have h : (n:ℝ) ≤ ((d₀ + 5 : ℕ) : ℝ) := by exact_mod_cast hn
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hx ((Nat.abs_cast n).trans_le h))
  refine (forms l hl hL.1.1 Γ hN gr).elim fun Q form => Γ.cell_tailBound η hη c R r_obs δ Q hn hδ
    hC₁ hc₁ jets form p q (by omega) (fun n hn' => first l hL.2.2.1 hl Γ c R _ _ _ _
      (weight hp hn'.le) (weight hq hn'.le) _ (by omega)) hr hra₁ hrb tags rfl
    (twoHoleSiteCharge_reducePosition M l hl R).symm (twoHoleSiteCharge_reducePosition M l hl c).symm hB
    (fun n hn' => mass l hL.2.2.2 hl Γ hn gr _ (by omega) _ _
      ((le_abs_self _).trans (weight hp hn')) ((le_abs_self _).trans (weight hq hn')) r hra₂)
    (fun J hJ => ⟨Ct J, Finset.single_le_sum (fun J _ => hCt J) (Finset.mem_range.mpr hJ),
      states J⟩) column hd

end Uniform

end ThermalCrystals.Ground.GroundCell

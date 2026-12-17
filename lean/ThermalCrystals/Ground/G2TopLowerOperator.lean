import ThermalCrystals.Ground.G2TopLowerFieldBound
import ThermalCrystals.Ground.G2TopFieldProfile

/-! # The lower receiver factor as a real operator on the physical column -/

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

/-- The two fixed operators need no separability assumption on the space
of bounded operators. Only their scalar coefficient varies on the chart. -/
private theorem lower_affine_operator (S : Lattice) {n : ℕ} {Y : Set Phys} (hY : MeasurableSet Y)
    {A : Set (ColumnIndex' n)} (hA : MeasurableSet A)
    {J F T : ColumnIndex' n → ℝ} (mJ : Measurable J) (hJ : ∀ p, |J p| ≤ 1)
    (mF : Measurable F) (hF : ∀ p, 1 ≤ F p) (mT : BddSymbol T)
    {D C : ℝ} (hd : 0 ≤ D) (hc : 0 ≤ C) (hT : ∀ p ∈ A, |T p| ≤ F p * D)
    {b : Phys → ℝ} (mb : ContinuousOn b Y) (hb : ∀ y ∈ Y, |b y| ≤ C)
    (q : Phys → ColumnIndex' n → ℝ)
    (hq : ∀ y ∈ Y, q y = A.indicator (fun p => T p + b y)) :
    let O := fun y => (spectatorMul' S n (fun p => J p * (q y p / F p))).restrictScalars ℝ
    AEStronglyMeasurable O ((volume : Measure Phys).restrict Y) ∧
      ∀ᵐ y ∂(volume : Measure Phys).restrict Y, ‖O y‖ ≤ D + C := by
  classical
  intro O
  let V := A.indicator (fun p => J p / F p)
  have hV : BddSymbol V := by
    refine BddSymbol.indicator (f := fun p => J p / F p) ⟨mJ.div mF, 1, fun p => ?_⟩ hA
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le (hF p))]
    exact (div_le_self (abs_nonneg _) (hF p)).trans (hJ p)
  let U := V * T
  have hU : BddSymbol U := hV.mul mT
  let u := (spectatorMul' S n U).restrictScalars ℝ
  let v := (spectatorMul' S n V).restrictScalars ℝ
  have affine (y : Phys) (hy : y ∈ Y) : O y = u + b y • v := by
    have eq : (fun p => J p * (q y p / F p)) = U + (fun p => b y * V p) := by
      rw [hq y hy]
      funext p
      by_cases hp : p ∈ A
      · simp only [U, V, Pi.add_apply, Pi.mul_apply, indicator_of_mem hp, div_eq_mul_inv]
        ring
      · simp [U, V, hp]
    change (spectatorMul' S n (fun p => J p * (q y p / F p))).restrictScalars ℝ = _
    rw [eq, spectatorMul'_add hU (hV.const_mul (b y)), spectatorMul'_smul hV]
    ext1 w
    change u w + (b y : ℂ) • v w = u w + b y • v w
    have hs : b y • v w = (b y : ℂ) • v w :=
      RCLike.real_smul_eq_coe_smul (K := ℂ) (b y) (v w)
    exact congrArg (fun z : ColumnSpace' S n => u w + z) hs.symm
  constructor
  · let B := Y.piecewise b (fun _ => (0 : ℝ))
    have mB : Measurable B := mb.measurable_piecewise continuousOn_const hY
    have hm : AEStronglyMeasurable (fun y => u + B y • v) ((volume : Measure Phys).restrict Y) :=
      aestronglyMeasurable_const.add (mB.aestronglyMeasurable.smul_const v)
    apply hm.congr
    filter_upwards [ae_restrict_mem hY] with y hy
    rw [affine y hy, show B y = b y by simp [B, Set.piecewise, hy]]
  · filter_upwards [ae_restrict_mem hY] with y hy
    have mq : Measurable (q y) := by
      rw [hq y hy]
      exact (mT.meas.add measurable_const).indicator hA
    change ‖(spectatorMul' S n (fun p => J p * (q y p / F p))).restrictScalars ℝ‖ ≤ _
    rw [ContinuousLinearMap.norm_restrictScalars]
    refine norm_spectatorMul'_le (mJ.mul (mq.div mF)) (add_nonneg hd hc) ?_
    intro p
    have hp0 := zero_lt_one.trans_le (hF p)
    change |J p * (q y p / F p)| ≤ D + C
    rw [abs_mul, abs_div, abs_of_pos hp0]
    refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hp0.le) (hJ p)).trans ?_
    rw [div_le_iff₀ hp0, hq y hy]
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp, mul_comm (D+C), mul_add]
      exact (abs_add_le _ _).trans (add_le_add (hT p hp)
        ((hb y hy).trans (le_mul_of_one_le_left hc (hF p))))
    · rw [indicator_of_notMem hp, abs_zero]
      exact mul_nonneg (add_nonneg hd hc) hp0.le

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q * l ^ 3 - 2

/-- The literal real restriction on the lower profile, with both the
pair and tag terms normalized by the Cartesian factorial. -/
theorem g2_top_lower_operator (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) {κ : Phys → ℝ} (hκ : GreenSmear (ρ/2) κ)
    (c R : Phys) (ζ : ℝ) {o δ t D s C : ℝ} (ho : 0 < o) (hρ : ρ ≤ t)
    (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * (δ / 2))
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖)
    (clear : t + ρ ≤ D) (inj : max t ρ < greenInjectivityRadius S)
    (d : ℕ) (ι : Fin (d+1) → Fin 3) (hc : 0 ≤ C)
    (hPair : ∀ y ∈ ball (0 : Phys) s, ContDiffAt ℝ (d+1 : ℕ)
      ((Λ.supercell l hl).lift g.value) (R - c + y))
    (mb : ContinuousOn (pairCoeffs (fun z => pairTaylorFn ((Λ.supercell l hl).lift g.value)
      (R - c + z)) (d+1) ι) (ball (0 : Phys) s))
    (hb : ∀ y ∈ ball (0 : Phys) s, |pairCoeffs (fun z => pairTaylorFn
      ((Λ.supercell l hl).lift g.value) (R - c + z)) (d+1) ι y| ≤ C) :
    let O := fun y => (E.g2TopFactor η c R (centreCharge M c) ζ (o+ρ) δ
      (g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ/2) x y) (d+1) ι)).restrictScalars ℝ
    AEStronglyMeasurable O ((volume : Measure Phys).restrict (ball 0 s)) ∧
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        ‖O y‖ ≤ g2LowerKernelL2 κ (ρ/2) d ι / (d+1).factorial + C / (d+1).factorial := by
  let Z := centreCharge M c
  let F := E.twoHoleFieldSymbol η c R Z ζ (o+ρ)
  let W := E.twoHoleWeightRep η hη c R Z ζ (o+ρ) 1 0
  have hm : Measurable F := by
    have hw : (fun p : ColumnIndex' ncol => W p.2.2.2) = F := by
      funext p
      change E.twoHoleWeightFn η c R Z ζ (o+ρ) 1 0 (fun i => (p.2.2.2 i).1) =
        E.twoHoleFieldFn η c R Z ζ (o+ρ) (fun i => (p.2.2.2 i).1)
      simp only [twoHoleWeightFn, Real.rpow_one, Real.rpow_zero, mul_one]
    rw [← hw]
    exact W.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hF (p : ColumnIndex' ncol) : 1 ≤ F p := E.one_le_twoHoleFieldFn η c R Z ζ (o+ρ) _
  let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) ncol
  let J := twoHoleSmooth (cellPoint S c) (cellPoint S R) ((8*δ)/(l:ℝ)) ncol
  let b := pairCoeffs (fun z => pairTaylorFn ((Λ.supercell l hl).lift g.value) (R-c+z)) (d+1) ι
  let q := fun y => g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ/2) x y) (d+1) ι
  have tag := E.g2_top_lower_tag_le hN g η hη hκ c R ζ ho hρ fit sep clear inj d ι
  have bp : ContinuousOn (fun y => b y / (d+1).factorial) (ball (0 : Phys) s) :=
    mb.div_const _
  have hbp (y) (hy : y ∈ ball (0 : Phys) s) : |b y / (d+1).factorial| ≤ C / (d+1).factorial := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d+1).factorial)]
    exact div_le_div_of_nonneg_right (hb y hy) (by positivity)
  have pos : 0 ≤ g2LowerKernelL2 κ (ρ/2) d ι / (d+1).factorial :=
    div_nonneg (Real.sqrt_nonneg _) (by positivity)
  exact lower_affine_operator S (A := A) (J := J) measurableSet_ball
    (measurableSet_twoHoleSupport _ _ _ _) (measurable_twoHoleSmooth _ _ _ _)
    (abs_twoHoleSmooth_le _ _ _ _) hm hF (E.g2_top_lower_tag_bdd η hη c (d+1) ι)
    pos (div_nonneg hc (by positivity : (0 : ℝ) ≤ (d+1).factorial)) tag bp hbp q
    (fun y hy => E.g2_top_lower_coeff_eq hN g η hη c R y (hη.radius_pos.trans_le hρ)
      fit sep clear inj (d+1) (Nat.succ_pos d) ι (hPair y hy))

end GroundCell
end ThermalCrystals.Ground

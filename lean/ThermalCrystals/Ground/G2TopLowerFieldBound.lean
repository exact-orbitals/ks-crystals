import ThermalCrystals.Ground.G2TopLowerSeparation
import ThermalCrystals.Ground.TheoremJTagMultCentre
import ThermalCrystals.Ground.TwoHoleLiftBase
import ThermalCrystals.Ground.TwoHoleTailWeights

/-! # One observation-field power for each positive-order tag coefficient -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport SpectatorSymbol

/-- This kernel cost depends only on the averaging smear and the Cartesian word. -/
def g2LowerKernelL2 (κ : Phys → ℝ) (a : ℝ) (d : ℕ) (ι : Fin (d+1) → Fin 3) : ℝ :=
  Real.sqrt (∫ z in closedBall (0 : Phys) a,
    |iteratedFDeriv ℝ d κ (-z) (Fin.init (unitVecs ι))| ^ 2)

private theorem lower_kernel_average {F : Phys → Phys} (hF : Continuous F)
    {κ : Phys → ℝ} {a : ℝ} (hκ : GreenSmear a κ) (c : Phys) {o C : ℝ}
    (hao : a ≤ o) (hC : 0 ≤ C) (budget : (∫ x in closedBall c o, ‖F x‖ ^ 2) ≤ C ^ 2)
    (d : ℕ) (ι : Fin (d+1) → Fin 3) :
    |∫ z in closedBall (0 : Phys) a,
      inner ℝ (F (c+z)) (unitVecs ι (Fin.last d)) *
        iteratedFDeriv ℝ d κ (-z) (Fin.init (unitVecs ι))| ≤
      C * g2LowerKernelL2 κ a d ι := by
  let v := unitVecs ι
  let f := fun x => inner ℝ (F x) (v (Fin.last d))
  let w := fun z : Phys => iteratedFDeriv ℝ d κ (-z) (Fin.init v)
  let e := MeasurableEquiv.addLeft c
  have he : MeasurePreserving e volume volume := measurePreserving_add_left volume c
  have sub : e '' closedBall (0 : Phys) a ⊆ closedBall c o := by
    rintro _ ⟨z,hz,rfl⟩
    change c + z ∈ closedBall c o
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hz).trans hao
  have hf : Continuous f := hF.inner continuous_const
  have hw : Continuous w :=
    ((ContinuousMultilinearMap.apply ℝ _ ℝ (Fin.init v)).continuous.comp
      (hκ.smooth.continuous_iteratedFDeriv (m := d) (by simp))).comp continuous_neg
  have hcs := g1_signed_field_average_holds volume e he _ _ sub f w
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
      ((hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)))
    ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2
      ((hw.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)))
  have hf2 : (∫ x in closedBall c o, |f x| ^ 2) ≤ C ^ 2 := by
    refine le_trans (integral_mono
      ((hf.abs.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c o))
      ((hF.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c o)) ?_) budget
    intro x
    have hv : ‖v (Fin.last d)‖ = 1 := by simp [v, unitVecs]
    have h := abs_real_inner_le_norm (F x) (v (Fin.last d))
    rw [hv, mul_one] at h
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact hcs.trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt hf2).trans_eq (Real.sqrt_sq hC)) (Real.sqrt_nonneg _))

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q * l ^ 3 - 2

/-- The first observation window of the actual field pays the entire
one-tag coefficient on the sharp support, uniformly in the cell. -/
theorem g2_top_lower_tag_le (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) {κ : Phys → ℝ} (hκ : GreenSmear (ρ/2) κ)
    (c R : Phys) (ζ : ℝ) {o δ t D : ℝ} (ho : 0 < o) (hρ : ρ ≤ t)
    (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * (δ / 2))
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖)
    (clear : t + ρ ≤ D) (inj : max t ρ < greenInjectivityRadius S)
    (d : ℕ) (ι : Fin (d+1) → Fin 3) (p : ColumnIndex' ncol)
    (hp : p ∈ twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) ncol) :
    |E.g2LowerTagCoeff η c (d+1) ι p| ≤
      E.twoHoleFieldSymbol η c R (centreCharge M c) ζ (o+ρ) p *
        (g2LowerKernelL2 κ (ρ/2) d ι / (d+1).factorial) := by
  let Z := centreCharge M c
  let F := fun x : Phys => twoHoleRestoredIonic M l hl E.cell.green η c Z x +
    neutralField S E.cell.green η (List.ofFn fun i => (-1, (p.2.2.2 i).1)) (greenProjection S x)
  let C := E.twoHoleFieldSymbol η c R Z ζ (o+ρ) p
  have hF : Continuous F :=
    (twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c _).continuous.add
      (twoHole_smearField_smooth S E.cell.green_eq η _).continuous
  have hC : 0 ≤ C := zero_le_one.trans
    (E.one_le_twoHoleFieldFn η c R Z ζ (o+ρ) (fun i => (p.2.2.2 i).1))
  have budget : (∫ x in closedBall c (o+ρ), ‖F x‖ ^ 2) ≤ C ^ 2 :=
    (E.fieldSymbol_patch_le η c R Z ζ (o+ρ) p (K₁ := C) le_rfl).1
  have ht := hη.radius_pos.trans_le hρ
  have hN' : M.q * l ^ 3 = ncol + 2 := (Nat.sub_add_cancel hN).symm
  have one : twoHoleSymbol (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) ncol p = 1 := by
    simp [twoHoleSymbol, hp]
  have tag := normingTaylorSymbol_eq_on_hole M l hl E.cell.green_eq g η hη hN' c R ht
    fit sep clear ((le_max_right t ρ).trans_lt inj) p one (Nat.succ_pos d) (unitVecs ι)
  have ker := norming_pointTaylor_field_integral M l hl E.cell.green_eq g η hη hκ
    (half_le_self hη.radius_pos.le) hN' c R ((half_lt_self hη.radius_pos).trans_le hρ)
    fit sep clear inj p one d (unitVecs ι)
  dsimp only at tag ker
  rw [twoHoleSiteCharge_greenProjection] at ker
  unfold g2LowerTagCoeff
  rw [tag, ker, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d+1).factorial),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (lower_kernel_average hF hκ c (by linarith [hη.radius_pos] : ρ/2 ≤ o+ρ) hC budget d ι)
    (by positivity)

end GroundCell
end ThermalCrystals.Ground

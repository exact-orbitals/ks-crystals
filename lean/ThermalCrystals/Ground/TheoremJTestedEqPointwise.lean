import ThermalCrystals.Ground.TheoremJTestedEqBounds
import ThermalCrystals.Ground.TheoremJTestedEqAdmissible
import ThermalCrystals.Ground.GenericTwoTagExteriorFormAction

/-! # The tested two-tag identity at one pair of tag displacements

Fix tag displacements `(x, y)` at which the strong graph and the regular form action hold.
Test the two tag kinetic columns with a mask-fixed form-domain vector `Θ`. Then

`⟪Θ, Kin₁ + Kin₂⟫ = (Z/‖x‖ + ζ/‖y‖) ⟪Θ, F⟫ − q_{(0,y)}[Θ, J₀ F] − ⟪Θ, B(x,y) F⟫`,

where `J₀` is the smooth mask that fixes `Θ` and `B(x, y)` is the first-tag increment
cut to the two-hole exterior. The constant `C_E` of the tested equation is zero here: the
strong graph has eigenvalue exactly the ground energy, which the regular potential
subtracts. -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private columnPair_integrable from ThermalCrystals.Ground.TwoHoleFormPolarization

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- The regular frozen form is conjugate symmetric. -/
theorem twoHoleRegularFormPair_conj {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (Z ζ : ℝ)
    (x y : Phys) (v w : ColumnSpace' (Λ.supercell l hl) n) :
    conj (Γ.twoHoleRegularFormPair hN g c R Z ζ x y v w) =
      Γ.twoHoleRegularFormPair hN g c R Z ζ x y w v := by
  unfold twoHoleRegularFormPair
  rw [map_add, twoHoleKineticPair_conj, ← integral_conj]
  congr 1
  congr 1
  funext p
  simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- **The potential pair at `(0, y)` is integrable** on two form-domain vectors, when the
second-tag increment is bounded on the support of the first. -/
theorem integrable_regularPotential_zero_pair {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (y : Phys)
    {δ : ℝ} (hδ : 0 < δ) {u w : ColumnSpace' (Λ.supercell l hl) n}
    (hu : TwoHoleFormDomain c R δ u) (hw : TwoHoleFormDomain c R δ w) {Bd : ℝ}
    (hB : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) n, u p ≠ 0 →
      |twoHoleOneTagIncrement M l hl g R y p.2.2.2| ≤ Bd) :
    Integrable (fun p => (Γ.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c)
        (twoHoleSiteCharge M l hl R) 0 y p.2.2.2 : ℂ) * (conj (u p) * w p))
      (columnMeasure' (Λ.supercell l hl) n) := by
  let μ := columnMeasure' (Λ.supercell l hl) n
  let P : Phys → Phys → SectorConfig n → ℝ := fun x y => Γ.twoHoleRegularPotential hN g c R
    (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y
  let uR : ColumnIndex' n → ℝ := fun p => twoHoleOneTagIncrement M l hl g R y p.2.2.2
  let s : ℝ := twoHoleSelectedPairIncrement g c R 0 y
  have hq : Measurable (fun p : ColumnIndex' n => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hsplit : ∀ p : ColumnIndex' n, P 0 y p.2.2.2 = P 0 0 p.2.2.2 + uR p + s := by
    intro p
    have h := Γ.twoHolePotentialIncrement_split hN g c R (0, y) p.2.2.2
    simp only [twoHolePotentialIncrement] at h
    rw [twoHoleOneTagIncrement_zero, zero_add] at h
    change P 0 y p.2.2.2 - P 0 0 p.2.2.2 = uR p + s at h
    linarith
  have hP0 : Measurable fun p : ColumnIndex' n => P 0 0 p.2.2.2 :=
    (Γ.measurable_regularPotential hN g c R _ _ 0 0).comp hq
  have hPy : Measurable fun p : ColumnIndex' n => P 0 y p.2.2.2 :=
    (Γ.measurable_regularPotential hN g c R _ _ 0 y).comp hq
  have huR : Measurable uR := by
    have e : uR = fun p => P 0 y p.2.2.2 - P 0 0 p.2.2.2 - s := by
      funext p; rw [hsplit p]; ring
    rw [e]
    exact (hPy.sub hP0).sub_const _
  obtain ⟨_, _, _, _, _, _, bounds⟩ := Γ.exterior_reference_column_bounds hN g c R hδ
  have hi0 : Integrable (fun p => (P 0 0 p.2.2.2 : ℂ) * (conj (u p) * w p)) μ :=
    columnPair_integrable (fun p => P 0 0 p.2.2.2) hP0 u w (bounds u hu).1 (bounds w hw).1
  have huw : Integrable (fun p => conj (u p) * w p) μ := by
    have h := L2.integrable_inner (𝕜 := ℂ) u w
    refine h.congr ?_
    filter_upwards with p
    simp only [RCLike.inner_apply]
    ring
  have hiR : Integrable (fun p => (uR p : ℂ) * (conj (u p) * w p)) μ := by
    refine (huw.norm.const_mul Bd).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable huR.aestronglyMeasurable).mul
        huw.aestronglyMeasurable) ?_
    filter_upwards [hB] with p hp
    by_cases h0 : u p = 0
    · simp [h0]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hp h0) (norm_nonneg _)
  refine ((hi0.add hiR).add (huw.const_mul (s : ℂ))).congr ?_
  filter_upwards with p
  simp only [Pi.add_apply]
  show _ = (P 0 y p.2.2.2 : ℂ) * (conj (u p) * w p)
  rw [hsplit p]
  push_cast
  ring

/-- Measurability of the first-tag increment in the spectator configuration. -/
theorem measurable_firstTagIncrement (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R x y : Phys) :
    Measurable (Γ.twoHoleFirstTagIncrement hN g c R x y) := by
  have hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
  have m (z : Phys × Phys) : Measurable (Γ.twoHolePotentialIncrement hN' g
      (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) z) :=
    (Γ.measurable_regularPotential hN' g _ _ _ _ z.1 z.2).sub
      (Γ.measurable_regularPotential hN' g _ _ _ _ 0 0)
  exact (m (x, y)).sub (m (0, y))

/-- **The tested identity at one pair of displacements.** -/
theorem tested_tagKinetic_eq (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Phys)
    {δJ δB : ℝ} (hδJ : 0 < δJ) (hδB : δB / (l : ℝ) ≤ δJ)
    {Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    (hΘ : TwoHoleFormDomain (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) δJ Θ)
    (hfix : twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) δJ Θ = Θ)
    (z : Phys × Phys)
    (hgraph : ∀ Z ζ : ℝ, Γ.twoHoleTagGraph hN (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) Z ζ z =
        -Γ.twoHoleRestGraph hN (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) Z ζ z)
    (haction : Γ.twoHoleRegularFormPair (n := M.q * l ^ 3 - 2) (by omega) g
        (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
        (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
        (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) z.1 z.2
        (Γ.twoHoleChartColumn hN c R z) Θ =
      inner ℂ (Γ.twoHoleRestGraph hN (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
        (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
        (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) z) Θ)
    (hFH1 : ∀ k a b, sectorMemH1 (Λ.supercell l hl) (twoHoleSlice (Γ.twoHoleChartColumn hN c R z) k a b))
    (hJF : TwoHoleFormDomain (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) δJ
      (twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) δJ (Γ.twoHoleChartColumn hN c R z)))
    {Bd Bd' : ℝ}
    (hBsup : ∀ q ∈ twoHoleExteriorSet (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) (δB / (l : ℝ)),
      |Γ.twoHoleFirstTagIncrement hN g c R z.1 z.2 q| ≤ Bd)
    (huR : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2), Θ p ≠ 0 →
      |twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) R) z.2 p.2.2.2| ≤ Bd') :
    let S := Λ.supercell l hl
    let xy := (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2)
    let J := twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R) δJ
    let F := Γ.twoHoleChartColumn hN c R z
    inner ℂ Θ (Γ.twoTagKinFirst hN xy + Γ.twoTagKinSecond hN xy) =
      (((twoHoleSiteCharge M l hl (cellPoint S c) / ‖z.1‖ +
          twoHoleSiteCharge M l hl (cellPoint S R) / ‖z.2‖ : ℝ)) : ℂ) * inner ℂ Θ F -
        Γ.twoHoleRegularFormPair (n := M.q * l ^ 3 - 2) (by omega) g (cellPoint S c) (cellPoint S R)
          (twoHoleSiteCharge M l hl (cellPoint S c)) (twoHoleSiteCharge M l hl (cellPoint S R))
          0 z.2 Θ (J F) -
        inner ℂ Θ (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F) := by
  intro S xy J F
  have hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
  let X := cellPoint S c
  let Y := cellPoint S R
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  let μ := columnMeasure' S (M.q * l ^ 3 - 2)
  let P : Phys → Phys → SectorConfig (M.q * l ^ 3 - 2) → ℝ := fun x y =>
    Γ.twoHoleRegularPotential hN' g X Y Z ζ x y
  let a : ℂ := ((Z / ‖z.1‖ : ℝ) : ℂ)
  let b : ℂ := ((ζ / ‖z.2‖ : ℝ) : ℂ)
  -- the strong graph, solved for the two tag kinetic columns
  have hkin : Γ.twoTagKinFirst hN xy + Γ.twoTagKinSecond hN xy =
      -Γ.twoHoleRestGraph hN X Y Z ζ z + (a • F + b • F) := by
    have hT : (Γ.twoTagKinFirst hN xy - a • F) + (Γ.twoTagKinSecond hN xy - b • F) =
        -Γ.twoHoleRestGraph hN X Y Z ζ z := hgraph Z ζ
    rw [← hT]
    abel
  -- the rest graph tested with `Θ` is the frozen form at `(x, y)` with `Θ` first
  have hrest : inner ℂ Θ (Γ.twoHoleRestGraph hN X Y Z ζ z) =
      Γ.twoHoleRegularFormPair hN' g X Y Z ζ z.1 z.2 Θ F := by
    rw [← inner_conj_symm, ← haction, Γ.twoHoleRegularFormPair_conj]
  -- the cut first-tag increment as a pointwise multiplier
  let fB : ColumnIndex' (M.q * l ^ 3 - 2) → ℝ :=
    (twoHoleSupport X Y (δB / (l : ℝ)) (M.q * l ^ 3 - 2)).indicator
      fun idx => Γ.twoHoleFirstTagIncrement hN g c R z.1 z.2 idx.2.2.2
  have hfBm : Measurable fB :=
    ((Γ.measurable_firstTagIncrement hN g c R z.1 z.2).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).indicator
      (measurableSet_twoHoleSupport X Y _ _)
  have hfBb : ∀ p, |fB p| ≤ max Bd 0 := by
    intro p
    by_cases hp : p ∈ twoHoleSupport X Y (δB / (l : ℝ)) (M.q * l ^ 3 - 2)
    · simp only [fB, Set.indicator_of_mem hp]
      exact (hBsup _ (mem_twoHoleExteriorSet_of_mem_twoHoleSupport hp)).trans (le_max_left _ _)
    · simp [fB, Set.indicator_of_notMem hp]
  have hBF : ⇑(Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F) =ᵐ[μ] fun p => (fB p : ℂ) * F p :=
    spectatorMul'_coe hfBm hfBb F
  -- the mask is one, and the cut is one, on the support of `Θ`
  have hJae := twoHoleSmoothMask_coe S (M.q * l ^ 3 - 2) X Y δJ F
  have hΘJ := twoHoleSmoothMask_coe S (M.q * l ^ 3 - 2) X Y δJ Θ
  rw [hfix] at hΘJ
  have hsupp := mem_twoHoleSupport_of_smoothMask_fixed hδJ hδB hfix
  -- pointwise split of the potential at `(x, y)`
  have hPsplit (q : SectorConfig (M.q * l ^ 3 - 2)) :
      P z.1 z.2 q = P 0 z.2 q + Γ.twoHoleFirstTagIncrement hN g c R z.1 z.2 q := by
    rw [Γ.twoHoleFirstTagIncrement_eq]
    simp only [twoHolePotentialIncrement]
    ring
  have hpoint : (fun p => (P z.1 z.2 p.2.2.2 : ℂ) * (conj (Θ p) * F p)) =ᵐ[μ]
      fun p => (P 0 z.2 p.2.2.2 : ℂ) * (conj (Θ p) * (J F) p) +
        conj (Θ p) * (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F) p := by
    filter_upwards [hJae, hΘJ, hsupp, hBF] with p hJp hΘp hsp hBp
    by_cases h0 : Θ p = 0
    · simp [h0]
    · have hm : (twoHoleSmooth X Y δJ (M.q * l ^ 3 - 2) p : ℂ) = 1 := by
        have : ((twoHoleSmooth X Y δJ (M.q * l ^ 3 - 2) p : ℂ) - 1) * Θ p = 0 := by
          rw [sub_mul, ← hΘp]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
      have hJp' : (J F) p = F p := by rw [hJp, hm, one_mul]
      have hfB : fB p = Γ.twoHoleFirstTagIncrement hN g c R z.1 z.2 p.2.2.2 := by
        exact Set.indicator_of_mem (hsp h0) _
      rw [hJp', hBp, hfB, hPsplit]
      push_cast
      ring
  -- integrability of both pieces
  have hBd' : ∀ᵐ p ∂μ, Θ p ≠ 0 → |twoHoleOneTagIncrement M l hl g Y z.2 p.2.2.2| ≤ Bd' := huR
  have hi1 : Integrable (fun p => (P 0 z.2 p.2.2.2 : ℂ) * (conj (Θ p) * (J F) p)) μ :=
    Γ.integrable_regularPotential_zero_pair hN' g X Y z.2 hδJ hΘ hJF hBd'
  have hi2 : Integrable (fun p => conj (Θ p) * (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F) p) μ := by
    have h := L2.integrable_inner (𝕜 := ℂ) Θ (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F)
    refine h.congr ?_
    filter_upwards with p
    simp only [RCLike.inner_apply]
    ring
  have hinnerB : inner ℂ Θ (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F) =
      ∫ p, conj (Θ p) * (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F) p ∂μ := by
    rw [L2.inner_def]
    congr 1
    funext p
    simp only [RCLike.inner_apply]
    ring
  -- the frozen form at `(x, y)` against `Θ` is the form at `(0, y)` against `J F` plus the cut `B`
  have hform : Γ.twoHoleRegularFormPair hN' g X Y Z ζ z.1 z.2 Θ F =
      Γ.twoHoleRegularFormPair hN' g X Y Z ζ 0 z.2 Θ (J F) +
        inner ℂ Θ (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F) := by
    have hkinJ : twoHoleKineticPair Θ (J F) = twoHoleKineticPair Θ F :=
      twoHoleKineticPair_smoothMask_of_fixed hΘ.memH1 hfix hFH1
    unfold twoHoleRegularFormPair
    change twoHoleKineticPair Θ F + ∫ p, (P z.1 z.2 p.2.2.2 : ℂ) * (conj (Θ p) * F p) ∂μ =
      twoHoleKineticPair Θ (J F) + (∫ p, (P 0 z.2 p.2.2.2 : ℂ) * (conj (Θ p) * (J F) p) ∂μ) +
        inner ℂ Θ (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F)
    rw [integral_congr_ae hpoint, integral_add hi1 hi2, hkinJ, hinnerB]
    ring
  change inner ℂ Θ (Γ.twoTagKinFirst hN xy + Γ.twoTagKinSecond hN xy) =
    (((Z / ‖z.1‖ + ζ / ‖z.2‖ : ℝ)) : ℂ) * inner ℂ Θ F -
      Γ.twoHoleRegularFormPair hN' g X Y Z ζ 0 z.2 Θ (J F) -
      inner ℂ Θ (Γ.twoHoleBMultiplier hN g c R δB z.1 z.2 F)
  rw [hkin, inner_add_right, inner_neg_right, hrest, hform, inner_add_right, inner_smul_right,
    inner_smul_right]
  simp only [a, b]
  push_cast
  ring

end GroundCell
end ThermalCrystals.Ground

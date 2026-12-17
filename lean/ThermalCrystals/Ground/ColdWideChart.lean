import ThermalCrystals.Ground.MixedChartJet
import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TheoremJTestsGlue
import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticFactor
import ThermalCrystals.Ground.ColdJetContraction
import ThermalCrystals.Ground.ColdPhysicalMask

/-! # Wide and tight observations of a measured chart

A chart at half width has one mask at δ. The wide reading needs two.
A field reading at a smaller observation radius is also a contraction.
All three operations preserve the mixed bound and the radial profile.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GateKinetic SpectatorSymbol GroundCell

private theorem maskChart {d p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {r s D : ℝ} {f g : PartialWaveSpace d × Phys → H}
    {V : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → H}
    (jet : TopZeroChartJet (d := d) p D r s f V)
    (A : H →L[ℝ] H) (hA : ‖A‖ ≤ 1) (act : ∀ z, A (f z) = g z) :
    TopZeroChartJet (d := d) p D r s g (fun w v z => A (V w v z)) := by
  obtain ⟨kin, cap, ⟨t, radial⟩, base⟩ := jet
  exact ⟨kin.map_clm A, (kin.normSq_map_le A hA).trans cap,
    ⟨fun z => A (t z), radial.mono fun z hz => congrArg (fun x => A x) hz⟩,
    base.mono fun z hz hx hy => (congrArg (fun x => A x) (hz hx hy)).trans (act z)⟩

/-- The ratio of the two field amplitudes contracts every masked observation.
It is independent of the mask, the physical variables and the jet orders. -/
theorem fieldRadiusContraction {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ : ℝ) {r t : ℝ} (ht : r ≤ t) :
    let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
    let W := fun o => E.twoHoleWeightW1Mul η c R Z ζ o .field
    ∃ T : K →L[ℝ] K, ‖T‖ ≤ 1 ∧ ∀ (δ : ℝ) (v : K),
      T (E.twoHolePhysicalSmoothMask c R δ (W t v)) =
        E.twoHolePhysicalSmoothMask c R δ (W r v) := by
  intro K W
  let S := Λ.supercell l hl
  let F := fun o => E.twoHoleWeightRep η hη c R Z ζ o 1 0
  have eval (o : ℝ) (q : SectorConfig (M.q*l^3-2)) :
      F o q = E.twoHoleFieldFn η c R Z ζ o (fun i => (q i).1) := by
    change E.twoHoleWeightFn η c R Z ζ o 1 0 (fun i => (q i).1) = _
    rw [twoHoleWeightFn, Real.rpow_one, Real.rpow_zero, mul_one]
  have pos (o : ℝ) (q : SectorConfig (M.q*l^3-2)) : 0 < F o q := by
    rw [eval]
    exact zero_lt_one.trans_le (E.one_le_twoHoleFieldFn η c R Z ζ o _)
  let A : GateKinetic.Rep (M.q*l^3-2) := ⟨fun q => F r q / F t q,
    (F r).continuous.div (F t).continuous (fun q => (pos t q).ne')⟩
  have bound : ‖twoHoleColumnMult S A‖ ≤ 1 := by
    apply norm_twoHoleColumnMult_le_one (Λ := Λ) (hl := hl) (a := A)
    intro q
    change |F r q / F t q| ≤ 1
    rw [abs_of_pos (div_pos (pos r q) (pos t q)), div_le_one (pos t q), eval, eval]
    exact E.twoHoleFieldSymbol_mono η hη c R Z ζ ht (0, 0, 0, q)
  have product : A * F t = F r := by
    ext q
    exact div_mul_cancel₀ _ (pos t q).ne'
  refine ⟨(twoHoleColumnMult S A).restrictScalars ℝ, ?_, ?_⟩
  · rw [ContinuousLinearMap.norm_restrictScalars]
    exact bound
  · intro δ v
    let j := twoHoleMaskRep (M := M) (hl := hl) c R δ
    dsimp only [W, twoHoleWeightW1Mul]
    rw [E.twoHolePhysicalSmoothMask_eq_columnMult, E.twoHoleWeightMul_eq_columnMult η hη,
      E.twoHoleWeightMul_eq_columnMult η hη]
    change twoHoleColumnMult S A (twoHoleColumnMult S j (twoHoleColumnMult S (F t) v)) =
      twoHoleColumnMult S j (twoHoleColumnMult S (F r) v)
    have eq : A * (j * F t) = j * F r := by rw [mul_left_comm, product]
    have h := congrArg (fun g => twoHoleColumnMult S g v) eq
    simpa only [twoHoleColumnMult_mul, ContinuousLinearMap.comp_apply] using h

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "H" => ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
variable {d p : ℕ}
local notation "Sheet" =>
  List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → H

/-- Add the second δ mask for the seed reader. The mask at twice the
width absorbs both copies and gives the tight chart on those same rows. -/
theorem wideChart (E : GroundCell M l hl) (μ : NeutralSmear) {ρ : ℝ}
    (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ t : ℝ) {δ r s D : ℝ}
    (hδ : 0 < δ) (wt : TwoHoleWeightW1)
    (f : PartialWaveSpace d × Phys → H) {V : Sheet}
    (raw : TopZeroChartJet (d := d) p D r s (fun z =>
      E.twoHolePhysicalSmoothMask c R δ (E.twoHoleWeightW1Mul μ c R Z ζ t wt (f z))) V) :
    let J := E.twoHolePhysicalSmoothMask c R δ
    let T := E.twoHolePhysicalSmoothMask c R (2*δ)
    let B := E.twoHoleWeightW1Mul μ c R Z ζ t wt
    let u := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (f z)
    let W := fun w v z => J (V w v z)
    TopZeroChartJet (d := d) p D r s (fun z => J (B (J (u z)))) W ∧
    TopZeroChartJet (d := d) p D r s (fun z => T (B (f z))) (fun w v z => T (W w v z)) := by
  intro J T B u W
  have read := physicalMaskRead E c R hδ B
    (E.twoHoleWeightW1Mul_comm_mask μ hμ c R Z ζ t δ wt)
  have wide : TopZeroChartJet (d := d) p D r s (fun z => J (B (J (u z)))) W :=
    maskChart raw (J.restrictScalars ℝ) (physicalMask_norm_le E c R δ)
      (fun z => (read (f z)).1.symm)
  exact ⟨wide, maskChart wide (T.restrictScalars ℝ) (physicalMask_norm_le E c R (2*δ))
    (fun z => (read (f z)).2)⟩

/-- The other three weights have zero field exponent. The same radius
change therefore acts by the identity on their measured columns. -/
theorem weightRadiusContraction (E : GroundCell M l hl) (μ : NeutralSmear) {ρ : ℝ}
    (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ : ℝ) {r t : ℝ} (ht : r ≤ t)
    (wt : TwoHoleWeightW1) :
    let W := fun o => E.twoHoleWeightW1Mul μ c R Z ζ o wt
    ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧ ∀ (δ : ℝ) (v : H),
      T (E.twoHolePhysicalSmoothMask c R δ (W t v)) =
        E.twoHolePhysicalSmoothMask c R δ (W r v) := by
  by_cases hf : wt = .field
  · subst wt
    exact fieldRadiusContraction E μ hμ c R Z ζ ht
  have hp : wt.exponents.1 = 0 := by
    cases wt with
    | field => exact (hf rfl).elim
    | _ => rfl
  intro W
  refine ⟨ContinuousLinearMap.id ℝ H, ContinuousLinearMap.norm_id_le, ?_⟩
  intro δ v
  simp only [ContinuousLinearMap.id_apply, W, twoHoleWeightW1Mul, twoHoleWeightMul,
    hp, Real.rpow_zero]

/-- An offset may decrease with the same smear. Choose the new wide
rows after fixing that offset. Neither the bound nor the chart shrinks. -/
theorem wideWeightChart (E : GroundCell M l hl) (μ : NeutralSmear) {ρ : ℝ}
    (hμ : GreenSmear ρ μ.profile) (c R : Phys) (Z ζ : ℝ) {δ r s D o a : ℝ}
    (hδ : 0 < δ) (ha : a ≤ o) (wt : TwoHoleWeightW1)
    (f : PartialWaveSpace d × Phys → H) {V : Sheet}
    (raw : TopZeroChartJet (d := d) p D r s (fun z =>
      E.twoHolePhysicalSmoothMask c R δ
        (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) wt (f z))) V) :
    let J := E.twoHolePhysicalSmoothMask c R δ
    let T := E.twoHolePhysicalSmoothMask c R (2*δ)
    let B := E.twoHoleWeightW1Mul μ c R Z ζ (a+ρ) wt
    let u := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (f z)
    ∃ W, TopZeroChartJet (d := d) p D r s (fun z => J (B (J (u z)))) W ∧
      TopZeroChartJet (d := d) p D r s (fun z => T (B (f z))) (fun w v z => T (W w v z)) := by
  intro J T B u
  obtain ⟨P, hP, act⟩ := weightRadiusContraction E μ hμ c R Z ζ
    (show a+ρ ≤ o+ρ from add_le_add ha le_rfl) wt
  have smaller : TopZeroChartJet (d := d) p D r s (fun z => J (B (f z)))
      (fun w v z => P (V w v z)) :=
    maskChart raw P hP (fun z => act δ (f z))
  exact ⟨fun w v z => J (P (V w v z)), wideChart E μ hμ c R Z ζ (a+ρ) hδ wt f smaller⟩

end ThermalCrystals.Ground.ColdGain

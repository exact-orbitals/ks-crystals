import ThermalCrystals.SharedWardTaggedObservable
import ThermalCrystals.BoundaryReadout

/-! The folded diagonal of an unbounded primitive nuclear test on the full
canonical Gibbs ensemble. The coefficient contains the physical primitive
volume and the nuclear potential specified for that primitive cell. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

/-- All occupied states and tags contribute to a single folded observable,
with the inverse supercell index outside the sum. -/
theorem GibbsCell.canonical_folded_observable (B : GibbsCell M β l hl) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {h : Cell → X}
    (hm : AEStronglyMeasurable h μcell) (hi : Integrable h B.primitiveMeasure) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (canonicalGibbs B.levels t •
      ∑ i : Fin N, ∫ x, ‖B.ψ t x‖^2 • h (l • (x i).1) ∂fermionConfigMeasure (L.supercell l hl) N))
      (∫ y, h y ∂B.primitiveMeasure) := by
  let μ := fermionConfigMeasure (L.supercell l hl) N
  let one (t : ℕ) := ENNReal.ofReal (canonicalGibbs B.levels t) •
      μ.withDensity (fun x => ENNReal.ofReal (‖B.ψ t x‖^2))
  have occ i : HasSum (fun t => canonicalGibbs B.levels t •
      ∫ x, ‖B.ψ t x‖^2 • h (l • (x i).1) ∂μ) (∫ x, h (l • (x i).1) ∂B.configurationLaw) := by
    have H := hasSum_integral_measure (μ:=one) (B.folded_tag_integrable hm hi i)
    apply H.congr_fun
    intro t
    have m : AEMeasurable (fun x => ENNReal.ofReal (‖B.ψ t x‖^2)) μ :=
      ((Lp.aestronglyMeasurable (B.ψ t)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [show one t = _ from rfl,integral_smul_measure,ENNReal.toReal_ofReal (canonicalGibbs_pos _ _).le,
      integral_withDensity_eq_integral_toReal_smul₀ m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [B.folded_observable_integral hm hi]
  simpa only [Finset.smul_sum] using
    (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => occ i).const_smul ((l:ℝ)^3)⁻¹

/-- A physical nuclear test is allowed at the poles. No representative
of the Green function or primitive density is sampled at a fixed point. -/
theorem GibbsCell.canonical_nuclear_product_mode (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (n : Fin 3 → ℤ) :
    let s := fun (i : Fin N) (x : SectorConfig N) => l • (x i).1
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (canonicalGibbs B.levels t •
      ∑ i : Fin N, ∫ x, ‖B.ψ t x‖^2 •
        (UnitAddTorus.mFourier (-n) (s i x) * (V (s i x):ℂ)) ∂fermionConfigMeasure (L.supercell l hl) N))
      ((L.vol:ℂ)*coeff (fun y => ((V y*B.primitiveDensity y:ℝ):ℂ)) n) := by
  intro s
  let h (y : Cell) := UnitAddTorus.mFourier (-n) y * (V y:ℂ)
  have hi : Integrable h μcell := (hV.integrable (by norm_num)).ofReal.bdd_mul
    (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
    (.of_forall fun x => (norm_mFourier_apply _ x).le)
  have hip : Integrable h B.primitiveMeasure :=
    (hi.smul_measure (c:=ENNReal.ofReal L.vol) ENNReal.ofReal_ne_top).of_measure_le_smul
      ENNReal.ofReal_ne_top (B.primitiveMeasure_le_of_ceiling cap)
  have eqn := B.canonical_folded_observable hi.1 hip
  convert eqn using 1
  rw [B.primitiveDensity_represents,
    integral_withDensity_eq_integral_toReal_smul₀ B.measurable_primitiveDensity.ennreal_ofReal.aemeasurable
      (.of_forall fun _ => ENNReal.ofReal_lt_top),cellMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (vol_pos L).le,Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [h,Complex.ofReal_mul,Complex.real_smul,ENNReal.toReal_ofReal (show 0 ≤ B.primitiveDensity y from ENNReal.toReal_nonneg)]
  ring

end ThermalCrystals.PhysicalBoundary

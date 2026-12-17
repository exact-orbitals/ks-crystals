import ThermalCrystals.GibbsPrimitiveDensity
import ThermalCrystals.ElectronicKernelSampling

/-! Unbounded spatial probes of the original canonical state. A ceiling on
the folded physical density puts every folded L² multiplier, in particular
the bare nuclear potential, in the domain of multiplication on every occupied
many-body column. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

theorem tag_fold_qmp (i : Fin N) :
    QuasiMeasurePreserving (fun x : SectorConfig N => l • (x i).1)
      (fermionConfigMeasure (L.supercell l hl) N) μcell := by
  let S := L.supercell l hl
  have one : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  exact (cellFold_preserving l hl).quasiMeasurePreserving.comp
    ((one.mono_right Measure.smul_absolutelyContinuous).comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => spaceSpinMeasure S) i))

theorem GibbsCell.primitiveMeasure_le_of_ceiling (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) :
    B.primitiveMeasure ≤ ENNReal.ofReal U • cellMeasure L := by
  rw [B.primitiveDensity_represents,← withDensity_const]
  have hc : ∀ᵐ x ∂cellMeasure L, B.primitiveDensity x ≤ U := Measure.smul_absolutelyContinuous.ae_le cap
  exact withDensity_mono (hc.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

theorem GibbsCell.folded_tag_integrable (B : GibbsCell M β l hl) {X : Type*} [NormedAddCommGroup X]
    {h : Cell → X} (hm : AEStronglyMeasurable h μcell) (hi : Integrable h B.primitiveMeasure) (i : Fin N) :
    Integrable (fun x : SectorConfig N => h (l • (x i).1)) B.configurationLaw := by
  let f (i : Fin N) (x : SectorConfig N) := l • (x i).1
  have hs : Integrable h (∑ i : Fin N, B.configurationLaw.map (f i)) :=
    (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < ((l:ℝ)^3)⁻¹))
      ENNReal.ofReal_ne_top).mp hi
  have q := (tag_fold_qmp (hl:=hl) i).mono_left B.configurationLaw_ac
  exact (integrable_map_measure (hm.mono_ac q.absolutelyContinuous) q.aemeasurable).mp
    (integrable_finsetSum_measure.mp hs i (Finset.mem_univ i))

/-- The folded expectation formula also applies to unbounded L¹ observables
of the physical primitive measure, with arbitrary a.e. representatives. -/
theorem GibbsCell.folded_observable_integral (B : GibbsCell M β l hl) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {h : Cell → X}
    (hm : AEStronglyMeasurable h μcell) (hi : Integrable h B.primitiveMeasure) :
    (∫ y, h y ∂B.primitiveMeasure) = ((l:ℝ)^3)⁻¹ •
      ∑ i : Fin N, ∫ x, h (l • (x i).1) ∂B.configurationLaw := by
  have q (i : Fin N) := (tag_fold_qmp (hl:=hl) i).mono_left B.configurationLaw_ac
  have hi' i := (integrable_map_measure (hm.mono_ac (q i).absolutelyContinuous) (q i).aemeasurable).mpr
    (B.folded_tag_integrable hm hi i)
  rw [GibbsCell.primitiveMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_finsetSum_measure (fun i _ => hi' i)]
  exact congrArg (((l:ℝ)^3)⁻¹ • ·) (Finset.sum_congr rfl fun i _ =>
    integral_map (q i).aemeasurable (hm.mono_ac (q i).absolutelyContinuous))

/-- Each positive-weight canonical eigenstate admits multiplication by an
actual L² spatial potential of its folded tag. -/
theorem GibbsCell.folded_complex_multiplier_column (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {W : Cell → ℂ} (hW : MemLp W 2 μcell)
    (t : ℕ) (i : Fin N) : MemLp
      (fun x : SectorConfig N => W (l • (x i).1)*B.ψ t x) 2
        (fermionConfigMeasure (L.supercell l hl) N) := by
  let μ := fermionConfigMeasure (L.supercell l hl) N
  let φ := B.ψ t
  let s (x : SectorConfig N) := l • (x i).1
  let h (y : Cell) := ‖W y‖^2
  have iw : Integrable h μcell := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have ip : Integrable h B.primitiveMeasure :=
    (iw.smul_measure (c:=ENNReal.ofReal L.vol) ENNReal.ofReal_ne_top).of_measure_le_smul
      ENNReal.ofReal_ne_top (B.primitiveMeasure_le_of_ceiling cap)
  have tagged := B.folded_tag_integrable iw.1 ip i
  let p := ENNReal.ofReal (canonicalGibbs B.levels t)
  let D x := ENNReal.ofReal (‖φ x‖^2)
  have occ : Integrable (fun x => h (s x)) (p • μ.withDensity D) :=
    tagged.mono_measure (Measure.le_sum (fun j : ℕ => ENNReal.ofReal (canonicalGibbs B.levels j) •
      μ.withDensity (fun x => ENNReal.ofReal (‖B.ψ j x‖^2))) t)
  have pure := (integrable_smul_measure (by exact ENNReal.ofReal_ne_zero_iff.mpr (canonicalGibbs_pos _ t) : p ≠ 0)
    ENNReal.ofReal_ne_top).mp occ
  have hm : AEMeasurable D μ := ((Lp.aestronglyMeasurable φ).norm.pow 2).aemeasurable.ennreal_ofReal
  have prod := (integrable_withDensity_iff_integrable_smul₀' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp pure
  have w : AEStronglyMeasurable (fun x => W (s x)) μ :=
    hW.aestronglyMeasurable.comp_quasiMeasurePreserving (tag_fold_qmp (hl:=hl) i)
  apply (memLp_two_iff_integrable_sq_norm (w.mul
    (Lp.aestronglyMeasurable φ))).mpr
  exact prod.congr (.of_forall fun x => by
    change (D x).toReal * h (s x) = ‖W (s x)*φ x‖^2
    simp only [D,ENNReal.toReal_ofReal (sq_nonneg _),h,norm_mul,mul_pow]
    rw [mul_comm])

end ThermalCrystals.PhysicalBoundary

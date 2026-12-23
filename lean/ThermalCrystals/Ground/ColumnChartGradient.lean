module

public import ThermalCrystals.Ground.ColumnGraph
public import ThermalCrystals.Ground.ColumnChartKernel

/-!
# The weak gradient of the column in a chart

If the column of a ground state is multiplied by a smooth cutoff `χ` in the position of the tag,
then the result is a function on `ℝ³` with values in the column space. It is square-integrable with
its weak gradient `(∇χ) F + χ ∇F` (`GroundCell.column_chart_weakGradient`), and Hardy's inequality
holds for it (`GroundCell.column_chart_hardy`). -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate

namespace ThermalCrystals.Ground

open Interacting
open ForceBalance

namespace ColumnChart

theorem chartTag_zero_tagJoin {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    (z : ForceBalance.TagFibre n × Phys) :
    ForceBalance.chartTag S 0 z = fun i =>
      tagJoin hN ((S.lift id z.2, z.1.1), z.1.2) (Fin.cast hN.symm i) := by
  subst N
  simp [chartTag, tagJoin, placeTag, MeasurableEquiv.arrowCongr', Equiv.arrowCongr',
    Equiv.arrowCongr, MeasurableEquiv.piFinSuccAbove_symm_apply]

private theorem chart_tagJoin_H1 {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    (b : Fin 3 → ℝ) (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (L : ℂ →L[ℝ] ℝ)
    (v : SpaceSpinL2 S N) (hv : sectorMemH1 S v) :
    ∀ᵐ z ∂ForceBalance.tagFibreMeasure S n, RealAnalysis.H1.IsH1Gradient
      (fun y => χ y * L (v (tagJoin hN ((S.lift id y, z.1), z.2))))
      (fun y => WithLp.toLp 2 (fun j => gradient χ y j *
        L (v (tagJoin hN ((S.lift id y, z.1), z.2))) + χ y *
        L (hardySectorGradient S v (tagIndex hN) j
          (tagJoin hN ((S.lift id y, z.1), z.2))))) := by
  subst N
  simpa only [chartTag_zero_tagJoin, tagIndex, Fin.cast_refl, id_eq] using
    chart_column_H1 S b 0 χ smooth compact inside L v hv

/-- For an `H¹` vector `v`, on almost every configuration `z` of the tag spin and the
spectators, the chart-localized slice `y ↦ χ y · v(tag at y)` and the components of its
product-rule gradient are square integrable, and the gradient is its weak gradient against real
tests. -/
theorem entry_H1 {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    (b : Fin 3 → ℝ) (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b)
    (v : SpaceSpinL2 S N) (hv : sectorMemH1 S v) :
    ∀ᵐ z ∂ForceBalance.tagFibreMeasure S n,
      MemLp (fun y => (χ y : ℂ) * v (tagJoin hN ((S.lift id y, z.1), z.2))) 2 volume ∧
      (∀ a, MemLp (fun y => (gradient χ y a : ℂ) * v (tagJoin hN ((S.lift id y, z.1), z.2)) +
          (χ y : ℂ) * hardySectorGradient S v (tagIndex hN) a
            (tagJoin hN ((S.lift id y, z.1), z.2))) 2 volume) ∧
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Phys,
        ∫ y, (fderiv ℝ φ y w : ℂ) * ((χ y : ℂ) * v (tagJoin hN ((S.lift id y, z.1), z.2))) =
          -∫ y, (φ y : ℂ) * ∑ a, (w a : ℂ) *
            ((gradient χ y a : ℂ) * v (tagJoin hN ((S.lift id y, z.1), z.2)) +
              (χ y : ℂ) * hardySectorGradient S v (tagIndex hN) a
                (tagJoin hN ((S.lift id y, z.1), z.2))) := by
  filter_upwards [chart_tagJoin_H1 hN b χ smooth compact inside Complex.reCLM v hv,
    chart_tagJoin_H1 hN b χ smooth compact inside Complex.imCLM v hv] with z hre him
  let T : Phys → SectorConfig N := fun y => tagJoin hN ((S.lift id y, z.1), z.2)
  let u : Phys → ℂ := fun y => (χ y : ℂ) * v (T y)
  let d : Fin 3 → Phys → ℂ := fun a y =>
    (gradient χ y a : ℂ) * v (T y) + (χ y : ℂ) * hardySectorGradient S v (tagIndex hN) a (T y)
  have hre' : RealAnalysis.H1.IsH1Gradient (fun y => (u y).re)
      (fun y => WithLp.toLp 2 (fun a => (d a y).re)) := by
    have hfun : (fun y => (u y).re) = (fun y => χ y * (v (T y)).re) := by
      funext y
      simp [u]
    have hgrad : (fun y => WithLp.toLp 2 (fun a => (d a y).re)) =
        (fun y => WithLp.toLp 2 (fun a => gradient χ y a * (v (T y)).re + χ y *
          (hardySectorGradient S v (tagIndex hN) a (T y)).re)) := by
      funext y
      congr 1
      funext a
      simp [d]
    rw [hfun, hgrad]
    exact hre
  have him' : RealAnalysis.H1.IsH1Gradient (fun y => (u y).im)
      (fun y => WithLp.toLp 2 (fun a => (d a y).im)) := by
    have hfun : (fun y => (u y).im) = (fun y => χ y * (v (T y)).im) := by
      funext y
      simp [u]
    have hgrad : (fun y => WithLp.toLp 2 (fun a => (d a y).im)) =
        (fun y => WithLp.toLp 2 (fun a => gradient χ y a * (v (T y)).im + χ y *
          (hardySectorGradient S v (tagIndex hN) a (T y)).im)) := by
      funext y
      congr 1
      funext a
      simp [d]
    rw [hfun, hgrad]
    exact him
  refine ⟨memLp_re_im_iff.mp ⟨hre'.1, him'.1⟩,
    fun a => memLp_re_im_iff.mp ⟨hre'.2.1.eval_piLp a, him'.2.1.eval_piLp a⟩, ?_⟩
  intro φ hφ hcs w
  exact complex_weak_of_re_im hre' him' φ hφ hcs w

/-- The weak identity of `entry_H1` for a multiple of `v`. -/
theorem weighted_entry {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    (b : Fin 3 → ℝ) (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (c : ℂ)
    (v : SpaceSpinL2 S N) (hv : sectorMemH1 S v) :
    ∀ᵐ z ∂ForceBalance.tagFibreMeasure S n, ∀ φ : Phys → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Phys,
      ∫ y, (fderiv ℝ φ y w : ℂ) * (χ y * (c * v (tagJoin hN ((S.lift id y, z.1), z.2)))) =
        -∫ y, (φ y : ℂ) * ∑ a, (w a : ℂ) *
          (gradient χ y a * (c * v (tagJoin hN ((S.lift id y, z.1), z.2))) + χ y *
            (c * hardySectorGradient S v (tagIndex hN) a
              (tagJoin hN ((S.lift id y, z.1), z.2)))) := by
  filter_upwards [entry_H1 hN b χ smooth compact inside v hv] with z hbase
  intro φ hφ hcs w
  let T : Phys → SectorConfig N := fun y => tagJoin hN ((S.lift id y, z.1), z.2)
  let u : Phys → ℂ := fun y => χ y * v (T y)
  let d : Fin 3 → Phys → ℂ := fun a y =>
    gradient χ y a * v (T y) + χ y * hardySectorGradient S v (tagIndex hN) a (T y)
  have base : (∫ y, (fderiv ℝ φ y w : ℂ) * u y) =
      -∫ y, (φ y : ℂ) * ∑ a, (w a : ℂ) * d a y := by
    exact hbase.2.2 φ hφ hcs w
  calc
    (∫ y, (fderiv ℝ φ y w : ℂ) * (χ y *
        (c * v (tagJoin hN ((S.lift id y, z.1), z.2))))) = c * ∫ y, (fderiv ℝ φ y w : ℂ) * u y := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by simp only [u, T]; ring
    _ = c * (-∫ y, (φ y : ℂ) * ∑ a, (w a : ℂ) * d a y) :=
      congrArg (fun z : ℂ => c * z) base
    _ = -∫ y, (φ y : ℂ) * ∑ a, (w a : ℂ) *
        (gradient χ y a * (c * v (tagJoin hN ((S.lift id y, z.1), z.2))) + χ y *
          (c * hardySectorGradient S v (tagIndex hN) a
            (tagJoin hN ((S.lift id y, z.1), z.2)))) := by
      rw [mul_neg, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only [d, T]
        rw [show c * ((φ y : ℂ) * ∑ a, (w a : ℂ) *
          (gradient χ y a * v (T y) + χ y * hardySectorGradient S v (tagIndex hN) a (T y))) =
          (φ y : ℂ) * (c * ∑ a, (w a : ℂ) *
            (gradient χ y a * v (T y) + χ y * hardySectorGradient S v (tagIndex hN) a (T y))) by
              ring, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        ring

end ColumnChart

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The column times the cutoff is square-integrable on `ℝ³`. -/
theorem column_chart_memLp (E : GroundCell M l hl) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b) :
    MemLp (fun y => χ y • (Λ.supercell l hl).lift E.column y) 2 volume :=
  ColumnChart.cutoff_memLp (Λ.supercell l hl) b E.column_memLp χ smooth compact inside

private theorem column_chart_entry (E : GroundCell M l hl) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b) (k : ℕ) :
    ∀ᵐ z ∂ForceBalance.tagFibreMeasure (Λ.supercell l hl) (spectators M l), ∀ φ : Phys → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Phys,
      ∫ y, (fderiv ℝ φ y w : ℂ) * (χ y *
        E.columnFun ((Λ.supercell l hl).lift id y) (k, z)) =
        -∫ y, (φ y : ℂ) * ∑ a, (w a : ℂ) *
          (gradient χ y a * E.columnFun ((Λ.supercell l hl).lift id y) (k, z) + χ y *
            E.levelColumnFun (fun k => hardySectorGradient (Λ.supercell l hl) (E.cell.ψ k)
              (tagIndex (particles_succ M hl)) a) ((Λ.supercell l hl).lift id y) (k, z)) := by
  exact ColumnChart.weighted_entry (particles_succ M hl) b χ smooth compact inside
    (Real.sqrt (E.weight k * (M.q * l ^ 3 : ℕ)) : ℂ) (E.cell.ψ k) (E.cell.graph k).memH1

/-- Every component of the product-rule gradient is square integrable. -/
theorem column_chartGradient_memLp (E : GroundCell M l hl) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b) (a : Fin 3) :
    MemLp (fun y => gradient χ y a • (Λ.supercell l hl).lift E.column y +
      χ y • (Λ.supercell l hl).lift (E.columnGrad a) y) 2 volume := by
  let S := Λ.supercell l hl
  obtain ⟨hs,hc,hi⟩ := ColumnChart.gradient_cutoff S b χ smooth compact inside a
  exact (ColumnChart.cutoff_memLp S b E.column_memLp (fun y => gradient χ y a) hs hc hi).add
    (ColumnChart.cutoff_memLp S b (E.columnGrad_memLp a) χ smooth compact inside)

private theorem levelColumnFun_joint_memLp (E : GroundCell M l hl)
    (h : ℕ → SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)) :
    MemLp (uncurry (E.levelColumnFun h)) 2
      ((cellMeasure (Λ.supercell l hl)).prod (columnMeasure (Λ.supercell l hl) (spectators M l))) := by
  apply (memLp_two_iff_lintegral (E.levelColumnFun_stronglyMeasurable h).aestronglyMeasurable).2
  exact E.levelColumnFun_lintegral_lt_top h

/-- **The weak gradient of the column times a cutoff.** -/
theorem column_chart_weakGradient (E : GroundCell M l hl) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b) :
    HasHilbertWeakGradient (fun y => χ y • (Λ.supercell l hl).lift E.column y)
      (fun a y => gradient χ y a • (Λ.supercell l hl).lift E.column y +
        χ y • (Λ.supercell l hl).lift (E.columnGrad a) y) := by
  let S := Λ.supercell l hl
  let g := fun (a : Fin 3) (k : ℕ) =>
    hardySectorGradient S (E.cell.ψ k) (tagIndex (particles_succ M hl)) a
  refine ColumnChart.weakGradient_of_entries (ν := columnMeasure S (spectators M l))
    S b χ smooth compact inside (E.levelColumnFun E.cell.ψ) (fun a => E.levelColumnFun (g a))
    (E.levelColumnFun_stronglyMeasurable E.cell.ψ) (fun a => E.levelColumnFun_stronglyMeasurable (g a))
    (levelColumnFun_joint_memLp E E.cell.ψ) (fun a => levelColumnFun_joint_memLp E (g a)) ?_
  apply ae_columnMeasure
  intro k
  exact column_chart_entry E b χ smooth compact inside k

/-- **Hardy's inequality for the column times a cutoff.** -/
theorem column_chart_hardy (E : GroundCell M l hl) (R : Phys) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b) :
    ∫⁻ y, ENNReal.ofReal (‖χ y • (Λ.supercell l hl).lift E.column y‖ ^ 2 / ‖y - R‖ ^ 2) ≤
      4 * ∫⁻ y, ∑ a, ‖gradient χ y a • (Λ.supercell l hl).lift E.column y +
        χ y • (Λ.supercell l hl).lift (E.columnGrad a) y‖ₑ ^ 2 :=
  hardy_hilbert R (E.column_chart_memLp b χ smooth compact inside)
    (E.column_chartGradient_memLp b χ smooth compact inside)
    (E.column_chart_weakGradient b χ smooth compact inside)

end GroundCell
end ThermalCrystals.Ground

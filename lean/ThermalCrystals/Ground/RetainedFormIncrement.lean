module

public import ThermalCrystals.Ground.RetainedLowerSource
public import ThermalCrystals.Ground.ExteriorFormDisplacement

/-! # The equation of a mode with its form at the second nucleus

In the equation of a mode, tested with a vector of the chart, the form with the second tag at `y` is
the form with the second tag at the nucleus, plus the increment of the potential of the second tag
and of the pair interaction. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport GroundCell
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

/-- The pairing of a column with a test vector, weighted by the potential of the second tag at `y`
minus its value at the nucleus. -/
def secondTagTerm (n : ℕ) (τ : TestIndex) (y : Phys) (v : U.Column (P.index n)) : ℂ :=
  let θ := (P.space n).evaluation (P.test n τ)
  ∫ p, (U.tagPotential (P.green n) true p y : ℂ) * (conj (θ p) * v p)
    ∂twoTagColumnMeasure (U.cell (P.index n)) _

/-- The form with the second tag at `y` is the inner product of the form space, the term of the
second tag, and the increment of the pair interaction minus the shift. -/
theorem form_increment (n : ℕ) (τ : TestIndex) (y : Phys) (hy : y ∈ ball (0 : Phys) P.r)
    (w : (P.space n).Carrier) :
    let S := U.cell (P.index n)
    let E := U.seq.ensemble (P.index n)
    let θ := (P.space n).evaluation (P.test n τ)
    let v := (P.space n).evaluation w
    E.twoHoleRegularFormPair (Nat.sub_add_cancel (U.two (P.index n))).symm
      (P.green n) (reducePosition S c) (reducePosition S U.nucleus)
      (centreCharge M c) (centreCharge M U.nucleus) 0 y θ v =
      inner ℂ (P.test n τ) w + P.secondTagTerm n τ y v +
        ((twoHoleSelectedPairIncrement (P.green n) (reducePosition S c)
          (reducePosition S U.nucleus) 0 y : ℂ) - (P.shift : ℂ)) * inner ℂ θ v := by
  intro S E θ v
  let j := P.index n
  let l := U.seq.size j
  let hl := U.seq.size_pos j
  let hN := (Nat.sub_add_cancel (U.two j)).symm
  have hδ : 0 < P.width / (l:ℝ) := div_pos P.width_pos (by exact_mod_cast (show 0 < l from hl))
  have hB : ∀ᵐ p ∂twoTagColumnMeasure S (U.spectatorCount j), θ p ≠ 0 →
      |twoHoleOneTagIncrement M l hl (P.green n) (reducePosition S U.nucleus) y p.2.2.2| ≤ P.C := by
    filter_upwards [P.test_mem_chartSet n τ] with p hp hn
    have h := P.potential_le n p (hp hn) true 0 (Nat.zero_le _) y hy
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    exact h
  have split := E.regularPair_zero_split hN (P.green n) (reducePosition S c) (reducePosition S U.nucleus)
    y hδ ((P.space n).mem_domain_iff θ |>.mpr ⟨P.test n τ,rfl⟩)
      ((P.space n).mem_domain_iff v |>.mpr ⟨w,rfl⟩) hB
  have rep := (P.space n).represents (P.test n τ) w
  change inner ℂ (P.test n τ) w =
    E.twoHoleShiftedFormPair hN (P.green n) (reducePosition S c) (reducePosition S U.nucleus)
      P.shift 0 0 θ v at rep
  rw [twoHoleShiftedFormPair] at rep
  rw [← twoHoleSiteCharge_reducePosition M l hl c,← twoHoleSiteCharge_reducePosition M l hl U.nucleus,
    split,rep]
  simp only [secondTagTerm, tagPotential, ↓reduceIte]
  ring

private theorem ungauge {K : Type*} [NormedAddCommGroup K] [Module ℂ K] [NormedSpace ℝ K]
    [IsScalarTower ℝ ℂ K] (T : K →L[ℝ] K) (v : K) {s t : ℝ} (h : t * s = 1) :
    T v = (t : ℂ) • T (s • v) := by
  rw [map_smul,← algebraMap_smul ℂ s (T v),smul_smul]
  change T v = ((t : ℂ) * (s : ℂ)) • T v
  rw [← Complex.ofReal_mul,h,Complex.ofReal_one,one_smul]

set_option maxHeartbeats 1100000 in
/-- The equation of a mode in one cell, tested on the chart, in terms of the two pairings that
converge on a subsequence and of the increments of the two tag potentials. -/
theorem chart_equation_split (n d : ℕ) (hd : d ≤ U.q) (a : Fin (2*d+1)) (τ : TestIndex)
    (φ : MixedSobolev.PartialWaveSpace d × Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 P.r ×ˢ ball 0 P.r) :
    let E := U.seq.ensemble (P.index n)
    let S := U.cell (P.index n)
    let θ := (P.space n).evaluation (P.test n τ)
    let Z := centreCharge M c
    let ζ := centreCharge M U.nucleus
    let A := fun z : MixedSobolev.PartialWaveSpace d × Phys =>
      E.twoHoleHarmonicCoeff (U.two (P.index n)) c U.nucleus d a ‖z.1‖ z.2
    ∫ z, (-(1 / 2 : ℝ) * (coordinateLaplacian (fun X => φ (X,z.2)) z.1 +
          coordinateLaplacian (fun y => φ (z.1,y)) z.2) -
        (Z / ‖z.1‖ + ζ / ‖z.2‖) * φ z) • inner ℂ θ (A z) =
    ∫ z, φ z • (Real.exp (-twoHoleKappa Z d * ‖z.1‖ - ζ * ‖z.2‖) •
      (inner ℂ θ (E.twoHoleLiftedSource (U.two (P.index n)) (P.green n)
        c U.nucleus Z ζ P.width d a z) -
      (inner ℂ (P.test n τ) (P.toModeChart.formValue n d a z) +
        P.secondTagTerm n τ z.2 (P.toModeChart.modeValue n d a z) +
        ((twoHoleSelectedPairIncrement (P.green n) (reducePosition S c)
          (reducePosition S U.nucleus) 0 z.2 : ℂ) - (P.shift : ℂ)) *
          inner ℂ θ (P.toModeChart.modeValue n d a z)))) := by
  intro E S θ Z ζ A
  have le : d ≤ U.q + 2 := by omega
  refine (P.chart_equation n d le a (P.test n τ) (P.test_mask n τ) φ hφ hc hs).trans ?_
  refine integral_congr_ae ?_
  have J := P.jets n d le a
  obtain ⟨_,_,embed⟩ := mixed_pointValue (2*d+3) 3 (d+4) 2 (by omega) (by decide)
  filter_upwards [(embed _ _ J.mode_jet).2.1,J.mode_eq] with z hz he
  by_cases h : φ z = 0
  · simp only [h,zero_smul]
  obtain ⟨hx,hy⟩ := hs (subset_tsupport φ (show z ∈ Function.support φ from h))
  let T := symbolMult S (P.mask n)
  let t := Real.exp (-twoHoleKappa Z d * ‖z.1‖ - ζ * ‖z.2‖)
  have gauge : T (A z) =
      (t : ℂ) • (P.space n).evaluation (P.toModeChart.formValue n d a z) := by
    rw [P.form_evaluation n d le a z]
    have mode : P.toModeChart.modeValue n d a z =
        T (Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) • A z) :=
      hz.trans (he hx hy)
    have exp : t * Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) = 1 := by
      dsimp only [t]
      rw [← Real.exp_add,show -twoHoleKappa Z d * ‖z.1‖ - ζ * ‖z.2‖ +
        (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) = 0 by ring,Real.exp_zero]
    rw [mode]
    exact ungauge T (A z) exp
  have split := P.form_increment n τ z.2 hy (P.toModeChart.formValue n d a z)
  simp only [P.form_evaluation n d le a z] at split
  rw [gauge,E.regularFormPair_smul_right,P.form_evaluation n d le a z,split]
  simp only [Complex.real_smul,mul_sub,t,Z,ζ,θ,E,S]

end ThermalCrystals.Ground.RetainedSequence.RetainedChart

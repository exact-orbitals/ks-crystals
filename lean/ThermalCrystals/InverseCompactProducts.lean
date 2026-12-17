import ThermalCrystals.Passage
import ThermalCrystals.PhysicalH1Embedding
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Compact families of potential-form tests

On the unit Haar cell the
Rellich subsequence converges in measure. A higher finite moment gives uniform
integrability at every strictly lower exponent, so the *same* subsequence
converges in the required strong topology. The Fourier energy and its radius
are independent of the Bloch parameter.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace ThermalCrystals.Passage

/-- The Fourier energy used in the cell Rellich theorem. -/
def fourierEnergy (f : Cell → ℂ) : ℝ :=
  ∑' n, (1 + ∑ i, (n i : ℝ) ^ 2) * ‖coeff f n‖ ^ 2

/-- The same Fourier-energy ball viewed as classes in a specified Lebesgue space. -/
def fourierBall (q : ℝ≥0∞) (C : ℝ) : Set (Lp ℂ q μcell) :=
  {f | MemH1 (f : Cell → ℂ) ∧ fourierEnergy f ≤ C}

theorem unifIntegrable_of_higher_moment {q s : ℝ≥0∞} (hq : 1 ≤ q)
    (hqs : q < s) (hs : s ≠ ∞) (f : ℕ → Cell → ℂ)
    (hm : ∀ n, AEStronglyMeasurable (f n) μcell)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hb : ∀ n, eLpNorm (f n) s μcell ≤ B) :
    UnifIntegrable f q μcell := by
  let a := 1 / q.toReal - 1 / s.toReal
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have ha : 0 < a := sub_pos.mpr <| one_div_lt_one_div_of_lt
    (ENNReal.toReal_pos hq'.ne' (hqs.trans_le le_top).ne)
    ((ENNReal.toReal_lt_toReal (hqs.trans_le le_top).ne hs).mpr hqs)
  rw [unifIntegrable_iff_tendsto]
  have hlim : Tendsto (fun ε : ℝ≥0∞ ↦ B * ε ^ a) (𝓝 0) (𝓝 0) := by
    have he : Tendsto (fun ε : ℝ≥0∞ ↦ ε ^ a) (𝓝 0) (𝓝 0) := by
      simpa [ENNReal.zero_rpow_of_pos ha] using
        ((ENNReal.continuous_rpow_const (y := a)).continuousAt (x := 0)).tendsto
    simpa using ENNReal.Tendsto.const_mul he (.inr hB)
  apply tendsto_nhds_bot_mono hlim
  refine Eventually.of_forall fun ε ↦ ?_
  simp only [iSup_le_iff]
  intro n t _ ht
  calc
    eLpNorm (f n) q (μcell.restrict t)
        ≤ eLpNorm (f n) s (μcell.restrict t) * (μcell t) ^ a := by
          simpa only [Measure.restrict_apply_univ, a] using
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μcell.restrict t) hqs.le
              (hm n).restrict
    _ ≤ B * ε ^ a := mul_le_mul'
      ((eLpNorm_restrict_le _ _ _ _).trans (hb n)) (ENNReal.rpow_le_rpow ht ha.le)

/-- Compactness in a stronger topology than L², with an arbitrary finite moment above it. -/
theorem isCompact_fourierBall_of_higher_moment {q s : ℝ≥0∞} [hq : Fact (1 ≤ q)]
    (hqs : q < s) (hs : s ≠ ∞) (C : ℝ)
    (hbound : ∃ B : ℝ≥0, ∀ f : Cell → ℂ, MemH1 f → fourierEnergy f ≤ C →
      eLpNorm f s μcell ≤ B) : IsCompact (fourierBall q C) := by
  obtain ⟨B, hB⟩ := hbound
  apply IsSeqCompact.isCompact
  intro u hu
  obtain ⟨φ,hφ,g,hg,hCg,hconv⟩ := rellich (fun n θ ↦ u n θ) C
    (fun n ↦ (hu n).1) (fun n ↦ (hu n).2)
  have hgS : MemLp g s μcell := (hB g hg hCg).trans_lt ENNReal.coe_lt_top
  have hgQ := hgS.mono_exponent hqs.le
  let G := hgQ.toLp g
  have heq : (G : Cell → ℂ) =ᵐ[μcell] g := hgQ.coeFn_toLp
  have hcoeff (n) := coeff_congr_ae heq n
  have hGM : MemH1 (G : Cell → ℂ) :=
    ⟨hg.1.ae_eq heq.symm, by simpa only [hcoeff] using hg.2⟩
  refine ⟨G, ⟨hGM, by simpa only [fourierEnergy,hcoeff] using hCg⟩, φ,hφ, ?_⟩
  have hui := unifIntegrable_of_higher_moment hq.out hqs hs
    (fun n θ ↦ u (φ n) θ) (fun n ↦ (Lp.memLp _).aestronglyMeasurable) ENNReal.coe_ne_top
    (fun n ↦ hB _ (hu (φ n)).1 (hu (φ n)).2)
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hconv
  have hstrong := tendsto_Lp_finite_of_tendstoInMeasure hq.out (hqs.trans_le le_top).ne
    (fun n ↦ (Lp.memLp (u (φ n))).aestronglyMeasurable) hgQ hui hmeas
  rw [tendsto_iff_edist_tendsto_0]
  refine hstrong.congr fun n ↦ ?_
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [heq] with θ hθ
  simp only [Pi.sub_apply, Function.comp_apply, hθ]

/-- The actual conjugate-product classes entering the potential form. -/
def formProducts (q t : ℝ≥0∞) [ENNReal.HolderTriple q q t] [Fact (1 ≤ q)] [Fact (1 ≤ t)]
    (C : ℝ) : Set (Lp ℂ t μcell) :=
  (fun z : Lp ℂ q μcell × Lp ℂ q μcell ↦
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).holderL
      μcell q q t z.1 z.2) '' (fourierBall q C ×ˢ fourierBall q C)

theorem isCompact_formProducts_of_ball (q t : ℝ≥0∞) [ENNReal.HolderTriple q q t]
    [Fact (1 ≤ q)] [Fact (1 ≤ t)] (C : ℝ) (h : IsCompact (fourierBall q C)) :
    IsCompact (formProducts q t C) :=
  (h.prod h).image (((ContinuousLinearMap.mul ℝ ℂ).comp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)).holderL μcell q q t).continuous₂

private instance : Fact (1 ≤ (3 / 2 : ℝ≥0∞)) :=
  ⟨by apply (ENNReal.toReal_le_toReal (by simp) (by finiteness)).mp; norm_num [ENNReal.toReal_div]⟩

private instance : ENNReal.HolderTriple 3 3 (3 / 2) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by rw [ENNReal.inv_ne_top]; exact (zero_lt_one.trans_le (Fact.out : 1 ≤ (3 / 2 : ℝ≥0∞))).ne')).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_div]

end ThermalCrystals.Passage

import ThermalCrystals.Ground.DensityMeasureLimit
import ThermalCrystals.Ground.Occupation
import ThermalCrystals.KatoLp
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# The zero-temperature crystal assembly

All density and potential classes below use the same primitive torus.
Using Haar probability for the potential classes only rescales the physical cell
measure by a positive constant. Physical densities integrate to q against cell volume.

The sequence data and the nuclear and interstitial estimates are explicit inputs.
The analytic positive-H² ground inverse, its Coulomb remainder, Kato gauge
uniqueness and the endpoint Green-function bounds are also parameters.
GroundOccupation imposes the zero-temperature spectral filling rule.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

noncomputable section
namespace ThermalCrystals.Ground

/-- Distribution-function definition of weak per-cell L³. -/
def WeakCellL3 (f : Cell → ℝ) : Prop :=
  AEStronglyMeasurable f μcell ∧
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℝ, 0 < t →
      (ENNReal.ofReal t)^3 * μcell {x | t ≤ ‖f x‖} ≤ C

theorem weakCellL3_of_memLp {f : Cell → ℝ} (hf : MemLp f 3 μcell) : WeakCellL3 f := by
  refine ⟨hf.aestronglyMeasurable, eLpNorm f 3 μcell ^ 3,
    ENNReal.pow_lt_top (by simpa using hf.eLpNorm_lt_top), ?_⟩
  intro t _
  have markov := mul_meas_ge_le_pow_eLpNorm' μcell (p := 3) (f := f)
    (by norm_num) (by simp) (ENNReal.ofReal t)
  have markov' : (ENNReal.ofReal t)^3 * μcell {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} ≤
      eLpNorm f 3 μcell ^ 3 := by simpa using markov
  have hset : {x | t ≤ ‖f x‖} ⊆ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := by
    intro x hx
    change ENNReal.ofReal t ≤ ‖f x‖ₑ
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  exact (mul_le_mul_of_nonneg_left (measure_mono hset) bot_le).trans markov'

theorem WeakCellL3.sub {f g : Cell → ℝ} (hf : WeakCellL3 f) (hg : WeakCellL3 g) :
    WeakCellL3 (fun x => f x - g x) := by
  obtain ⟨hmf, Cf, hf₀, hf⟩ := hf
  obtain ⟨hmg, Cg, hg₀, hg⟩ := hg
  refine ⟨hmf.sub hmg, 8 * (Cf + Cg), ENNReal.mul_lt_top (by simp)
    (ENNReal.add_lt_top.mpr ⟨hf₀, hg₀⟩), ?_⟩
  intro t ht
  have hs : {x | t ≤ ‖f x - g x‖} ⊆
      {x | t / 2 ≤ ‖f x‖} ∪ {x | t / 2 ≤ ‖g x‖} := by
    intro x hx
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn
    have htri := norm_sub_le (f x) (g x)
    change t ≤ ‖f x - g x‖ at hx
    linarith [hn.1, hn.2]
  have ht' : 0 < t/2 := by positivity
  have hscale : ENNReal.ofReal t = 2 * ENNReal.ofReal (t / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hscale, mul_pow, show (2 : ℝ≥0∞)^3 = 8 by norm_num, mul_assoc]
  have hweighted : (ENNReal.ofReal (t/2))^3 * μcell {x | t ≤ ‖f x - g x‖} ≤ Cf + Cg := by
    calc
      _ ≤ (ENNReal.ofReal (t/2))^3 *
          (μcell {x | t/2 ≤ ‖f x‖} + μcell {x | t/2 ≤ ‖g x‖}) := by
        gcongr
        exact (measure_mono hs).trans (measure_union_le _ _)
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (hf _ ht') (hg _ ht')
  gcongr

/-- Carry the two floors to the specified physical measure limit. An eventual
interstitial floor on each compact set supplies the pointwise premise via singletons. -/
theorem ground_limit_positive (A : Lattice) (q : ℝ) (ν : Measure Cell) [IsFiniteMeasure ν]
    (u : ℕ → Cell → ℝ)
    (hu_cont : ∀ j, Continuous (u j))
    (hu_nonneg : ∀ j x, 0 ≤ u j x)
    (hu_mass : ∀ j, A.vol * (∫ x, u j x ∂μcell) = q)
    (hu_h2 : ∃ C : ℝ, ∀ j, eLpNorm (u j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian A (u j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C)
    (hweak : ∀ f : C(Cell, ℝ),
      Tendsto (fun j => A.vol * (∫ x, f x * u j x ∂μcell)) atTop (𝓝 (∫ x, f x ∂ν)))
    (sites : Set Cell)
    (hnuc : ∃ a > (0 : ℝ), ∀ᶠ j in atTop, ∀ x ∈ sites, a ≤ u j x)
    (hint : ∀ x ∉ sites, ∃ b > (0 : ℝ), ∀ᶠ j in atTop, b ≤ u j x) :
    ∃ n : Cell → ℝ,
      Continuous n ∧ InW2p A 2 n ∧ A.vol * (∫ x, n x ∂μcell) = q ∧
      (∀ f : C(Cell, ℝ), A.vol * (∫ x, f x * n x ∂μcell) = ∫ x, f x ∂ν) ∧
      TendstoUniformly u n atTop ∧ ∃ c > (0 : ℝ), ∀ x, c ≤ n x := by
  obtain ⟨n, hcont, hh2, _, hmass, htest, hunif⟩ :=
    ground_limit_mass_h2_floor A q ν u hu_cont hu_nonneg hu_mass hu_h2 hweak 0
      (Eventually.of_forall hu_nonneg)
  obtain ⟨a, ha, hsites⟩ := hnuc
  have hn : ∀ x, 0 < n x := by
    intro x
    by_cases hx : x ∈ sites
    · exact ha.trans_le (ge_of_tendsto (hunif.tendsto_at x) (hsites.mono fun j hj => hj x hx))
    · obtain ⟨b, hb, hfloor⟩ := hint x hx
      exact hb.trans_le (ge_of_tendsto (hunif.tendsto_at x) hfloor)
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨n, hcont, hh2, hmass, htest, hunif, n x, hn x, fun y => isMinOn_iff.mp hx y (Set.mem_univ y)⟩

/-- A Coulomb remainder on this ground witness yields the weak endpoint. The
strong endpoint is excluded for all representatives by the stated gauge theorem. -/
theorem GroundOccupation.weakCellL3_and_no_strong {A : Lattice} {q μ : ℝ}
    {V v n : Cell → ℝ} (G : GroundOccupation A v μ q)
    (hdensity : G.density =ᵐ[μcell] n) (hkato : Kato A v)
    (hVweak : WeakCellL3 V) (hVstrong : ¬ MemLp V 3 μcell)
    (hrem : MemLp (fun x => v x + V x) 3 μcell)
    (hgauge : ∀ {w μ'}, (W : GroundOccupation A w μ' q) →
      Kato A v → Kato A w → W.density =ᵐ[μcell] G.density →
      ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c) :
    WeakCellL3 v ∧
      ¬ ∃ (w : Cell → ℝ) (μ' : ℝ) (W : GroundOccupation A w μ' q),
        MemLp w 3 μcell ∧ W.density =ᵐ[μcell] n := by
  constructor
  · simpa only [add_sub_cancel_right] using (weakCellL3_of_memLp hrem).sub hVweak
  · rintro ⟨w, μ', W, hw, hmatch⟩
    have h3 : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
    have hwK : Kato A w := kato_of_memLp A (s := 3) (by norm_num) (h3 ▸ hw)
    obtain ⟨c, hc⟩ := hgauge W hkato hwK (hmatch.trans hdensity.symm)
    have hsub : MemLp (fun x => w x - c) 3 μcell := hw.sub (memLp_const c)
    have hv : MemLp v 3 μcell := (memLp_congr_ae (hc.mono fun x hx => by
      change w x = v x + c at hx
      rw [hx, add_sub_cancel_right])).mp hsub
    apply hVstrong
    convert hrem.sub hv using 1
    ext x
    simp [Pi.sub_apply, add_sub_cancel_left]

end ThermalCrystals.Ground

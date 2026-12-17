import ThermalCrystals.Ground.GaugeGlue
import ThermalCrystals.Ground.GaugeFibre
import ThermalCrystals.Ground.GroundEnergy
import ThermalCrystals.Uniqueness.Heat
import ThermalCrystals.Uniqueness.KatoLocal
import ThermalCrystals.KatoLp

/-!
# Target-local ground gauge uniqueness

Let `n` be a continuous, strictly positive density, `G` a zero-temperature occupation of
an `L²` potential `v` with density `n`, and `W` a zero-temperature occupation of a Kato
potential `w` at the same filling with density `n`. Then `w - v` is almost everywhere
constant.

Proof: `ground_block_forcing` gives the block structure of `w` on the occupation of `v`
in almost every fibre; `fibre_matrix_identity` turns it into a finite matrix identity for
`w - v` on the occupied orbitals; `eigen_coeff_uniform` makes those orbitals continuous
with one bound over the zone. At every point some good fibre has an occupied orbital that
does not vanish there, because the zone integral of the fibre densities is the positive
continuous `n` (dominated convergence on shrinking balls). `local_const_of_matrix` and
`ae_const_of_local` finish on the connected cell.

The form comparison uses a zone form bound for the competing potential and finite
sublevels at both chemical levels. The original Kato wrapper obtains these ingredients
from `Inputs.KatoFormBound`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

noncomputable section
namespace ThermalCrystals.Ground

open Uniqueness

theorem finite_le_of_summable_exp {ε : ℕ → ℝ}
    (h : Summable fun i => Real.exp (-(1 * ε i))) (μ : ℝ) : {i | ε i ≤ μ}.Finite := by
  have hev : ∀ᶠ i in cofinite, Real.exp (-(1 * ε i)) < Real.exp (-μ) :=
    (tendsto_order.1 h.tendsto_cofinite_zero).2 _ (Real.exp_pos _)
  refine (Filter.eventually_cofinite.mp hev).subset ?_
  intro i hi
  simp only [Set.mem_ofPred_eq, not_lt] at hi ⊢
  exact Real.exp_le_exp.mpr (by linarith)

theorem zoneFormBound_one (L : Lattice) : ZoneFormBound L fun _ => (1 : ℝ) := by
  refine ⟨aestronglyMeasurable_const, 1, zero_le_one, fun κ _ f hf => ⟨?_, ?_⟩⟩
  · simpa using (hf.1.integrable_norm_rpow (by norm_num) (by norm_num) : _)
  · have hk : 0 ≤ (kinForm L κ f f).re := (hasSum_kinetic_norm_sq L κ hf).nonneg fun n =>
      mul_nonneg (kin_nonneg L κ n) (sq_nonneg _)
    simp only [abs_one, one_mul]
    linarith

/-- Target-local uniqueness from the competitor form bound and finite Fermi sublevels. -/
theorem target_local_gauge_of_form_bounds (L : Lattice)
    {v w n : Cell → ℝ} {μ μ' q : ℝ}
    (G : GroundOccupation L v μ q) (W : GroundOccupation L w μ' q)
    (hv : MemLp v 2 μcell) (hwi : Integrable w μcell)
    (zw : ZoneFormBound L w)
    (finiteV : ∀ κ ∈ BZ, ∀ E : Eigenbasis L v κ, {i | E.ε i ≤ μ}.Finite)
    (finiteW : ∀ κ ∈ BZ, ∀ F : Eigenbasis L w κ, {j | F.ε j ≤ μ'}.Finite)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (hG : G.density =ᵐ[μcell] n) (hW : W.density =ᵐ[μcell] n) :
    ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c := by
  have zv := zoneFormBound_of_memLp_two L hv
  have hforce := G.ground_block_forcing W zv zw (hW.trans hG.symm)
  obtain ⟨Mr, hMr⟩ := eigen_coeff_uniform L hv μ
  have hvi : Integrable v μcell := hv.integrable one_le_two
  let rep : (Fin 3 → ℝ) → ℕ → Cell → ℂ := fun κ i => fourierRep ((G.matrix κ).φ i)
  -- the properties of a good fibre
  let Good : (Fin 3 → ℝ) → Finset ℕ → Prop := fun κ O =>
    (∀ i, i ∈ O ↔ 0 < (G.matrix κ).n i) ∧
    (∀ i ∈ O, Summable (fun m => ‖coeff ((G.matrix κ).φ i) m‖) ∧
      (∑' m, ‖coeff ((G.matrix κ).φ i) m‖) ≤ Mr) ∧
    ∀ x₀, (∃ i ∈ O, rep κ i x₀ ≠ 0) → ∃ U : Set Cell, IsOpen U ∧ x₀ ∈ U ∧
      ∃ c : ℝ, ∀ᵐ y ∂μcell.restrict U, w y - v y = c
  have hfib : ∀ᵐ κ ∂zoneMeasure, ∃ O, Good κ O := by
    filter_upwards [zone_ae_mem_BZ, hforce] with κ hκ ⟨E, hE, hrule, F, _, _, hfor⟩
    have hOfin : {i | 0 < (G.matrix κ).n i}.Finite := by
      refine (finiteV κ hκ E).subset ?_
      intro i hi
      by_contra hlt
      have := (hrule i).2 (lt_of_not_ge hlt)
      simp only [Set.mem_ofPred_eq] at hi
      linarith
    have hJfin := finiteW κ hκ F
    let O := hOfin.toFinset
    have hO : ∀ i, i ∈ O ↔ 0 < (G.matrix κ).n i := fun i => hOfin.mem_toFinset
    obtain ⟨M, hM⟩ := fibre_matrix_identity E F (G.matrix κ).n hvi hwi
      (fun i => zw.formDom (E.eigen i).1.1) O hJfin.toFinset hO (fun j => hJfin.mem_toFinset)
      (G.matrix κ).occ_nonneg hfor
    have hreg : ∀ i ∈ O, Summable (fun m => ‖coeff (E.φ i) m‖) ∧
        (∑' m, ‖coeff (E.φ i) m‖) ≤ Mr := by
      intro i hi
      have hnorm : (∫ x, ‖E.φ i x‖ ^ 2 ∂μcell) = 1 := by
        have := (G.matrix κ).norm_sq_integral i
        rwa [hE] at this
      have hε : E.ε i ≤ μ := le_of_not_gt fun h => by
        have := (hrule i).2 h
        have := (hO i).mp hi
        linarith
      exact hMr κ hκ (E.φ i) (E.ε i) (E.eigen i) hnorm hε
    refine ⟨O, hO, fun i hi => by rw [hE]; exact hreg i hi, ?_⟩
    rintro x₀ ⟨i₀, hi₀, hx₀⟩
    let ψ : O → Cell → ℂ := fun l => fourierRep (E.φ l)
    have hψ : ∀ l : O, Continuous (ψ l) := fun l => fourierRep_continuous (hreg l l.2).1
    have hae : ∀ l ∈ O, E.φ l =ᵐ[μcell] fourierRep (E.φ l) :=
      fun l hl => ae_eq_fourierRep (E.memL2 l) (hreg l hl).1
    have heq : ∀ i : O, ∀ᵐ x ∂μcell, ((w x - v x : ℝ) : ℂ) * ψ i x =
        ∑ l, (Matrix.of fun (a b : O) => M a b) i l * ψ l x := by
      intro i
      have hall : ∀ᵐ x ∂μcell, ∀ l ∈ O, E.φ l x = fourierRep (E.φ l) x :=
        (Filter.eventually_all_finset O).mpr hae
      filter_upwards [hM i i.2, hall] with x hx hx'
      simp only [ψ, Matrix.of_apply]
      rw [← hx' i i.2, hx, Finset.sum_coe_sort O (fun l => M i l * fourierRep (E.φ l) x)]
      exact Finset.sum_congr rfl fun l hl => by rw [hx' l hl]
    have hx₀' : ψ ⟨i₀, hi₀⟩ x₀ ≠ 0 := by
      simpa only [ψ, rep, hE] using hx₀
    exact local_const_of_matrix ψ hψ _ (fun x => w x - v x) heq hx₀'
  -- every point is seen by some good fibre
  have hcover : ∀ x₀ : Cell, ∃ κ O, Good κ O ∧ ∃ i ∈ O, rep κ i x₀ ≠ 0 := by
    intro x₀
    by_contra hcon
    push Not at hcon
    obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hn.continuousOn
    have hcmin : 0 < n xm := hpos xm
    have hle : ∀ x, n xm ≤ n x := fun x => isMinOn_iff.mp hxm x (mem_univ x)
    have hint_cont {f : Cell → ℝ} (hf : Continuous f) (s : Set Cell) : IntegrableOn f s μcell :=
      (integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)).integrableOn
    let B : ℕ → Set Cell := fun k => Metric.ball x₀ (1 / ((k : ℝ) + 1))
    have hBm : ∀ k, MeasurableSet (B k) := fun k => Metric.isOpen_ball.measurableSet
    have hBpos : ∀ k, 0 < μcell (B k) := fun k =>
      Metric.isOpen_ball.measure_pos μcell ⟨x₀, Metric.mem_ball_self (by positivity)⟩
    have hBr : ∀ k, 0 < (μcell (B k)).toReal := fun k =>
      ENNReal.toReal_pos (hBpos k).ne' (measure_ne_top _ _)
    let Fk : ℕ → (Fin 3 → ℝ) → ℝ := fun k κ =>
      ((μcell (B k)).toReal)⁻¹ * ∫ x in B k, (G.matrix κ).density x ∂μcell
    have hI' : Integrable (fun p : (Fin 3 → ℝ) × Cell => (G.matrix p.1).density p.2)
        (zoneMeasure.prod μcell) := by
      simpa only [one_mul] using G.weight_integrable (zoneFormBound_one L)
    have hIB : ∀ k, Integrable (fun p : (Fin 3 → ℝ) × Cell => (G.matrix p.1).density p.2)
        (zoneMeasure.prod (μcell.restrict (B k))) := by
      intro k
      rw [← Measure.restrict_univ (μ := zoneMeasure), Measure.prod_restrict]
      exact hI'.restrict
    have hmeas : ∀ k, AEStronglyMeasurable (Fk k) zoneMeasure := fun k =>
      ((hIB k).aestronglyMeasurable.integral_prod_right').const_mul _
    -- the fibre densities of good fibres
    have hfacts : ∀ κ O, Good κ O → ∃ d : Cell → ℝ, Continuous d ∧ (∀ x, 0 ≤ d x) ∧
        (∀ x, d x ≤ Mr ^ 2 * (G.matrix κ).trace) ∧ d x₀ = 0 ∧
        (G.matrix κ).density =ᵐ[μcell] d := by
      intro κ O hgood
      have hO := hgood.1
      have hreg := hgood.2.1
      have hz := hcon κ O hgood
      refine ⟨fun x => ∑ i ∈ O, (G.matrix κ).n i * ‖rep κ i x‖ ^ 2,
        continuous_finsetSum _ fun i hi => continuous_const.mul
          ((fourierRep_continuous (hreg i hi).1).norm.pow 2),
        fun x => Finset.sum_nonneg fun i _ =>
          mul_nonneg ((G.matrix κ).occ_nonneg i) (sq_nonneg _), fun x => ?_,
        Finset.sum_eq_zero fun i hi => by simp [hz i hi], ?_⟩
      · calc (∑ i ∈ O, (G.matrix κ).n i * ‖rep κ i x‖ ^ 2)
            ≤ ∑ i ∈ O, (G.matrix κ).n i * Mr ^ 2 := by
              refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
                ((G.matrix κ).occ_nonneg i)
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((norm_fourierRep_le (hreg i hi).1 x).trans (hreg i hi).2) 2
          _ = Mr ^ 2 * ∑ i ∈ O, (G.matrix κ).n i := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ Mr ^ 2 * (G.matrix κ).trace :=
              mul_le_mul_of_nonneg_left ((G.matrix κ).trace_summable.sum_le_tsum O
                fun i _ => (G.matrix κ).occ_nonneg i) (sq_nonneg _)
      · have hall : ∀ᵐ x ∂μcell, ∀ i ∈ O, (G.matrix κ).φ i x = rep κ i x :=
          (Filter.eventually_all_finset O).mpr fun i hi =>
            ae_eq_fourierRep ((G.matrix κ).memL2 i) (hreg i hi).1
        filter_upwards [hall] with x hx
        rw [DensityMatrix.density_eq_tsum, tsum_eq_sum (s := O)]
        · exact Finset.sum_congr rfl fun i hi => by rw [hx i hi]
        · intro i hi
          have : (G.matrix κ).n i = 0 := le_antisymm
            (not_lt.mp fun h => hi ((hO i).mpr h)) ((G.matrix κ).occ_nonneg i)
          simp [this]
    have hbound : ∀ k, ∀ᵐ κ ∂zoneMeasure, ‖Fk k κ‖ ≤ Mr ^ 2 * (G.matrix κ).trace := by
      intro k
      filter_upwards [hfib] with κ ⟨O, hgood⟩
      obtain ⟨d, hdc, hd0, hdM, _, hdd⟩ := hfacts κ O hgood
      have he : (∫ x in B k, (G.matrix κ).density x ∂μcell) = ∫ x in B k, d x ∂μcell :=
        integral_congr_ae (ae_restrict_of_ae hdd)
      have hnn : 0 ≤ ∫ x in B k, d x ∂μcell := setIntegral_nonneg (hBm k) fun x _ => hd0 x
      have hup : (∫ x in B k, d x ∂μcell) ≤ Mr ^ 2 * (G.matrix κ).trace * (μcell (B k)).toReal := by
        have := setIntegral_mono_on (hint_cont hdc (B k)) (integrableOn_const (C := Mr ^ 2 *
          (G.matrix κ).trace) (measure_ne_top _ _)) (hBm k) fun x _ => hdM x
        rw [setIntegral_const, smul_eq_mul, mul_comm] at this
        exact this
      change ‖((μcell (B k)).toReal)⁻¹ * ∫ x in B k, (G.matrix κ).density x ∂μcell‖ ≤ _
      rw [he, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hBr k).le) hnn),
        inv_mul_le_iff₀ (hBr k)]
      linarith
    have hlim : ∀ᵐ κ ∂zoneMeasure, Tendsto (fun k => Fk k κ) atTop (𝓝 0) := by
      filter_upwards [hfib] with κ ⟨O, hgood⟩
      obtain ⟨d, hdc, hd0, _, hdx, hdd⟩ := hfacts κ O hgood
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hdc x₀ (ε / 2) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun k hk => ?_⟩
      have hrad : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hdB : ∀ x ∈ B k, d x ≤ ε / 2 := by
        intro x hx
        have hx' : dist x x₀ < δ := lt_of_lt_of_le (lt_of_lt_of_le hx hrad) hN.le
        have := hball x hx'
        rw [Real.dist_eq, hdx, sub_zero] at this
        exact (le_abs_self _).trans this.le
      have he : (∫ x in B k, (G.matrix κ).density x ∂μcell) = ∫ x in B k, d x ∂μcell :=
        integral_congr_ae (ae_restrict_of_ae hdd)
      have hnn : 0 ≤ ∫ x in B k, d x ∂μcell := setIntegral_nonneg (hBm k) fun x _ => hd0 x
      have hup : (∫ x in B k, d x ∂μcell) ≤ ε / 2 * (μcell (B k)).toReal := by
        have := setIntegral_mono_on (hint_cont hdc (B k)) (integrableOn_const (C := ε / 2)
          (measure_ne_top _ _)) (hBm k) hdB
        rw [setIntegral_const, smul_eq_mul, mul_comm] at this
        exact this
      change dist (((μcell (B k)).toReal)⁻¹ * ∫ x in B k, (G.matrix κ).density x ∂μcell) 0 < ε
      rw [he, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hBr k).le) hnn)]
      calc ((μcell (B k)).toReal)⁻¹ * ∫ x in B k, d x ∂μcell
          ≤ ((μcell (B k)).toReal)⁻¹ * (ε / 2 * (μcell (B k)).toReal) :=
            mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr (hBr k).le)
        _ = ε / 2 := by field_simp [(hBr k).ne']
        _ < ε := by linarith
    have htend := tendsto_integral_of_dominated_convergence
      (fun κ => Mr ^ 2 * (G.matrix κ).trace) hmeas (G.integrable_trace.const_mul _) hbound hlim
    simp only [integral_zero] at htend
    have hlow : ∀ k, L.vol * n xm ≤ ∫ κ, Fk k κ ∂zoneMeasure := by
      intro k
      have hswap : (∫ κ, ∫ x in B k, (G.matrix κ).density x ∂μcell ∂zoneMeasure) =
          ∫ x in B k, ∫ κ, (G.matrix κ).density x ∂zoneMeasure ∂μcell :=
        integral_integral_swap (f := fun κ x => (G.matrix κ).density x) (hIB k)
      have hinner : ∀ x, (∫ κ, (G.matrix κ).density x ∂zoneMeasure) = L.vol * G.density x := by
        intro x
        simp only [GroundOccupation.density]
        field_simp [(vol_pos L).ne']
      have hBn : (∫ x in B k, L.vol * G.density x ∂μcell) = L.vol * ∫ x in B k, n x ∂μcell := by
        rw [integral_const_mul]
        exact congrArg _ (integral_congr_ae (ae_restrict_of_ae hG))
      have hnB : n xm * (μcell (B k)).toReal ≤ ∫ x in B k, n x ∂μcell := by
        have := setIntegral_mono_on (integrableOn_const (C := n xm) (measure_ne_top _ _))
          (hint_cont hn (B k)) (hBm k) fun x _ => hle x
        rw [setIntegral_const, smul_eq_mul, mul_comm] at this
        exact this
      have hV := vol_pos L
      calc L.vol * n xm = ((μcell (B k)).toReal)⁻¹ * (L.vol * (n xm * (μcell (B k)).toReal)) := by
            field_simp [(hBr k).ne']
        _ ≤ ((μcell (B k)).toReal)⁻¹ * (L.vol * ∫ x in B k, n x ∂μcell) := by
            gcongr
        _ = ∫ κ, Fk k κ ∂zoneMeasure := by
            simp only [Fk]
            rw [integral_const_mul, hswap, integral_congr_ae (Eventually.of_forall hinner), hBn]
    have := ge_of_tendsto htend (Eventually.of_forall hlow)
    have hV := vol_pos L
    nlinarith
  have hloc : ∀ x₀ : Cell, ∃ U : Set Cell, IsOpen U ∧ x₀ ∈ U ∧
      ∃ c : ℝ, ∀ᵐ y ∂μcell.restrict U, (fun y => w y - v y) y = c := by
    intro x₀
    obtain ⟨κ, O, hgood, i, hi, hne⟩ := hcover x₀
    exact hgood.2.2 x₀ ⟨i, hi, hne⟩
  obtain ⟨c, hc⟩ := ae_const_of_local hloc
  refine ⟨c, hc.mono fun x hx => ?_⟩
  simp only at hx
  linarith

/-- **Target-local gauge uniqueness.** -/
theorem target_local_gauge (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    {v w n : Cell → ℝ} {μ μ' q : ℝ}
    (G : GroundOccupation L v μ q) (W : GroundOccupation L w μ' q)
    (hv : MemLp v 2 μcell) (hw : ThermalCrystals.Kato L w)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (hG : G.density =ᵐ[μcell] n) (hW : W.density =ᵐ[μcell] n) :
    ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hvK : Kato L v := kato_of_memLp L (s := 2) (by norm_num) (h2 ▸ hv)
  obtain ⟨_, _, _, _, hheatV⟩ := kato_uniform_heat_trace L hInput hvK
  obtain ⟨_, _, _, _, hheatW⟩ := kato_uniform_heat_trace L hInput hw
  exact target_local_gauge_of_form_bounds L G W hv (kato_integrable L hw)
    (zoneFormBound_of_kato L hInput hw)
    (fun κ hκ E => finite_le_of_summable_exp ((hheatV κ hκ E 1 one_pos).1) μ)
    (fun κ hκ F => finite_le_of_summable_exp ((hheatW κ hκ F 1 one_pos).1) μ')
    hn hpos hG hW

end ThermalCrystals.Ground

module

public import ThermalCrystals.Ground.GaugeGlue
public import ThermalCrystals.Ground.GaugeFibre
public import ThermalCrystals.Ground.OccupationKernel
public import ThermalCrystals.Uniqueness.Heat
public import ThermalCrystals.Uniqueness.KatoLocal
public import ThermalCrystals.KatoLp

/-!
# Uniqueness of the potential up to a constant

Let `n` be a continuous, strictly positive density. If `n` is the density of a zero-temperature
occupation of `v` and of a zero-temperature occupation of `w`, then `w - v` is almost everywhere
constant.

The first occupation obeys the filling rule of `w` in almost every fibre, so `w - v` commutes with
the kernel of the density matrix in almost every fibre, and hence with the average over the
Brillouin zone. The averaged kernel is continuous and equals `n > 0` on the diagonal, so `w - v`
is almost everywhere constant.

The hypotheses on the potentials are a form bound for `w` that is uniform in the fibre, and
finitely many levels below the chemical potentials.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section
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

/-- In almost every fibre the potential difference commutes with the kernel of the first
occupation. -/
theorem GroundOccupation.kernel_commutes {L : Lattice} {v w : Cell → ℝ} {μ μ' q : ℝ}
    (G : GroundOccupation L v μ q) (W : GroundOccupation L w μ' q)
    (hv : MemLp v 2 μcell) (hwi : Integrable w μcell) (bw : StrictZoneFormBound L w)
    (zw : ZoneFormBound L w)
    (finiteV : ∀ κ ∈ BZ, ∀ E : Eigenbasis L v κ, {i | E.ε i ≤ μ}.Finite)
    (finiteW : ∀ κ ∈ BZ, ∀ F : Eigenbasis L w κ, {j | F.ε j ≤ μ'}.Finite)
    (hdens : W.density =ᵐ[μcell] G.density) :
    ∀ᵐ κ ∂zoneMeasure, ∀ᵐ p ∂(μcell.prod μcell),
      (((w p.1 - v p.1 : ℝ) : ℂ) - ((w p.2 - v p.2 : ℝ) : ℂ)) * (G.matrix κ).kernel p = 0 := by
  obtain ⟨M, hM⟩ := G.fourierBounded hv
  filter_upwards [zone_ae_mem_BZ, G.spectral,
    G.common_filling W (strictZoneFormBound_of_memLp_two L hv) bw
      (zoneFormBound_of_memLp_two L hv) zw hdens, hM]
    with κ hκ ⟨E, hE, hrule⟩ ⟨F, hF⟩ hb
  have hO : {i | (G.matrix κ).n i ≠ 0}.Finite := (finiteV κ hκ E).subset fun i hi =>
    le_of_not_gt fun h => hi ((hrule i).2 h)
  filter_upwards [fibre_commutator E F (G.matrix κ) hE (hv.integrable one_le_two) hwi
    (fun i => zw.formDom (E.eigen i).1.1) hO (finiteW κ hκ F) hF,
    Measure.quasiMeasurePreserving_fst.ae hb.ae_eq_rep,
    Measure.quasiMeasurePreserving_snd.ae hb.ae_eq_rep] with p hp h1 h2
  have hs : (G.matrix κ).kernel p = ∑ i ∈ hO.toFinset,
      ((G.matrix κ).n i : ℂ) * ((G.matrix κ).φ i p.1 * conj ((G.matrix κ).φ i p.2)) := by
    rw [← (hb.kernel_hasSum h1 h2).tsum_eq]
    refine tsum_eq_sum fun i hi => ?_
    rw [show (G.matrix κ).n i = 0 by simpa using hi, Complex.ofReal_zero, zero_mul]
  rw [hs, hp]

/-- Two potentials with zero-temperature occupations of the same continuous, strictly positive
density differ by a constant, if the second has a form bound that is uniform in the fibre and both
have finitely many levels below the chemical potential. -/
theorem potential_unique_of_form_bounds (L : Lattice)
    {v w n : Cell → ℝ} {μ μ' q : ℝ}
    (G : GroundOccupation L v μ q) (W : GroundOccupation L w μ' q)
    (hv : MemLp v 2 μcell) (hwi : Integrable w μcell) (bw : StrictZoneFormBound L w)
    (zw : ZoneFormBound L w)
    (finiteV : ∀ κ ∈ BZ, ∀ E : Eigenbasis L v κ, {i | E.ε i ≤ μ}.Finite)
    (finiteW : ∀ κ ∈ BZ, ∀ F : Eigenbasis L w κ, {j | F.ε j ≤ μ'}.Finite)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (hG : G.density =ᵐ[μcell] n) (hW : W.density =ᵐ[μcell] n) :
    ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c := by
  have hcont := G.averagedKernel_continuous hv
  have hdiag : (fun x => G.averagedKernel (x, x)) = fun x => (n x : ℂ) := by
    refine ((hcont.comp (continuous_id.prodMk continuous_id)).ae_eq_iff_eq μcell
      (Complex.continuous_ofReal.comp hn)).mp ?_
    filter_upwards [G.averagedKernel_diagonal hv, hG] with x h1 h2
    exact h1.trans (congrArg _ h2)
  let f : Cell → ℝ := fun x => w x - v x
  have hf : AEStronglyMeasurable f μcell := (hwi.sub (hv.integrable one_le_two)).1
  have hcomm : ∀ᵐ p ∂(μcell.prod μcell), ((f p.1 : ℂ) - f p.2) * G.averagedKernel p = 0 :=
    G.averagedKernel_commute hv hf
      (G.kernel_commutes W hv hwi bw zw finiteV finiteW (hW.trans hG.symm))
  have hne (x : Cell) : G.averagedKernel (x, x) ≠ 0 := by
    rw [congrFun hdiag x]
    exact_mod_cast (hpos x).ne'
  obtain ⟨c, hc⟩ := ae_const_of_kernel hcont hne hcomm
  exact ⟨c, hc.mono fun x hx => by linarith [show w x - v x = c from hx]⟩

end ThermalCrystals.Ground

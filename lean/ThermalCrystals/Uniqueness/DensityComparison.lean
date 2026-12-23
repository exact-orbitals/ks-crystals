module

public import ThermalCrystals.Uniqueness.DensityEnergy
public import ThermalCrystals.MeasurableEigen

/-!
# The density decreases strictly as the potential increases

Let `v` and `w` represent the densities `r` and `d` at the same inverse temperature, with
chemical potentials `μ` and `μ'`. Then `∫ ((v - μ) - (w - μ')) (r - d) ≤ 0`, and equality
holds only if `v - μ = w - μ'` almost everywhere.

In one fibre let `(φ i, a i)` and `(ψ j, b j)` be the two eigenbases, with energies measured
from the chemical potentials, let `m i j = |⟨φ i, ψ j⟩|²`, and let `f` be the Fermi–Dirac
occupation. Every term of the double sum

  `∑ m i j * ((a i - b j) * (f (b j) - f (a i)))`

is nonnegative, because `f` is decreasing. The sum is at most the integral of
`(v - μ) - (w - μ')` against the difference of the two fibre densities, because
`∑ i, m i j * a i` is at most the form of `v - μ` at `ψ j`, and likewise with the two
potentials exchanged. If the integral vanishes, then every term vanishes. Since `f` is
strictly decreasing, eigenvectors that overlap have the same energy, so the two fibres have
the same Fermi–Dirac operator, and this operator determines the potential.
-/

open MeasureTheory Filter Set
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- The half of the double sum that carries the occupations of the second eigenbasis. -/
theorem overlap_energy_sum_le {L : Lattice} {v w : Cell → ℝ} (hv : GibbsFormBounds L v)
    (hw : GibbsFormBounds L w) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (E : Eigenbasis L v κ)
    (F : Eigenbasis L w κ) {β : ℝ} (hβ : 0 < β) (μ μ' : ℝ)
    (hs : ∀ x, Summable fun j => fd β μ' (F.ε j) * ‖F.φ j x‖ ^ 2)
    (hi : Integrable (fibreDensity β μ' F) μcell)
    (hiv : Integrable (fun x => v x * fibreDensity β μ' F x) μcell)
    (hiw : Integrable (fun x => w x * fibreDensity β μ' F x) μcell) :
    Summable (fun p : ℕ × ℕ => overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
      (((E.ε p.1 - μ) - (F.ε p.2 - μ')) * fd β μ' (F.ε p.2))) ∧
    (∑' p : ℕ × ℕ, overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
      (((E.ε p.1 - μ) - (F.ε p.2 - μ')) * fd β μ' (F.ε p.2))) ≤
      ∫ x, ((v x - μ) - (w x - μ')) * fibreDensity β μ' F x ∂μcell := by
  have habs {V : Cell → ℝ} (h : Integrable (fun x => V x * fibreDensity β μ' F x) μcell) :
      Integrable (fun x => |V x| * fibreDensity β μ' F x) μcell := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (MeasurableEigen.fibreDensity_nonneg F β μ' _)]
      using h.norm
  obtain ⟨trace, energy, -, -⟩ := hw.occupation hκ F hβ μ'
  obtain ⟨C, -, lower⟩ := hv.lower
  have dom (j) : FormDom v (F.φ j) := fibre_density_formDom F β μ' hv.kato.1 hs (habs hiv) j
  have pos (j) : 0 ≤ fd β μ' (F.ε j) := (fd_pos _ _ _).le
  have form := fibre_cross_form_hasSum F β μ' hv.kato.1 hw.kato.1 hs (habs hiv) (habs hiw) energy
  have first := canonical_cross_energy_summable hv.kato.1 E F C μ (lower κ hκ) dom _ pos trace
    form.summable
  have first_le := canonical_cross_energy_le hv.kato.1 E F C μ (lower κ hκ) dom _ pos trace
    form.summable
  have shifted : HasSum (fun j => (F.ε j - μ') * fd β μ' (F.ε j))
      ((∑' j, F.ε j * fd β μ' (F.ε j)) - μ' * ∑' j, fd β μ' (F.ε j)) := by
    convert energy.hasSum.sub (trace.hasSum.mul_left μ') using 1
    funext j
    ring
  obtain ⟨second, second_eq⟩ := weighted_columns (overlap (hilbertBasis E) (hilbertBasis F))
    (overlap_nonneg _ _) (overlap_column _ _) shifted.summable
  have split : (∫ x, ((v x - μ) - (w x - μ')) * fibreDensity β μ' F x ∂μcell) =
      (∫ x, v x * fibreDensity β μ' F x ∂μcell) - (∫ x, w x * fibreDensity β μ' F x ∂μcell) +
        (μ' - μ) * ∑' j, fd β μ' (F.ε j) := by
    rw [(fibre_density_hasSum_mass F β μ' hs hi).tsum_eq, ← integral_const_mul,
      ← integral_sub hiv hiw, ← integral_add (f := fun x => v x * fibreDensity β μ' F x -
        w x * fibreDensity β μ' F x) (hiv.sub hiw) (hi.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have total := first.hasSum.sub second.hasSum
  have same : (fun p : ℕ × ℕ => overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
      (((E.ε p.1 - μ) - (F.ε p.2 - μ')) * fd β μ' (F.ε p.2))) = fun p : ℕ × ℕ =>
      overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 * ((E.ε p.1 - μ) * fd β μ' (F.ε p.2)) -
      overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
        ((F.ε p.2 - μ') * fd β μ' (F.ε p.2)) := by
    funext p
    ring
  rw [same]
  refine ⟨total.summable, ?_⟩
  rw [total.tsum_eq, second_eq, shifted.tsum_eq, split]
  rw [form.tsum_eq] at first_le
  linarith

/-- **Comparison in one fibre.** The two fibre densities, integrated against the difference
of the potentials, give a nonnegative gap, which vanishes only if the potentials agree up
to the chemical potentials. -/
theorem fibre_density_comparison {L : Lattice} {v w : Cell → ℝ} (hv : GibbsFormBounds L v)
    (hw : GibbsFormBounds L w) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (E : Eigenbasis L v κ)
    (F : Eigenbasis L w κ) {β : ℝ} (hβ : 0 < β) (μ μ' : ℝ)
    (hsE : ∀ x, Summable fun i => fd β μ (E.ε i) * ‖E.φ i x‖ ^ 2)
    (hsF : ∀ x, Summable fun j => fd β μ' (F.ε j) * ‖F.φ j x‖ ^ 2)
    (hiE : Integrable (fibreDensity β μ E) μcell)
    (hiF : Integrable (fibreDensity β μ' F) μcell)
    (hvE : Integrable (fun x => v x * fibreDensity β μ E x) μcell)
    (hwE : Integrable (fun x => w x * fibreDensity β μ E x) μcell)
    (hvF : Integrable (fun x => v x * fibreDensity β μ' F x) μcell)
    (hwF : Integrable (fun x => w x * fibreDensity β μ' F x) μcell) :
    0 ≤ (∫ x, ((v x - μ) - (w x - μ')) * fibreDensity β μ' F x ∂μcell) -
      (∫ x, ((v x - μ) - (w x - μ')) * fibreDensity β μ E x ∂μcell) ∧
    ((∫ x, ((v x - μ) - (w x - μ')) * fibreDensity β μ' F x ∂μcell) -
      (∫ x, ((v x - μ) - (w x - μ')) * fibreDensity β μ E x ∂μcell) = 0 →
      (fun x => v x - μ) =ᵐ[μcell] fun x => w x - μ') := by
  let T : ℕ × ℕ → ℝ := fun p => overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
    (((E.ε p.1 - μ) - (F.ε p.2 - μ')) * (fd β μ' (F.ε p.2) - fd β μ (E.ε p.1)))
  have hfd (c e : ℝ) : fd β c e = fd β 0 (e - c) := by simp only [fd, sub_zero]
  have nonneg (p) : 0 ≤ T p := by
    refine mul_nonneg (overlap_nonneg _ _ _ _) ?_
    rw [hfd μ', hfd μ]
    rcases le_total (E.ε p.1 - μ) (F.ε p.2 - μ') with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr ((fd_strictAnti hβ 0).antitone h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ((fd_strictAnti hβ 0).antitone h))
  obtain ⟨s₁, le₁⟩ := overlap_energy_sum_le hv hw hκ E F hβ μ μ' hsF hiF hvF hwF
  obtain ⟨s₂, le₂⟩ := overlap_energy_sum_le hw hv hκ F E hβ μ' μ hsE hiE hwE hvE
  have flip : (∫ x, ((w x - μ') - (v x - μ)) * fibreDensity β μ E x ∂μcell) =
      -(∫ x, ((v x - μ) - (w x - μ')) * fibreDensity β μ E x ∂μcell) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [flip] at le₂
  have total := (s₁.hasSum.add ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr s₂.hasSum)).congr_fun
    (g := T) fun p => by
      have symm : overlap (hilbertBasis F) (hilbertBasis E) p.2 p.1 =
          overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 := by
        rw [overlap, overlap, norm_inner_symm]
      simp only [T, Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, symm]
      ring
  have sum_nonneg := total.nonneg nonneg
  refine ⟨by linarith, fun gap => ?_⟩
  have zero : HasSum T 0 := by
    convert total using 1
    linarith
  have terms := (hasSum_zero_iff_of_nonneg nonneg).mp zero
  apply kato_potential_eq_of_fd_operator_eq E F hv.kato hw.kato hβ
    (hv.occupation hκ E hβ μ).1 (hw.occupation hκ F hβ μ').1
  refine (occupationOperator_eq_iff _ _ _ _ _ _).mpr fun i j hij => ?_
  rcases mul_eq_zero.mp ((mul_eq_zero.mp (congrFun terms (i, j))).resolve_left hij) with h | h
  · exact (fd_eq_iff_shift hβ).mpr (sub_eq_zero.mp h)
  · exact (sub_eq_zero.mp h).symm

/-- **The density decreases strictly as the potential increases.** Two potentials with the
form bounds, at chemical potentials `μ` and `μ'`, that represent bounded densities `r` and
`d` satisfy `∫ ((v - μ) - (w - μ')) (r - d) ≤ 0`, with equality only if
`v - μ = w - μ'` almost everywhere. -/
theorem density_comparison {L : Lattice} {β μ μ' : ℝ} (hβ : 0 < β) {v w r d : Cell → ℝ}
    (hv : GibbsFormBounds L v) (hw : GibbsFormBounds L w)
    (hr : MemLp r ∞ μcell) (hd : MemLp d ∞ μcell)
    (B : BlochFDRep L β μ v r) (C : BlochFDRep L β μ' w d) :
    (∫ x, ((v x - μ) - (w x - μ')) * (r x - d x) ∂μcell) ≤ 0 ∧
    ((∫ x, ((v x - μ) - (w x - μ')) * (r x - d x) ∂μcell) = 0 →
      (fun x => v x - μ) =ᵐ[μcell] fun x => w x - μ') := by
  have iv := kato_integrable L hv.kato
  have iw := kato_integrable L hw.kato
  let δ : Cell → ℝ := fun x => (v x - μ) - (w x - μ')
  have iδ : Integrable δ μcell :=
    (iv.sub (integrable_const μ)).sub (iw.sub (integrable_const μ'))
  have jB := bloch_density_mul_integrable B hr iδ
  have jC := bloch_density_mul_integrable C hd iδ
  let gap : (Fin 3 → ℝ) → ℝ := fun κ =>
    (∫ x, δ x * fibreDensity β μ' (C.E κ) x ∂μcell) -
    (∫ x, δ x * fibreDensity β μ (B.E κ) x ∂μcell)
  have fibres : ∀ᵐ κ ∂volume.restrict BZ, 0 ≤ gap κ ∧
      (gap κ = 0 → (fun x => v x - μ) =ᵐ[μcell] fun x => w x - μ') := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      B.integrable.prod_right_ae, C.integrable.prod_right_ae,
      (bloch_density_mul_integrable B hr iv).prod_right_ae,
      (bloch_density_mul_integrable B hr iw).prod_right_ae,
      (bloch_density_mul_integrable C hd iv).prod_right_ae,
      (bloch_density_mul_integrable C hd iw).prod_right_ae] with κ hκ iB iC vB wB vC wC
    exact fibre_density_comparison hv hw hκ (B.E κ) (C.E κ) hβ μ μ'
      (B.summable κ hκ) (C.summable κ hκ) iB iC vB wB vC wC
  have average : (∫ κ in BZ, gap κ) = -(L.vol * ∫ x, δ x * (r x - d x) ∂μcell) := by
    have iδr : Integrable (fun x => δ x * r x) μcell :=
      (memLp_one_iff_integrable.mpr iδ).integrable_mul hr
    have iδd : Integrable (fun x => δ x * d x) μcell :=
      (memLp_one_iff_integrable.mpr iδ).integrable_mul hd
    simp_rw [gap, mul_sub]
    rw [integral_sub jC.integral_prod_left jB.integral_prod_left, ← integral_prod _ jC,
      ← integral_prod _ jB, bloch_density_mul_integral C hd iδ,
      bloch_density_mul_integral B hr iδ, integral_sub iδr iδd]
    ring
  have nonneg := fibres.mono fun _ h => h.1
  have hvol := vol_pos L
  have average_nonneg := integral_nonneg_of_ae nonneg
  rw [average] at average_nonneg
  refine ⟨by nlinarith, fun zero => ?_⟩
  rw [zero, mul_zero, neg_zero] at average
  have vanish := (integral_eq_zero_iff_of_nonneg_ae nonneg
    (jC.integral_prod_left.sub jB.integral_prod_left)).mp average
  have : NeZero (volume.restrict BZ) := ⟨by
    intro h
    have hm := congrArg (fun ν : Measure (Fin 3 → ℝ) => ν univ) h
    simp [volume_BZ] at hm⟩
  obtain ⟨κ, hκ, hz⟩ := (fibres.and vanish).exists
  exact hκ.2 hz

end ThermalCrystals.Uniqueness

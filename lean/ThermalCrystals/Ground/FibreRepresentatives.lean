import ThermalCrystals.Ground.MeasurableEigenSelection
import ThermalCrystals.Uniqueness.FormSpace
import ThermalCrystals.Ground.FibreGroundMatrix

/-!
# Representatives for measurable fibre fields

Three tools for writing a measurably selected eigenbasis as actual `Eigenbasis` and
`DensityMatrix` records.

* `exists_joint_representative`: a strongly measurable field of cell L² vectors has a jointly
  measurable pointwise representative (Fourier partial sums truncated at a measurable order with
  summable L² error, then the pointwise limit).
* `weakEigen_of_finite_combination`: a finite linear combination of weak eigenfunctions with
  one eigenvalue is a weak eigenfunction (the form is sesquilinear on its form domain).
* `finite_energy_le`: on a Brillouin-zone fibre of a real L² potential only finitely many
  eigenvalues lie below any level (Fermi–Dirac summability at `β = 1`).
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground

local notation "H" => Lp ℂ 2 μcell
local notation "Z" => Fin 3 → ℤ

open Uniqueness

/-- Summable L² distances give pointwise convergence almost everywhere. -/
theorem ae_tendsto_of_summable_dist {g : ℕ → H} {h : H} (hs : Summable fun k => ‖g k - h‖) :
    ∀ᵐ x ∂μcell, Tendsto (fun k => (g k : Cell → ℂ) x) atTop (𝓝 ((h : Cell → ℂ) x)) := by
  set d : ℕ → H := fun k => g k - h
  have hle (k : ℕ) : ∫⁻ x, ‖(d k : Cell → ℂ) x‖ₑ ∂μcell ≤ ENNReal.ofReal ‖d k‖ := by
    have h1 : eLpNorm (d k) 1 μcell ≤ eLpNorm (d k) 2 μcell :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    rw [eLpNorm_one_eq_lintegral_enorm] at h1
    · rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact h1
    · exact Lp.aestronglyMeasurable _
  have hfin : (∑' k, ∫⁻ x, ‖(d k : Cell → ℂ) x‖ₑ ∂μcell) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => hle k)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  rw [← lintegral_tsum (fun k => (Lp.aestronglyMeasurable (d k)).enorm)] at hfin
  have hae := ae_lt_top' (AEMeasurable.tsum fun k =>
    (Lp.aestronglyMeasurable (d k)).enorm) hfin
  have hsub := ae_all_iff.mpr fun k => Lp.coeFn_sub (g k) h
  filter_upwards [hae, hsub] with x hx hsx
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h1 : Tendsto (fun k => ‖(d k : Cell → ℂ) x‖) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine h1.congr fun k => ?_
  simp only [d]
  rw [hsx k, Pi.sub_apply]

/-- An exhausting sequence of Fourier boxes. -/
def fourierBox (N : ℕ) : Finset Z := Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))

theorem fourierBox_tendsto : Tendsto fourierBox atTop atTop := by
  apply Filter.tendsto_atTop_finset_of_monotone
  · intro M N hMN a ha
    simp only [fourierBox, Finset.mem_Icc] at ha ⊢
    have hc : (M : ℤ) ≤ N := by exact_mod_cast hMN
    exact ⟨fun i => le_trans (neg_le_neg hc) (ha.1 i), fun i => le_trans (ha.2 i) hc⟩
  · intro a
    refine ⟨(Finset.univ.sup fun i => (a i).natAbs), ?_⟩
    simp only [fourierBox, Finset.mem_Icc]
    have hb (i : Fin 3) : (a i).natAbs ≤ Finset.univ.sup fun i => (a i).natAbs :=
      Finset.le_sup (f := fun i => (a i).natAbs) (Finset.mem_univ i)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hb i
      have h2 : -((a i).natAbs : ℤ) ≤ a i := by omega
      change -(((Finset.univ.sup fun i => (a i).natAbs : ℕ)) : ℤ) ≤ a i
      omega
    · have := hb i
      change a i ≤ (((Finset.univ.sup fun i => (a i).natAbs : ℕ)) : ℤ)
      omega

/-- The Fourier partial sum of a cell vector over a box. -/
def boxSum (z : H) (N : ℕ) : H := ∑ a ∈ fourierBox N, inner ℂ (fourierVector a) z • fourierVector a

theorem boxSum_tendsto (z : H) : Tendsto (boxSum z) atTop (𝓝 z) :=
  (fourier_hasSum z).comp fourierBox_tendsto

theorem fourierVector_coeFn (a : Z) :
    (fourierVector a : Cell → ℂ) =ᵐ[μcell] fun x => UnitAddTorus.mFourier a x := by
  have h := UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 a
  change ((UnitAddTorus.mFourierBasis (d := Fin 3) a : H) : Cell → ℂ) =ᵐ[μcell] _
  rw [UnitAddTorus.coe_mFourierBasis]
  exact h

theorem boxSum_coeFn (z : H) (N : ℕ) : (boxSum z N : Cell → ℂ) =ᵐ[μcell]
    fun x => ∑ a ∈ fourierBox N, inner ℂ (fourierVector a) z * UnitAddTorus.mFourier a x := by
  unfold boxSum
  have h1 := Lp.coeFn_finsetSum (fourierBox N)
    (fun a => inner ℂ (fourierVector a) z • fourierVector a)
  have h2 := ae_all_iff.mpr fun a : Z => Lp.coeFn_smul (inner ℂ (fourierVector a) z) (fourierVector a)
  have h3 := ae_all_iff.mpr fun a : Z => fourierVector_coeFn a
  filter_upwards [h1, h2, h3] with x hx hs hf
  rw [hx, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs a, Pi.smul_apply, hf a, smul_eq_mul]

/-- **Jointly measurable representatives.** A strongly measurable field of cell L² vectors has a
jointly measurable representative, agreeing with the vector almost everywhere on every
fibre. -/
theorem exists_joint_representative {K : Type*} [MeasurableSpace K] {f : K → H}
    (hf : StronglyMeasurable f) :
    ∃ F : K × Cell → ℂ, StronglyMeasurable F ∧ ∀ κ, (fun x => F (κ, x)) =ᵐ[μcell] f κ := by
  classical
  have hcoef (a : Z) : StronglyMeasurable fun κ => inner ℂ (fourierVector a) (f κ) :=
    stronglyMeasurable_const.inner hf
  have hbox (N : ℕ) : StronglyMeasurable fun κ => boxSum (f κ) N :=
    Finset.stronglyMeasurable_fun_sum _ fun a _ => (hcoef a).smul_const _
  have hex (k : ℕ) (κ : K) : ∃ N, ‖boxSum (f κ) N - f κ‖ < (1 / 2 : ℝ) ^ k := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp (boxSum_tendsto (f κ))).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ k))
    exact h.exists
  let N (k : ℕ) (κ : K) : ℕ := Nat.find (hex k κ)
  have hNm (k : ℕ) : Measurable (N k) := by
    apply measurable_find (hex k)
    intro n
    exact measurableSet_lt ((hbox n).sub hf).norm.measurable measurable_const
  have hNs (k : ℕ) (κ : K) : ‖boxSum (f κ) (N k κ) - f κ‖ < (1 / 2 : ℝ) ^ k :=
    Nat.find_spec (hex k κ)
  -- the truncated sums as jointly measurable functions
  let G (k : ℕ) (p : K × Cell) : ℂ := ∑ a ∈ fourierBox (N k p.1),
    inner ℂ (fourierVector a) (f p.1) * UnitAddTorus.mFourier a p.2
  have hG (k : ℕ) : StronglyMeasurable (G k) := by
    have hterm (n : ℕ) : StronglyMeasurable fun p : K × Cell => ∑ a ∈ fourierBox n,
        inner ℂ (fourierVector a) (f p.1) * UnitAddTorus.mFourier a p.2 :=
      Finset.stronglyMeasurable_fun_sum _ fun a _ =>
        ((hcoef a).comp_measurable measurable_fst).mul
          ((UnitAddTorus.mFourier a).continuous.stronglyMeasurable.comp_measurable measurable_snd)
    have hidx (n : ℕ) : MeasurableSet {p : K × Cell | N k p.1 = n} :=
      measurable_fst (hNm k (measurableSet_singleton n))
    exact stronglyMeasurable_at_index (g := fun n (p : K × Cell) => ∑ a ∈ fourierBox n,
      inner ℂ (fourierVector a) (f p.1) * UnitAddTorus.mFourier a p.2)
      (N := fun p : K × Cell => N k p.1) hterm hidx
  refine ⟨fun p => limUnder atTop fun k => G k p, StronglyMeasurable.limUnder hG, fun κ => ?_⟩
  have hsum : Summable fun k => ‖boxSum (f κ) (N k κ) - f κ‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => (hNs k κ).le)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hlim := ae_tendsto_of_summable_dist hsum
  have hrep := ae_all_iff.mpr fun k => boxSum_coeFn (f κ) (N k κ)
  filter_upwards [hlim, hrep] with x hx hr
  have hx' : Tendsto (fun k => G k (κ, x)) atTop (𝓝 ((f κ : Cell → ℂ) x)) :=
    hx.congr fun k => hr k
  exact hx'.limUnder_eq

/-- A finite linear combination of weak eigenfunctions with one eigenvalue is a weak
eigenfunction, and represents the corresponding combination of eigenvectors. -/
theorem weakEigen_of_finite_combination {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ) {e : ℝ} (J : Finset ℕ)
    (hJ : ∀ k ∈ J, E.ε k = e) (z : ℕ → ℂ) :
    ∃ u : Cell → ℂ, IsWeakEigen L v κ u e ∧ ∃ hu : MemLp u 2 μcell,
      hu.toLp u = ∑ k ∈ J, z k • hilbertBasis E k := by
  let p (k : ℕ) : formSpace v hv := ⟨E.φ k, (E.eigen k).1⟩
  let U : formSpace v hv := ∑ k ∈ J, z k • p k
  refine ⟨U, ⟨U.property, fun ψ hψ => ?_⟩, U.property.1.1, ?_⟩
  · let t : formSpace v hv := ⟨ψ, hψ⟩
    have h1 : form L v κ U ψ = formMap L v κ hv U t := rfl
    have h2 : inner2 U ψ = formInner v hv U t := (formInner_apply v hv U t).symm
    rw [h1, h2]
    simp only [U, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [formMap_apply, formInner_apply]
    change _ * form L v κ (E.φ k) ψ = _ * (_ * inner2 (E.φ k) ψ)
    rw [(E.eigen k).2 ψ hψ, hJ k hk]
    ring
  · change formToL2 v hv U = _
    simp only [U, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hilbertBasis_apply]
    rfl

/-- Only finitely many fibre eigenvalues lie below any level. -/
theorem finite_energy_le (L : Lattice) {w : Cell → ℝ} (hw : MemLp w 2 μcell) {κ : Fin 3 → ℝ}
    (hκ : κ ∈ BZ) (E : Eigenbasis L w κ) (c : ℝ) : {i | E.ε i ≤ c}.Finite := by
  have hsum := ((GibbsFormBounds.of_memLp_two (L := L) hw).occupation hκ E one_pos c).1
  have h := hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)
  refine (Filter.eventually_cofinite.mp h).subset fun i hi => ?_
  simp only [Set.mem_setOf_eq, not_lt]
  unfold fd
  rw [le_div_iff₀ (by positivity)]
  have : Real.exp (1 * (E.ε i - c)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    simp only [one_mul]; linarith [show E.ε i ≤ c from hi])
  linarith

end ThermalCrystals.Ground

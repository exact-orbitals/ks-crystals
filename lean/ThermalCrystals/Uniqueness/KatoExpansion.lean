module

public import ThermalCrystals.PotentialUniqueness
public import ThermalCrystals.FourierShiftedForm

/-! # The form of a Kato potential in an eigenbasis

On H¹ the form is the sum of the eigenvalues times the squared coefficients in any weak
eigenbasis. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Uniqueness

open SpectralLimit

variable {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}

local notation "J" => h1Synthesis

/-- A common shift makes the signed form coercive and the form with absolute
potential bounded above in the Fourier norm of H¹, uniformly over the zone. -/
theorem kato_shifted_form_bounds (hv : Kato L v) :
    ∃ a > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ D > (0 : ℝ), ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
      FormDom v f ∧
      a * fourierEnergy f ≤ (form L v κ f f).re + C * (inner2 f f).re ∧
      (kinForm L κ f f).re + (∫ x, |v x| * ‖f x‖^2 ∂μcell) + C * (inner2 f f).re ≤
        D * fourierEnergy f := by
  obtain ⟨b, ⟨_, hb⟩, R, hR, bound⟩ := Ground.strictZoneFormBound_of_kato L hv
  obtain ⟨K, hK⟩ := kinForm_self_le L
  have hc := kinCoercConst_pos L
  have hb' := sub_pos.mpr hb
  let C := R + (1 - b) * (7 * kinCoercConst L)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨(1 - b) * kinCoercConst L, mul_pos hb' hc, C, hC,
    2 * |K| + R + C + 1, by positivity, fun κ hκ f hf => ?_⟩
  obtain ⟨hi, hp⟩ := bound κ hκ f hf
  have hd : FormDom v f := ⟨hf, hi⟩
  have hm : (∫ x, ‖f x‖^2 ∂μcell) ≤ fourierEnergy f := by
    rw [← (parseval hf.1).tsum_eq]
    exact (parseval hf.1).summable.tsum_le_tsum
      (fun n => le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))) hf.2
  have hE : 0 ≤ fourierEnergy f := tsum_nonneg fun _ => by positivity
  rw [inner2_self_re hf.1]
  refine ⟨hd, ?_, ?_⟩
  · obtain ⟨hs, eq⟩ := form_self_re L v κ hv.1 hd
    have neg := integral_mono_ae hi.neg hs (.of_forall fun x => by
      change -(|v x| * ‖f x‖^2) ≤ v x * ‖f x‖^2
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _))
    simp only [Pi.neg_apply, integral_neg] at neg
    have free := mul_le_mul_of_nonneg_left (kinetic_h1_coercive L hκ hf) hb'.le
    unfold C fourierEnergy
    linarith only [free, neg, hp, eq]
  · have hk : (kinForm L κ f f).re ≤ |K| * fourierEnergy f :=
      (hK κ hκ f hf).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE)
    linarith only [hk, hp, hE, mul_le_of_le_one_left (kinForm_self_nonneg L κ hf) hb.le,
      mul_le_mul_of_nonneg_left hm hR, mul_le_mul_of_nonneg_left hm hC]

/-- A weak eigenbasis diagonalizes the entire Kato form on H¹. -/
theorem kato_form_hasSum (hv : Kato L v) (hκ : κ ∈ BZ) (E : Eigenbasis L v κ)
    {ψ : Cell → ℂ} (hψ : MemH1 ψ) :
    HasSum (fun i => E.ε i * ‖inner2 (E.φ i) ψ‖ ^ 2) (form L v κ ψ ψ).re := by
  obtain ⟨a, ha, C, _, D, hD, bounds⟩ := kato_shifted_form_bounds hv
  have dom (u : FourierH1) := (bounds κ hκ _ (h1Synthesis_memH1 u)).1
  let A := shiftedFormMap L v κ C hv.1 dom
  have eval (u z : FourierH1) : A u z = shiftedFormFn L v κ C u z := rfl
  have symm (u z) : conj (A z u) = A u z := shiftedFormFn_symm L v κ C u z
  have diag (u : FourierH1) : (A u u).re =
      (form L v κ (J u) (J u)).re + C * (inner2 (J u) (J u)).re := by
    rw [eval, shiftedFormFn, inner2_coeLp]
    simp
  have low (u : FourierH1) : a * ‖u‖^2 ≤ (A u u).re := by
    rw [diag, ← h1Synthesis_energy]
    exact (bounds κ hκ _ (h1Synthesis_memH1 u)).2.1
  have high (u : FourierH1) : (A u u).re ≤ D * ‖u‖^2 := by
    obtain ⟨hi, eq⟩ := form_self_re L v κ hv.1 (dom u)
    rw [diag, eq, ← h1Synthesis_energy]
    have h := integral_mono hi (dom u).2 fun x =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    linarith only [h, (bounds κ hκ _ (h1Synthesis_memH1 u)).2.2]
  have lower (f : Cell → ℂ) (hf : FormDom v f) :
      -C * (inner2 f f).re ≤ (form L v κ f f).re := by
    have n : 0 ≤ fourierEnergy f := tsum_nonneg fun _ => by positivity
    linarith only [(bounds κ hκ f hf.1).2.1, mul_nonneg ha.le n]
  let c (i : ℕ) := inner2 (E.φ i) ψ
  let e (i : ℕ) := (E.ε i + C) * ‖c i‖ ^ 2
  have se : Summable e := (canonical_semibounded_spectral_le hv.1 E C lower
    (bounds κ hκ ψ hψ).1).1
  obtain ⟨z, hz⟩ := exists_h1Synthesis hψ
  have hz' : (J z : Cell → ℂ) =ᵐ[μcell] ψ := by rw [hz]; exact hψ.1.coeFn_toLp
  choose u hu using fun i => exists_h1Synthesis (E.eigen i).1.1
  have basis (i) : J (u i) = hilbertBasis E i := by rw [hu, hilbertBasis_apply]; rfl
  have eig (i) (y : FourierH1) :
      A (u i) y = ((E.ε i + C : ℝ) : ℂ) * inner ℂ (hilbertBasis E i) (J y) := by
    have ae : (J (u i) : Cell → ℂ) =ᵐ[μcell] E.φ i := by rw [hu]; exact (E.memL2 i).coeFn_toLp
    rw [eval, shiftedFormFn, form_ae_left L v κ ae, (E.eigen i).2 _ (dom y),
      basis, hilbertBasis_apply, eigenvector_inner, Complex.ofReal_add, add_mul]
  have coeff (i) : inner ℂ (hilbertBasis E i) (J z) = c i := by
    rw [hilbertBasis_apply, eigenvector_inner]
    exact MeasurableEigen.inner2_congr_ae EventuallyEq.rfl hz'
  let p (i : ℕ) := c i • u i
  have term (i) (y : FourierH1) (hy : inner ℂ (hilbertBasis E i) (J y) = c i) :
      A (p i) y = (e i : ℂ) := by
    simp only [p, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, eig, hy]
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have finite (s : Finset ℕ) : (A (∑ i ∈ s, p i) (∑ i ∈ s, p i)).re = ∑ i ∈ s, e i := by
    rw [LinearMap.map_sum₂, Complex.re_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [term i _ ?_, Complex.ofReal_re]
    simp only [p, map_sum, map_smul, basis, inner_sum, inner_smul_right,
      orthonormal_iff_ite.mp (hilbertBasis E).orthonormal]
    simp [hi]
  have sp : Summable p := by
    refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp se (a * ε^2) (by positivity)
    refine ⟨s, fun t ht => lt_of_pow_lt_pow_left₀ 2 hε.le ((mul_lt_mul_iff_right₀ ha).mp ?_)⟩
    exact (low _).trans_lt (by rw [finite]; exact (le_abs_self _).trans_lt (hs t ht))
  have same : J (∑' i, p i) = J z := by
    apply (sp.hasSum.mapL J).unique
    exact ((hilbertBasis E).hasSum_repr (J z)).congr_fun fun i => by
      simp only [HilbertBasis.repr_apply_apply, coeff, p, map_smul, basis]
  have pos (x) := (mul_nonneg ha.le (sq_nonneg _)).trans (low x)
  let B := (A z).mkContinuous (D * ‖z‖) (hermitian_bounded A symm pos hD.le high z)
  have sum : HasSum e (A z z).re := by
    have heq : A z (∑' i, p i) = A z z := by rw [eval, eval, shiftedFormFn, shiftedFormFn, same]
    have h := Complex.hasSum_re (sp.hasSum.mapL B)
    change HasSum (fun i => (A z (p i)).re) (A z (∑' i, p i)).re at h
    rw [heq] at h
    exact h.congr_fun fun i => by rw [← symm, term i z (coeff i), Complex.conj_re, Complex.ofReal_re]
  rw [diag, MeasurableEigen.form_congr_ae L v κ hz' hz',
    MeasurableEigen.inner2_congr_ae hz' hz'] at sum
  convert sum.sub ((canonical_parseval E hψ.1).mul_left C) using 1
  · funext i
    dsimp [e, c]
    ring
  · ring

end ThermalCrystals.Uniqueness

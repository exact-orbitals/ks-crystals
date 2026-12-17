import ThermalCrystals.Uniqueness.GibbsFormBounds
import ThermalCrystals.L2PotentialEstimate
import ThermalCrystals.SubcriticalFormDomain
import ThermalCrystals.KatoLp

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ThermalCrystals.Uniqueness

/-- The same arbitrarily small relative bound works for all reduced quasi-momenta.
The potential and the lattice are fixed before ε and the orbital are chosen. -/
theorem l2_bloch_form_bound (L : Lattice) {v : Cell → ℝ} (hv : MemLp v 2 μcell)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
      Integrable (fun x => |v x| * ‖f x‖^2) μcell ∧
      (∫ x, |v x| * ‖f x‖^2 ∂μcell) ≤ ε * (kinForm L κ f f).re + C * (∫ x, ‖f x‖^2 ∂μcell) := by
  obtain ⟨S,hS,emb⟩ := fourier_h1_lpNorm_four
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  let δ := ε*c/S^2
  have hδ : 0 < δ := div_pos (mul_pos hε hc) (sq_pos_of_pos hS)
  have hd : δ*S^2 = ε*c := div_mul_cancel₀ _ (pow_ne_zero _ hS.ne')
  obtain ⟨M,hM,pot⟩ := l2_potential_epsilon hv hδ
  refine ⟨M+7*ε*c,by positivity,?_⟩
  intro κ hκ f hf
  let H := ∑' n : Fin 3 → ℤ, (1 + ∑ i, (n i : ℝ)^2) * ‖coeff f n‖^2
  let N := ∫ x, ‖f x‖^2 ∂μcell
  have hH : 0 ≤ H := tsum_nonneg fun _ => by positivity
  obtain ⟨h4,he⟩ := emb f hf
  obtain ⟨hi,hp⟩ := pot hf.1 h4
  refine ⟨hi,hp.trans ?_⟩
  have sq : (lpNorm f 4 μcell)^2 ≤ S^2 * H := calc
    _ ≤ (S * Real.sqrt H)^2 := pow_le_pow_left₀ lpNorm_nonneg he _
    _ = _ := by rw [mul_pow, Real.sq_sqrt hH]
  have small := mul_le_mul_of_nonneg_left sq hδ.le
  rw [← mul_assoc,hd] at small
  have kin := mul_le_mul_of_nonneg_left (kinetic_h1_coercive L hκ hf) hε.le
  change ε * (c*H) ≤ ε * ((kinForm L κ f f).re + 7*c*N) at kin
  change δ*(lpNorm f 4 μcell)^2 + M*N ≤ ε*(kinForm L κ f f).re + (M+7*ε*c)*N
  linarith

/-- An L² potential supplies the Gibbs comparison estimates with no Euclidean Kato
form theorem. The Kato-class membership itself follows from the periodic L² embedding. -/
theorem GibbsFormBounds.of_memLp_two {L : Lattice} {v : Cell → ℝ} (hv : MemLp v 2 μcell) :
    GibbsFormBounds L v := by
  have hk := kato_of_memLp L (s := 2) (by norm_num) (by simpa using hv)
  obtain ⟨D,hD,bound⟩ := l2_bloch_form_bound L hv (ε := 1/2) (by norm_num)
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  let C := D + 7*c/2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have coerc (κ) (hκ : κ ∈ BZ) (f : Cell → ℂ) (hf : FormDom v f) :
      c/2 * (∑' n : Fin 3 → ℤ, (1 + ∑ i, (n i : ℝ)^2) * ‖coeff f n‖^2) -
        C * (∫ x, ‖f x‖^2 ∂μcell) ≤ (form L v κ f f).re := by
    obtain ⟨hi,eqn⟩ := form_self_re L v κ hv.aestronglyMeasurable hf
    have neg := integral_mono_ae hf.2.neg hi (Eventually.of_forall fun x => by
      change -(|v x| * ‖f x‖^2) ≤ v x * ‖f x‖^2
      nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (v x)) (sq_nonneg ‖f x‖)])
    simp only [Pi.neg_apply, integral_neg] at neg
    have small := (bound κ hκ f hf.1).2
    have free := kinetic_h1_coercive L hκ hf.1
    rw [eqn]
    dsimp only [C,c] at *
    linarith
  have lower (κ) (hκ : κ ∈ BZ) (f : Cell → ℂ) (hf : FormDom v f) :
      -C * (inner2 f f).re ≤ (form L v κ f f).re := by
    rw [inner2_self_re hf.1.1]
    have hh := coerc κ hκ f hf
    have hn : 0 ≤ ∑' n : Fin 3 → ℤ, (1 + ∑ i, (n i : ℝ)^2) * ‖coeff f n‖^2 :=
      tsum_nonneg fun _ => by positivity
    nlinarith [mul_nonneg (half_pos hc).le hn]
  refine ⟨hk,⟨C,hC,lower⟩,?_⟩
  intro κ hκ E β hβ μ
  apply fd_spectral_summability E.ε hβ μ C hC
  · intro i
    have hh := lower κ hκ _ (E.eigen i).1
    rw [(E.eigen i).2 _ (E.eigen i).1, E.orthonormal i i, ite_eq_left rfl,
      mul_one, Complex.ofReal_re, Complex.one_re, mul_one] at hh
    exact hh
  · intro t ht
    exact (canonical_heat_trace E (half_pos hc) (coerc κ hκ) ht).1

end ThermalCrystals.Uniqueness

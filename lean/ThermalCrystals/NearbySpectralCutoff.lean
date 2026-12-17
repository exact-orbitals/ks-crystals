import ThermalCrystals.GammaVariational
import ThermalCrystals.PassageDensity

/-! Finite low-energy projection for the near-Γ mass estimate. The trial, the
projection and the occupation density all use the same canonical eigenbasis and
normalized cell Haar measure. -/

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.NearbyCutoff
open ThermalCrystals.Uniqueness

variable {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}

theorem finite_lowModes (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hs : Summable fun i => fd β μ (E.ε i)) : {i | E.ε i ≤ e+1}.Finite := by
  have hp := (ENNReal.ofReal_pos.mpr (fd_pos β μ (e+1))).ne'
  exact (ENNReal.finite_const_le_of_tsum_ne_top hs.tsum_ofReal_ne_top hp).subset
    (fun i hi => ENNReal.ofReal_le_ofReal ((fd_strictAnti hβ μ).antitone hi))

def lowModes (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hs : Summable fun i => fd β μ (E.ε i)) : Finset ℕ :=
  (finite_lowModes E β μ e hβ hs).toFinset

@[simp] theorem mem_lowModes (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hs : Summable fun i => fd β μ (E.ε i)) (i : ℕ) :
    i ∈ lowModes E β μ e hβ hs ↔ E.ε i ≤ e+1 := Set.Finite.mem_toFinset _

def project (E : Eigenbasis L v κ) (S : Finset ℕ) (g : Cell → ℂ) (x : Cell) : ℂ :=
  ∑ i ∈ S, inner2 (E.φ i) g * E.φ i x

theorem project_memLp (E : Eigenbasis L v κ) (S : Finset ℕ) (g : Cell → ℂ) :
    MemLp (project E S g) 2 μcell := by
  exact memLp_finsetSum S (f := fun i x => inner2 (E.φ i) g * E.φ i x) (fun i _ => (E.memL2 i).const_smul (inner2 (E.φ i) g))

/-- Pointwise spectral Cauchy for the finite projection onto the actual low levels. -/
theorem fd_projection_le (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hfd : Summable fun i => fd β μ (E.ε i)) {g : Cell → ℂ} (hg : MemLp g 2 μcell)
    (hn : (inner2 g g).re = 1) (x : Cell)
    (hx : Summable fun i => fd β μ (E.ε i) * ‖E.φ i x‖^2) :
    fd β μ (e+1) * ‖project E (lowModes E β μ e hβ hfd) g x‖^2 ≤ fibreDensity β μ E x := by
  let S := lowModes E β μ e hβ hfd
  let c := fun i => inner2 (E.φ i) g
  have hc : (∑ i ∈ S, ‖c i‖^2) ≤ 1 := by
    have h := canonical_parseval E hg
    exact (h.summable.sum_le_tsum S (fun i _ => sq_nonneg _)).trans_eq (h.tsum_eq.trans hn)
  have hp : ‖project E S g x‖^2 ≤ ∑ i ∈ S, ‖E.φ i x‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i => c i * E.φ i x)) 2
    simp only [norm_mul] at h
    refine h.trans ((Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖c i‖) (fun i => ‖E.φ i x‖)).trans ?_)
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc
  apply (mul_le_mul_of_nonneg_left hp (fd_pos _ _ _).le).trans
  rw [Finset.mul_sum]
  apply le_trans _ (hx.sum_le_tsum S (fun i _ => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)))
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    ((fd_strictAnti hβ μ).antitone ((mem_lowModes E β μ e hβ hfd i).mp hi)) (sq_nonneg _)

theorem inner_project (E : Eigenbasis L v κ) (S : Finset ℕ) (g : Cell → ℂ) (i : ℕ) :
    inner2 (E.φ i) (project E S g) = if i ∈ S then inner2 (E.φ i) g else 0 := by
  classical
  let c := fun j => inner2 (E.φ j) g
  calc
    _ = ∫ x, ∑ j ∈ S, c j * (conj (E.φ i x) * E.φ j x) ∂μcell := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [project, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [c]; ring
    _ = ∑ j ∈ S, c j * inner2 (E.φ i) (E.φ j) := by
      rw [integral_finsetSum S (fun j _ => (inner2_pair_integrable (E.memL2 i) (E.memL2 j)).const_mul (c j))]
      simp only [integral_const_mul,inner2]
    _ = _ := by simp [E.orthonormal, c, mul_ite]

/-- Off the cutoff the energy gap is at least one. Parseval transfers the signed
spectral first moment to the squared error of the raw periodic representatives. -/
theorem projection_tail_le (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hfd : Summable fun i => fd β μ (E.ε i)) {g : Cell → ℂ} (hg : MemLp g 2 μcell)
    (hlow : ∀ i, e ≤ E.ε i)
    (hs : Summable fun i => (E.ε i-e) * ‖inner2 (E.φ i) g‖^2) :
    (∫ x, ‖g x - project E (lowModes E β μ e hβ hfd) g x‖^2 ∂μcell) ≤
      ∑' i, (E.ε i-e) * ‖inner2 (E.φ i) g‖^2 := by
  let S := lowModes E β μ e hβ hfd
  let p := project E S g
  have hp : MemLp p 2 μcell := project_memLp E S g
  have hr : MemLp (g-p) 2 μcell := hg.sub hp
  have h := canonical_parseval E hr
  rw [inner2_self_re hr] at h
  change (∫ x, ‖(g-p) x‖^2 ∂μcell) ≤ _
  rw [← h.tsum_eq]
  apply h.summable.tsum_le_tsum _ hs
  intro i
  have he : inner2 (E.φ i) (g-p) = inner2 (E.φ i) g - inner2 (E.φ i) p := by
    unfold inner2
    simp only [Pi.sub_apply,mul_sub]
    exact integral_sub (inner2_pair_integrable (E.memL2 i) hg) (inner2_pair_integrable (E.memL2 i) hp)
  rw [he,show inner2 (E.φ i) p = _ from inner_project E S g i]
  by_cases hi : i ∈ S
  · simp only [hi,ite_true,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sub_nonneg.mpr (hlow i)) (sq_nonneg _)
  · simp only [hi,ite_false,sub_zero]
    have hgap : 1 ≤ E.ε i-e := by
      have hnot : ¬ E.ε i ≤ e+1 := fun hle => hi ((mem_lowModes E β μ e hβ hfd i).mpr hle)
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) hgap

/-- Setwise mass comparison on the normalized primitive cell. -/
theorem setMass_le (E : Eigenbasis L v κ) (β μ e : ℝ) (hβ : 0 < β)
    (hfd : Summable fun i => fd β μ (E.ε i)) {g : Cell → ℂ} (hg : MemLp g 2 μcell)
    (hn : (inner2 g g).re = 1) (hlow : ∀ i, e ≤ E.ε i)
    (hs : Summable fun i => (E.ε i-e) * ‖inner2 (E.φ i) g‖^2) {K : ℝ}
    (henergy : (∑' i, (E.ε i-e) * ‖inner2 (E.φ i) g‖^2) ≤ K)
    (hd : Integrable (fibreDensity β μ E) μcell)
    (hpoint : ∀ x, Summable fun i => fd β μ (E.ε i) * ‖E.φ i x‖^2) (A : Set Cell) :
    (∫ x in A, ‖g x‖^2 ∂μcell) ≤ (2 / fd β μ (e+1)) * (∫ x in A, fibreDensity β μ E x ∂μcell) + 2*K := by
  let p := project E (lowModes E β μ e hβ hfd) g
  have hp : MemLp p 2 μcell := project_memLp E _ _
  have hr : MemLp (g-p) 2 μcell := hg.sub hp
  have hir := hr.integrable_norm_pow (by decide : 2 ≠ 0)
  have hfdpos := fd_pos β μ (e+1)
  have hbound (x : Cell) : ‖g x‖^2 ≤ (2 / fd β μ (e+1))*fibreDensity β μ E x + 2*‖(g-p) x‖^2 := by
    have htri := norm_sub_le (g x - p x) (-(p x))
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
    have hc := fd_projection_le E β μ e hβ hfd hg hn x (hpoint x)
    change fd β μ (e+1) * ‖p x‖^2 ≤ _ at hc
    have hq : ‖p x‖^2 ≤ fibreDensity β μ E x / fd β μ (e+1) :=
      (le_div_iff₀ hfdpos).2 (by rwa [mul_comm])
    change _ ≤ _ + 2 * ‖g x-p x‖^2
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [show 2 / fd β μ (e+1) * fibreDensity β μ E x = 2 * (fibreDensity β μ E x / fd β μ (e+1)) by ring]
    nlinarith [sq_nonneg (‖g x-p x‖-‖p x‖)]
  have hsplit := integral_mono (μ := μcell.restrict A) (hg.integrable_norm_pow (by decide)).integrableOn
    (((hd.const_mul _).add (hir.const_mul 2)).integrableOn) hbound
  simp only [Pi.add_apply] at hsplit
  rw [integral_add (hd.const_mul _).integrableOn (hir.const_mul 2).integrableOn,integral_const_mul,integral_const_mul] at hsplit
  have hres : (∫ x in A, ‖(g-p) x‖^2 ∂μcell) ≤ K :=
    (setIntegral_le_integral hir (Eventually.of_forall fun _ => sq_nonneg _)).trans
      ((projection_tail_le E β μ e hβ hfd hg hlow hs).trans henergy)
  linarith

end ThermalCrystals.NearbyCutoff

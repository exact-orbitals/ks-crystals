import ThermalCrystals.Ground.EigenRegularity
import ThermalCrystals.Ground.GroundBathtub
import ThermalCrystals.Uniqueness.Fourier

/-!
# The potential difference acts on the occupied space of one fibre

In a fibre where
the occupation of `v` has the block structure of `w` (`ground_block_forcing`):

* every occupied `v` orbital lies in the finite span of the `w` levels `≤ μ'`;
* every `w` level `< μ'` lies in the span of the occupied `v` orbitals.

Testing both weak equations on plane waves then gives, for each occupied orbital,
`(w - v) φᵢ = ∑ₗ Mᵢₗ φₗ` almost everywhere, a finite matrix identity on the occupied
orbitals. Only integrability of both potentials is used.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section
namespace ThermalCrystals.Ground

open Uniqueness

theorem integrable_mFourier_mul {f : Cell → ℂ} (hf : Integrable f μcell) (n : Fin 3 → ℤ) :
    Integrable (fun θ => UnitAddTorus.mFourier n θ * f θ) μcell :=
  hf.bdd_mul (UnitAddTorus.mFourier n).continuous.aestronglyMeasurable
    (.of_forall fun x => (norm_mFourier_apply n x).le)

theorem coeff_sub_int {f g : Cell → ℂ} (hf : Integrable f μcell) (hg : Integrable g μcell)
    (n : Fin 3 → ℤ) : coeff (fun θ => f θ - g θ) n = coeff f n - coeff g n := by
  unfold coeff
  simp only [mul_sub]
  exact integral_sub (integrable_mFourier_mul hf _) (integrable_mFourier_mul hg _)

theorem coeff_smul_int (c : ℂ) (f : Cell → ℂ) (n : Fin 3 → ℤ) :
    coeff (fun θ => c * f θ) n = c * coeff f n := by
  unfold coeff
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem coeff_sum_int {ι : Type*} (s : Finset ι) (f : ι → Cell → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) μcell) (n : Fin 3 → ℤ) :
    coeff (fun θ => ∑ i ∈ s, f i θ) n = ∑ i ∈ s, coeff (f i) n := by
  unfold coeff
  simp only [Finset.mul_sum]
  exact integral_finsetSum s fun i hi => integrable_mFourier_mul (hf i hi) _

theorem inner2_sub_right {f g h : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell)
    (hh : MemLp h 2 μcell) : inner2 f (fun x => g x - h x) = inner2 f g - inner2 f h := by
  unfold inner2
  simp only [mul_sub]
  exact integral_sub (inner2_pair_integrable hf hg) (inner2_pair_integrable hf hh)

theorem inner2_sum_right {ι : Type*} (s : Finset ι) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (g : ι → Cell → ℂ) (hg : ∀ i ∈ s, MemLp (g i) 2 μcell) :
    inner2 f (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, inner2 f (g i) := by
  unfold inner2
  simp only [Finset.mul_sum]
  exact integral_finsetSum s fun i hi => inner2_pair_integrable hf (hg i hi)

theorem inner2_smul_right (c : ℂ) (f g : Cell → ℂ) :
    inner2 f (fun x => c * g x) = c * inner2 f g := by
  unfold inner2
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem memLp_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → Cell → ℂ)
    (hg : ∀ i ∈ s, MemLp (g i) 2 μcell) : MemLp (fun x => ∑ i ∈ s, c i * g i x) 2 μcell := by
  have := memLp_finsetSum' s fun i hi => (hg i hi).const_mul (c i)
  convert this using 1
  funext x
  simp [Finset.sum_apply]

/-- Finite expansion in a complete orthonormal eigenbasis. -/
theorem eigenbasis_expansion {L : Lattice} {u : Cell → ℝ} {κ : Fin 3 → ℝ}
    (B : Eigenbasis L u κ) {g : Cell → ℂ} (hg : MemLp g 2 μcell) (T : Finset ℕ)
    (hT : ∀ k, k ∉ T → inner2 (B.φ k) g = 0) :
    g =ᵐ[μcell] fun x => ∑ k ∈ T, inner2 (B.φ k) g * B.φ k x := by
  have hs := memLp_sum T (fun k => inner2 (B.φ k) g) B.φ fun k _ => B.memL2 k
  have h := B.complete _ (hg.sub hs) (fun m => ?_)
  · filter_upwards [h] with x hx
    exact sub_eq_zero.mp hx
  · rw [show (g - fun x => ∑ k ∈ T, inner2 (B.φ k) g * B.φ k x) =
      fun x => g x - ∑ k ∈ T, inner2 (B.φ k) g * B.φ k x from rfl,
      inner2_sub_right (B.memL2 m) hg hs,
      inner2_sum_right T (B.memL2 m) _ fun k _ => (B.memL2 k).const_mul _]
    simp only [inner2_smul_right, B.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    by_cases hm : m ∈ T
    · simp [hm]
    · simp [hm, hT m hm]

theorem overlap_symm' {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) (j i : ℕ) :
    overlap (hilbertBasis F) (hilbertBasis E) j i = ‖inner2 (E.φ i) (F.φ j)‖ ^ 2 := by
  rw [← overlap_inner2 E F i j]
  unfold overlap
  rw [norm_inner_symm]

/-- The finite matrix identity in one fibre. -/
theorem fibre_matrix_identity {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) {μ' : ℝ} (a : ℕ → ℝ)
    (hv : Integrable v μcell) (hw : Integrable w μcell)
    (hEw : ∀ i, FormDom w (E.φ i))
    (O J : Finset ℕ) (hO : ∀ i, i ∈ O ↔ 0 < a i) (hJ : ∀ j, j ∈ J ↔ F.ε j ≤ μ')
    (ha : ∀ i, 0 ≤ a i)
    (hforce : ∀ j i, overlap (hilbertBasis F) (hilbertBasis E) j i ≠ 0 →
      (F.ε j < μ' → a i = 2) ∧ (μ' < F.ε j → a i = 0)) :
    ∃ M : ℕ → ℕ → ℂ, ∀ i ∈ O, (fun x => ((w x - v x : ℝ) : ℂ) * E.φ i x) =ᵐ[μcell]
      fun x => ∑ l ∈ O, M i l * E.φ l x := by
  classical
  let J' := J.filter fun j => F.ε j < μ'
  -- coefficients of occupied orbitals in the `w` basis
  have hc0 : ∀ i ∈ O, ∀ j, j ∉ J → inner2 (F.φ j) (E.φ i) = 0 := by
    intro i hi j hj
    have hlt : μ' < F.ε j := lt_of_not_ge fun h => hj ((hJ j).mpr h)
    by_contra hne
    have hov : overlap (hilbertBasis F) (hilbertBasis E) j i ≠ 0 := by
      rw [overlap_inner2 F E j i]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have := (hforce j i hov).2 hlt
    have := (hO i).mp hi
    linarith
  -- coefficients of the lower `w` levels in the `v` basis
  have hd0 : ∀ j ∈ J', ∀ l, l ∉ O → inner2 (E.φ l) (F.φ j) = 0 := by
    intro j hj l hl
    have hlt : F.ε j < μ' := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hov : overlap (hilbertBasis F) (hilbertBasis E) j l ≠ 0 := by
      rw [overlap_symm' E F j l]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have h2 := (hforce j l hov).1 hlt
    exact hl ((hO l).mpr (by linarith))
  let c : ℕ → ℕ → ℂ := fun i j => inner2 (F.φ j) (E.φ i)
  let d : ℕ → ℕ → ℂ := fun j l => inner2 (E.φ l) (F.φ j)
  have hexpE : ∀ i ∈ O, E.φ i =ᵐ[μcell] fun x => ∑ j ∈ J, c i j * F.φ j x :=
    fun i hi => eigenbasis_expansion F (E.memL2 i) J (hc0 i hi)
  have hexpF : ∀ j ∈ J', F.φ j =ᵐ[μcell] fun x => ∑ l ∈ O, d j l * E.φ l x :=
    fun j hj => eigenbasis_expansion E (F.memL2 j) O (hd0 j hj)
  let M : ℕ → ℕ → ℂ := fun i l =>
    (∑ j ∈ J', c i j * ((F.ε j : ℂ) - μ') * d j l) +
      if l = i then ((μ' : ℂ) - E.ε i) else 0
  refine ⟨M, fun i hi => ?_⟩
  -- integrability
  have hint {u : Cell → ℝ} (hu : Integrable u μcell) {g : Cell → ℂ} (hg : FormDom u g) :
      Integrable (fun x => g x * (u x : ℂ)) μcell := by
    refine ((hu.norm.add hg.2).div_const 2).mono'
      (hg.1.1.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hu.aestronglyMeasurable)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    change ‖g x‖ * |u x| ≤ (‖u x‖ + |u x| * ‖g x‖ ^ 2) / 2
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u x), sq_nonneg (‖g x‖ - 1), norm_nonneg (g x)]
  have hL1 {g : Cell → ℂ} (hg : MemLp g 2 μcell) : Integrable g μcell :=
    hg.integrable one_le_two
  let R : Cell → ℂ := fun x => ∑ l ∈ O, M i l * E.φ l x
  have hR : MemLp R 2 μcell := memLp_sum O (M i) E.φ fun l _ => E.memL2 l
  have hiEw := hint hw (hEw i)
  have hiEv := hint hv (E.eigen i).1
  let h : Cell → ℂ := fun x => (E.φ i x * (w x : ℂ) - E.φ i x * (v x : ℂ)) - R x
  have hhi : Integrable h μcell := (hiEw.sub hiEv).sub (hL1 hR)
  have hz : ∀ n, coeff h n = 0 := by
    intro n
    have hEwexp : (fun x => E.φ i x * (w x : ℂ)) =ᵐ[μcell]
        fun x => ∑ j ∈ J, c i j * (F.φ j x * (w x : ℂ)) := by
      filter_upwards [hexpE i hi] with x hx
      rw [hx, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hcEw : coeff (fun x => E.φ i x * (w x : ℂ)) n =
        ∑ j ∈ J, c i j * coeff (fun x => F.φ j x * (w x : ℂ)) n := by
      rw [coeff_congr_ae hEwexp, coeff_sum_int J _ (fun j _ => (hint hw (F.eigen j).1).const_mul _)]
      exact Finset.sum_congr rfl fun j _ => coeff_smul_int _ _ n
    have hcE : coeff (E.φ i) n = ∑ j ∈ J, c i j * coeff (F.φ j) n := by
      rw [coeff_congr_ae (hexpE i hi), coeff_sum_int J _ (fun j _ => (hL1 (F.memL2 j)).const_mul _)]
      exact Finset.sum_congr rfl fun j _ => coeff_smul_int _ _ n
    have hcF : ∀ j ∈ J', coeff (F.φ j) n = ∑ l ∈ O, d j l * coeff (E.φ l) n := by
      intro j hj
      rw [coeff_congr_ae (hexpF j hj), coeff_sum_int O _ (fun l _ => (hL1 (E.memL2 l)).const_mul _)]
      exact Finset.sum_congr rfl fun l _ => coeff_smul_int _ _ n
    have hcR : coeff R n = ∑ l ∈ O, M i l * coeff (E.φ l) n := by
      rw [coeff_sum_int O _ (fun l _ => (hL1 (E.memL2 l)).const_mul _)]
      exact Finset.sum_congr rfl fun l _ => coeff_smul_int _ _ n
    have hev := eigen_coeff hv (E.eigen i) n
    have hfw : ∀ j, coeff (fun x => F.φ j x * (w x : ℂ)) n =
        ((F.ε j : ℂ) - L.kin κ n) * coeff (F.φ j) n := by
      intro j
      have := eigen_coeff hw (F.eigen j) n
      linear_combination this
    have hsumM : (∑ l ∈ O, M i l * coeff (E.φ l) n) =
        (∑ j ∈ J', c i j * ((F.ε j : ℂ) - μ') * coeff (F.φ j) n) +
          ((μ' : ℂ) - E.ε i) * coeff (E.φ i) n := by
      simp only [M, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', if_pos hi]
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hcF j hj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hfilter : (∑ j ∈ J', c i j * ((F.ε j : ℂ) - μ') * coeff (F.φ j) n) =
        ∑ j ∈ J, c i j * ((F.ε j : ℂ) - μ') * coeff (F.φ j) n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      split_ifs with hlt
      · rfl
      · have : F.ε j = μ' := le_antisymm ((hJ j).mp hj) (le_of_not_gt hlt)
        simp [this]
    change coeff (fun x => (E.φ i x * (w x : ℂ) - E.φ i x * (v x : ℂ)) - R x) n = 0
    rw [coeff_sub_int (f := fun x => E.φ i x * (w x : ℂ) - E.φ i x * (v x : ℂ))
      (hiEw.sub hiEv) (hL1 hR), coeff_sub_int hiEw hiEv, hcEw, hcR, hsumM,
      hfilter]
    simp only [hfw]
    rw [show coeff (fun x => E.φ i x * (v x : ℂ)) n =
      ((E.ε i : ℂ) - L.kin κ n) * coeff (E.φ i) n by linear_combination hev, hcE]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ => by ring
  have h0 := ae_zero_of_coeff_zero hhi hz
  filter_upwards [h0] with x hx
  have : (E.φ i x * (w x : ℂ) - E.φ i x * (v x : ℂ)) - R x = 0 := hx
  push_cast
  linear_combination this

end ThermalCrystals.Ground

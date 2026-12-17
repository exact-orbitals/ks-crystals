import ThermalCrystals.Uniqueness.Tails
import ThermalCrystals.Uniqueness.Free
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

theorem overlap_raw {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (i j : ℕ) :
    overlap (hilbertBasis E) c i j = ‖inner2 (E.φ i) (c j)‖^2 := by
  rw [overlap,hilbertBasis_apply]
  change ‖inner ℂ ((E.memL2 i).toLp (E.φ i)) (c j)‖^2 = _
  have hh := raw_inner_toLp (E.memL2 i) (Lp.memLp (c j))
  rw [Lp.toLp_coeFn] at hh
  rw [hh]

theorem basis_raw_mass (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (j : ℕ) :
    (inner2 (c j) (c j)).re = 1 := by
  rw [← raw_inner_toLp (Lp.memLp (c j)) (Lp.memLp (c j)),
    Lp.toLp_coeFn,inner_self_eq_norm_sq_to_K,c.orthonormal.norm_eq_one]
  norm_num

/-- The canonical spectral comparison applies to every represented competitor
basis vector on its occupied form domain; the basis need not be an eigenbasis. -/
theorem canonical_basis_shifted_spectral {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (C : ℝ)
    (hbound : ∀ f, FormDom v f → -C*(inner2 f f).re ≤ (form L v κ f f).re)
    (j : ℕ) (hj : FormDom v (c j)) :
    Summable (fun i => overlap (hilbertBasis E) c i j*(E.ε i+C)) ∧
      (∑' i, overlap (hilbertBasis E) c i j*(E.ε i+C)) ≤
        (form L v κ (c j) (c j)).re+C := by
  have hh := canonical_semibounded_spectral_le hv E C hbound hj
  simpa only [overlap_raw,basis_raw_mass,mul_one,mul_comm] using hh

/-- A competitor may have arbitrary L2 kernel vectors: only occupied vectors
must lie in the form domain. Its finite form energy controls both the genuine
product spectral series and its value. -/
theorem canonical_basis_cross_bound {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (C μ : ℝ)
    (hbound : ∀ f, FormDom v f → -C*(inner2 f f).re ≤ (form L v κ f f).re)
    (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (htrace : Summable a)
    (hdom : ∀ j, a j ≠ 0 → FormDom v (c j))
    (hQ : Summable fun j => a j*(form L v κ (c j) (c j)).re) :
    Summable (fun p : ℕ × ℕ => overlap (hilbertBasis E) c p.1 p.2*((E.ε p.1-μ)*a p.2)) ∧
      (∑' p : ℕ × ℕ, overlap (hilbertBasis E) c p.1 p.2*((E.ε p.1-μ)*a p.2)) ≤
        (∑' j, a j*(form L v κ (c j) (c j)).re)-μ*(∑' j, a j) := by
  let P := overlap (hilbertBasis E) c
  have hP : ∀ i j, 0 ≤ P i j := overlap_nonneg _ _
  have hε (i : ℕ) : 0 ≤ E.ε i+C := by
    have hh := hbound _ (E.eigen i).1
    rw [(E.eigen i).2 _ (E.eigen i).1,E.orthonormal i i,ite_eq_left rfl,mul_one] at hh
    simp only [Complex.one_re,Complex.ofReal_re,mul_one] at hh
    linarith
  have hr (j : ℕ) : (Summable fun i => P i j*((E.ε i+C)*a j)) ∧
      (∑' i, P i j*((E.ε i+C)*a j)) ≤ a j*((form L v κ (c j) (c j)).re+C) := by
    by_cases hj : a j = 0
    · simp [hj]
    · have hh := canonical_basis_shifted_spectral hv E c C hbound j (hdom j hj)
      have hs : Summable (fun i => P i j*((E.ε i+C)*a j)) := by
        simpa only [P,mul_assoc] using hh.1.mul_right (a j)
      refine ⟨hs,?_⟩
      calc
        _ = (∑' i, P i j*(E.ε i+C))*a j := by simp_rw [← mul_assoc]; rw [tsum_mul_right]
        _ ≤ ((form L v κ (c j) (c j)).re+C)*a j := mul_le_mul_of_nonneg_right hh.2 (ha j)
        _ = _ := mul_comm _ _
  have hmajor : Summable (fun j => a j*((form L v κ (c j) (c j)).re+C)) := by
    convert hQ.add (htrace.mul_left C) using 1; funext j; ring
  have hsum : Summable (fun j => ∑' i, P i j*((E.ε i+C)*a j)) :=
    Summable.of_nonneg_of_le (fun j => tsum_nonneg fun i =>
      mul_nonneg (hP i j) (mul_nonneg (hε i) (ha j))) (fun j => (hr j).2) hmajor
  have hdouble : Summable (fun p : ℕ × ℕ => P p.1 p.2*((E.ε p.1+C)*a p.2)) := by
    have hs : Summable (fun p : ℕ × ℕ => P p.2 p.1*((E.ε p.2+C)*a p.1)) :=
      (summable_prod_of_nonneg (fun p => mul_nonneg (hP p.2 p.1)
        (mul_nonneg (hε p.2) (ha p.1)))).mpr ⟨fun j => (hr j).1,hsum⟩
    exact hs.prod_symm
  have hshift := weighted_columns P hP (overlap_column (hilbertBasis E) c)
    (htrace.mul_left (C+μ))
  have hcross : Summable (fun p : ℕ × ℕ => P p.1 p.2*((E.ε p.1-μ)*a p.2)) := by
    convert hdouble.sub hshift.1 using 1; funext p; ring
  refine ⟨hcross,?_⟩
  have hle : (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1+C)*a p.2)) ≤
      (∑' j, a j*(form L v κ (c j) (c j)).re)+C*(∑' j, a j) := by
    have hswap : (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1+C)*a p.2)) =
        ∑' j, ∑' i, P i j*((E.ε i+C)*a j) := by
      calc
        _ = ∑' p : ℕ × ℕ, P p.2 p.1*((E.ε p.2+C)*a p.1) :=
          (Equiv.prodComm ℕ ℕ).tsum_eq _
        _ = _ := hdouble.prod_symm.tsum_prod' (fun j => (hr j).1)
    rw [hswap]
    refine (hsum.tsum_le_tsum (fun j => (hr j).2) hmajor).trans_eq ?_
    have hh := hQ.tsum_add (htrace.mul_left C)
    convert hh using 1
    · congr 1; funext j; ring
    · rw [tsum_mul_left]
  have heq : (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1-μ)*a p.2)) =
      (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1+C)*a p.2))-(C+μ)*(∑' j, a j) := by
    have hh := hdouble.tsum_sub hshift.1
    have hfun : (fun p : ℕ × ℕ => P p.1 p.2*((E.ε p.1+C)*a p.2)-
        P p.1 p.2*((C+μ)*a p.2)) =
        (fun p : ℕ × ℕ => P p.1 p.2*((E.ε p.1-μ)*a p.2)) := by funext p; ring
    rw [hfun,hshift.2,tsum_mul_left] at hh
    exact hh
  change (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1-μ)*a p.2)) ≤ _
  rw [heq]
  linarith

theorem canonical_basis_gibbs_le {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) {β : ℝ} (hβ : 0 < β) (C μ : ℝ)
    (hbound : ∀ f, FormDom v f → -C*(inner2 f f).re ≤ (form L v κ f f).re)
    (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Icc 0 2) (htrace : Summable a)
    (hdom : ∀ j, a j ≠ 0 → FormDom v (c j))
    (hQ : Summable fun j => a j*(form L v κ (c j) (c j)).re)
    (hS : Summable fun j => fdEntropy (a j))
    (hG : Summable fun i => (E.ε i-μ)*fd β μ (E.ε i)-fdEntropy (fd β μ (E.ε i))/β) :
    (∑' i, ((E.ε i-μ)*fd β μ (E.ε i)-fdEntropy (fd β μ (E.ε i))/β)) ≤
      (∑' j, a j*(form L v κ (c j) (c j)).re)-μ*(∑' j, a j)-(∑' j, fdEntropy (a j))/β := by
  have hh := canonical_basis_cross_bound hv E c C μ hbound a (fun j => (ha j).1) htrace hdom hQ
  exact (gibbs_operator_le (hilbertBasis E) c hβ E.ε a ha hG hh.1 hS).trans
    (sub_le_sub_right hh.2 _)

theorem fdEntropy_nonneg_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) : 0 ≤ fdEntropy x := by
  rw [fdEntropy_eq_two_mul_binEntropy]
  exact mul_nonneg (by norm_num) (Real.binEntropy_nonneg (by linarith [hx.1]) (by linarith [hx.2]))

/-- Finite kinetic energy implies genuine entropy summability for every
occupation representation. No entropy finiteness is added to admissibility. -/
theorem finite_kinetic_entropy_partial_bound (L : Lattice) {κ : Fin 3 → ℝ}
    (E : Eigenbasis L (fun _ => 0) κ)
    (hG : Summable fun i => (E.ε i-0)*fd 1 0 (E.ε i)-fdEntropy (fd 1 0 (E.ε i))/1)
    (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (a : ℕ → ℝ)
    (ha : ∀ j, a j ∈ Icc 0 2) (_htrace : Summable a)
    (hdom : ∀ j, a j ≠ 0 → MemH1 (c j))
    (hK : Summable fun j => a j*(kinForm L κ (c j) (c j)).re) :
    ∀ s : Finset ℕ, (∑ j ∈ s, fdEntropy (a j)) ≤
      (∑' j, a j*(kinForm L κ (c j) (c j)).re)-
        (∑' i, (E.ε i*fd 1 0 (E.ε i)-
          fdEntropy (fd 1 0 (E.ε i)))) := by
  classical
  have hv : AEStronglyMeasurable (fun _ : Cell => (0 : ℝ)) μcell := aestronglyMeasurable_const
  have hb : ∀ f, FormDom (fun _ : Cell => (0 : ℝ)) f →
      -(0 : ℝ)*(inner2 f f).re ≤ (form L (fun _ => 0) κ f f).re := by
    intro f hf
    simpa only [form,Complex.ofReal_zero,zero_mul,integral_zero,add_zero,neg_zero] using
      (kinForm_self_nonneg L κ hf.1).2
  have hnK (j : ℕ) : 0 ≤ a j*(kinForm L κ (c j) (c j)).re := by
    by_cases hj : a j = 0
    · simp [hj]
    · exact mul_nonneg (ha j).1 (kinForm_self_nonneg L κ (hdom j hj)).2
  intro s
  let b : ℕ → ℝ := fun j => if j ∈ s then a j else 0
  have hab : ∀ j, b j ∈ Icc (0 : ℝ) 2 := by
    intro j
    by_cases hj : j ∈ s <;> simp [b,hj,ha j]
  have htb : Summable b := summable_of_ne_finset_zero (s := s) (by intro j hj; simp [b,hj])
  have hdb : ∀ j, b j ≠ 0 → FormDom (fun _ : Cell => (0 : ℝ)) (c j) := by
    intro j hj
    have haj : a j ≠ 0 := by intro hz; simp [b,hz] at hj
    exact ⟨hdom j haj,by simp⟩
  have hQb : Summable (fun j => b j*(form L (fun _ => 0) κ (c j) (c j)).re) :=
    summable_of_ne_finset_zero (s := s) (by intro j hj; simp [b,hj])
  have hSb : Summable (fun j => fdEntropy (b j)) :=
    summable_of_ne_finset_zero (s := s) (by intro j hj; simp [b,hj,fdEntropy])
  have hEqK : (∑' j, b j*(form L (fun _ => 0) κ (c j) (c j)).re) =
      ∑ j ∈ s, a j*(kinForm L κ (c j) (c j)).re := by
    rw [tsum_eq_sum (s := s) (by intro j hj; simp [b,hj])]
    apply Finset.sum_congr rfl
    intro j hj
    simp [b,hj,form]
  have hEqS : (∑' j, fdEntropy (b j)) = ∑ j ∈ s, fdEntropy (a j) := by
    rw [tsum_eq_sum (s := s) (by intro j hj; simp [b,hj,fdEntropy])]
    exact Finset.sum_congr rfl (fun j hj => by simp [b,hj])
  have hh := canonical_basis_gibbs_le hv E c (show 0 < (1 : ℝ) by norm_num) 0 0 hb b hab htb hdb hQb hSb hG
  rw [hEqK,hEqS] at hh
  have hk := hK.sum_le_tsum s (fun j _ => hnK j)
  simp only [zero_mul,sub_zero,div_one] at hh
  exact le_trans (by linarith : (∑ j ∈ s, fdEntropy (a j)) ≤
    (∑ j ∈ s, a j*(kinForm L κ (c j) (c j)).re)-
      (∑' i, (E.ε i*fd 1 0 (E.ε i)-fdEntropy (fd 1 0 (E.ε i)))))
    (sub_le_sub_right hk _)

/-- Finite kinetic energy supplies entropy finiteness rather than assuming it. -/
theorem finite_kinetic_entropy_summable (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (a : ℕ → ℝ)
    (ha : ∀ j, a j ∈ Icc 0 2) (htrace : Summable a)
    (hdom : ∀ j, a j ≠ 0 → MemH1 (c j))
    (hK : Summable fun j => a j*(kinForm L κ (c j) (c j)).re) :
    Summable (fun j => fdEntropy (a j)) :=
  summable_of_sum_le (fun j => fdEntropy_nonneg_of_mem (ha j))
    (finite_kinetic_entropy_partial_bound L (freeEigenbasis L κ)
      (by simpa only [sub_zero,div_one] using
        free_grand_potential_summable L (show 0 < (1 : ℝ) by norm_num) hκ)
      c a ha htrace hdom hK)
end ThermalCrystals.Uniqueness

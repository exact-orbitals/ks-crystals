module

public import ThermalCrystals.DensityMatrixKinetic

/-! The kinetic energy of a density matrix is at least the sum of its decreasing occupations times
the increasing free kinetic levels (Ky Fan). -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ThermalCrystals.OperatorLayerMajorization
open DensityMatrix

/-- Filling the first k positions maximizes the weighted sum of a decreasing nonnegative
summable sequence against weights in [0,1] of total mass at most k. -/
theorem weighted_sum_le_prefix {n p : ℕ → ℝ} (hn : Summable n) (hn0 : ∀ i, 0 ≤ n i)
    (hanti : Antitone n) (hp : Summable p) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (k : ℕ) (hpk : ∑' i, p i ≤ (k : ℝ)) :
    (∑' i, n i * p i) ≤ ∑ i ∈ Finset.range k, n i := by
  have hnp : Summable (fun i => n i * p i) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hn0 i) (hp0 i))
    (fun i => by nlinarith [hn0 i, hp1 i]) hn
  let q : ℕ → ℝ := fun i => if i < k then n i - n k else 0
  have hq : Summable q := summable_of_ne_finset_zero (s := Finset.range k) (fun i hi => by
    have hi' : ¬ i < k := by simpa only [Finset.mem_range] using hi
    simp [q, hi'])
  have hsumq : (∑' i, q i) = (∑ i ∈ Finset.range k, n i) - (k : ℝ) * n k := by
    rw [tsum_eq_sum (s := Finset.range k) (fun i hi => by
      have hi' : ¬ i < k := by simpa only [Finset.mem_range] using hi
      simp [q, hi'])]
    have he : (∑ i ∈ Finset.range k, q i) = ∑ i ∈ Finset.range k, (n i - n k) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [q, Finset.mem_range.mp hi]
    rw [he, Finset.sum_sub_distrib]
    simp
  have hpt (i : ℕ) : n i * p i ≤ q i + n k * p i := by
    by_cases hi : i < k
    · have hni := hanti hi.le
      have hm := mul_le_mul_of_nonneg_left (hp1 i) (sub_nonneg.mpr hni)
      simp only [q, ite_eq_left hi]
      nlinarith
    · have hni := hanti (Nat.le_of_not_gt hi)
      have hm := mul_le_mul_of_nonneg_right hni (hp0 i)
      simp only [q, ite_eq_right hi, zero_add]
      exact hm
  have hsum := hnp.tsum_le_tsum hpt (hq.add (hp.mul_left (n k)))
  rw [hq.tsum_add (hp.mul_left (n k)), hsumq, tsum_mul_left] at hsum
  have hb := mul_le_mul_of_nonneg_left hpk (hn0 k)
  nlinarith

/-- If the partial sums of `u` are at most those of `v`, then the same holds for the sums weighted
by a decreasing nonnegative `w`. -/
theorem cumulative_weighted_prefix_le (u v w : ℕ → ℝ) (N : ℕ) (hw : Antitone w)
    (hw0 : ∀ i < N, 0 ≤ w i)
    (hpre : ∀ k ≤ N, (∑ i ∈ Finset.range k, u i) ≤ ∑ i ∈ Finset.range k, v i) :
    (∑ i ∈ Finset.range N, w i * u i) ≤ ∑ i ∈ Finset.range N, w i * v i := by
  by_cases hN : N = 0
  · simp [hN]
  have hG (k : ℕ) (hk : k ≤ N) : 0 ≤ ∑ i ∈ Finset.range k, (v i - u i) := by
    rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (hpre k hk)
  have hfirst : 0 ≤ w (N - 1) * ∑ i ∈ Finset.range N, (v i - u i) :=
    mul_nonneg (hw0 _ (Nat.sub_lt (Nat.pos_of_ne_zero hN) (by norm_num))) (hG N le_rfl)
  have hlast : (∑ i ∈ Finset.range (N - 1), (w (i + 1) - w i) *
      ∑ j ∈ Finset.range (i + 1), (v j - u j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hi' : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw (Nat.le_succ i))) (hG _ hi')
  have he := Finset.sum_range_by_parts w (fun i => v i - u i) N
  simp only [smul_eq_mul] at he
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range N, w i * (v i - u i) := by
    rw [he]
    exact sub_nonneg.mpr (hlast.trans hfirst)
  simp_rw [mul_sub] at hnonneg
  rw [Finset.sum_sub_distrib] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- The occupations of `k` plane waves add up to at most the sum of the `k` largest occupations of
the orbitals (Ky Fan). -/
theorem mode_mass_le_prefix (γ : DensityMatrix) (hanti : Antitone γ.n)
    (S : Finset (Fin 3 → ℤ)) :
    (∑ m ∈ S, γ.modeOccupation m) ≤ ∑ i ∈ Finset.range S.card, γ.n i := by
  classical
  let p : ℕ → ℝ := fun i => ∑ m ∈ S, ‖coeff (γ.φ i) m‖ ^ 2
  have hcol (m : Fin 3 → ℤ) : Summable (fun i => ‖coeff (γ.φ i) m‖ ^ 2) ∧
      (∑' i, ‖coeff (γ.φ i) m‖ ^ 2) ≤ 1 := by
    let e : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d := Fin 3)) m
    have he (i : ℕ) : ‖coeff (γ.φ i) m‖ ^ 2 = ‖inner ℂ (γ.vector i) e‖ ^ 2 := by
      rw [γ.coeff_eq_inner_vector, norm_inner_symm]
    have hn : ‖e‖ = 1 := (UnitAddTorus.mFourierBasis (d := Fin 3)).orthonormal.norm_eq_one m
    refine ⟨?_, ?_⟩
    · simpa only [he] using γ.orthonormal_vector.inner_products_summable e
    · simpa only [he, hn, one_pow] using γ.orthonormal_vector.tsum_inner_products_le e
  have hp : Summable p := by
    dsimp only [p]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert m S hm ih => simpa only [Finset.sum_insert hm] using (hcol m).1.add ih
  have hp0 (i : ℕ) : 0 ≤ p i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp1 (i : ℕ) : p i ≤ 1 := by
    have hs := parseval (γ.memL2 i)
    have ht := hs.tsum_eq
    rw [γ.orbital_integral_norm_sq] at ht
    exact (hs.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq ht
  have hsum : (∑' i, p i) ≤ (S.card : ℝ) := by
    rw [show (∑' i, p i) = ∑ m ∈ S, ∑' i, ‖coeff (γ.φ i) m‖ ^ 2 from
      Summable.tsum_finsetSum (fun m _ => (hcol m).1)]
    exact (Finset.sum_le_sum (fun m _ => (hcol m).2)).trans_eq (by simp)
  have hbound := weighted_sum_le_prefix γ.trace_summable γ.occ_nonneg hanti hp hp0 hp1 S.card hsum
  have he : (∑' i, γ.n i * p i) = ∑ m ∈ S, γ.modeOccupation m := by
    simp only [p, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun m _ => γ.mode_summable m)]
    apply Finset.sum_congr rfl
    intro m _
    exact (γ.modeOccupation_eq m).symm
  rwa [he] at hbound

lemma summable_of_ofReal_tsum_lt_top {α : Type*} {f : α → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf : (∑' i, ENNReal.ofReal (f i)) < ⊤) : Summable f := by
  lift f to (α → NNReal) using hf0
  simp only [ENNReal.ofReal_coe_nnreal] at hf
  exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hf.ne)

/-- The occupations of the plane waves add up to the trace. -/
theorem mode_traceENN (γ : DensityMatrix) :
    (∑' m, ENNReal.ofReal (γ.modeOccupation m)) = ENNReal.ofReal γ.trace := by
  calc
    _ = ∑' m, ∑' i, ENNReal.ofReal (γ.n i * ‖coeff (γ.φ i) m‖ ^ 2) := by
      apply tsum_congr
      intro m
      rw [γ.modeOccupation_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) (γ.mode_summable m)]
    _ = ∑' i, ∑' m, ENNReal.ofReal (γ.n i * ‖coeff (γ.φ i) m‖ ^ 2) := tsum_comm
    _ = ∑' i, ENNReal.ofReal (γ.n i) := by
      apply tsum_congr
      intro i
      have hs := parseval (γ.memL2 i)
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) (hs.summable.mul_left _),
        tsum_mul_left, hs.tsum_eq, γ.orbital_integral_norm_sq, mul_one]
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg γ.occ_nonneg γ.trace_summable).symm

theorem mode_trace_summable (γ : DensityMatrix) : Summable γ.modeOccupation :=
  summable_of_ofReal_tsum_lt_top γ.modeOccupation_nonneg (by rw [mode_traceENN]; exact ENNReal.ofReal_lt_top)

theorem mode_trace (γ : DensityMatrix) : (∑' m, γ.modeOccupation m) = γ.trace := by
  have he := mode_traceENN γ
  rw [← ENNReal.ofReal_tsum_of_nonneg γ.modeOccupation_nonneg (mode_trace_summable γ)] at he
  have ht := congrArg ENNReal.toReal he
  have hn : 0 ≤ γ.trace := tsum_nonneg γ.occ_nonneg
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg γ.modeOccupation_nonneg),
    ENNReal.toReal_ofReal hn] using ht

/-- For finite kinetic energy, the kinetic energies of the plane waves weighted by their
occupations are summable. -/
theorem kinetic_modes_summable (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ)
    (hT : γ.FiniteKinetic L κ) : Summable (fun m => L.kin κ m * γ.modeOccupation m) := by
  apply summable_of_ofReal_tsum_lt_top (fun m => mul_nonneg (kin_nonneg L κ m) (γ.modeOccupation_nonneg m))
  rw [← γ.kineticENN_eq_modes]
  exact hT

theorem kineticEnergy_eq_modes (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ)
    (hT : γ.FiniteKinetic L κ) : γ.kineticEnergy L κ hT = ∑' m, L.kin κ m * γ.modeOccupation m := by
  unfold DensityMatrix.kineticEnergy
  rw [γ.kineticENN_eq_modes, ← ENNReal.ofReal_tsum_of_nonneg
    (fun m => mul_nonneg (kin_nonneg L κ m) (γ.modeOccupation_nonneg m)) (kinetic_modes_summable γ L κ hT)]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun m => mul_nonneg (kin_nonneg L κ m) (γ.modeOccupation_nonneg m))

/-- If two nonnegative sequences have the same sum and the partial sums of `d` are at most those
of `n`, then the sum of `n` weighted by an increasing nonnegative `ell` is at most that of `d`.
The sum on the left converges if the one on the right does. -/
theorem increasing_weighted_sum_le {n d ell : ℕ → ℝ}
    (hn : Summable n) (hd : Summable d) (hn0 : ∀ i, 0 ≤ n i) (hd0 : ∀ i, 0 ≤ d i)
    (hmass : (∑' i, n i) = ∑' i, d i)
    (hpre : ∀ k, (∑ i ∈ Finset.range k, d i) ≤ ∑ i ∈ Finset.range k, n i)
    (hell : Monotone ell) (hell0 : ∀ i, 0 ≤ ell i) (hE : Summable (fun i => ell i * d i)) :
    Summable (fun i => ell i * n i) ∧ (∑' i, ell i * n i) ≤ ∑' i, ell i * d i := by
  have hbound (N : ℕ) : (∑ i ∈ Finset.range N, ell i * n i) ≤ ∑' i, ell i * d i := by
    have hw : Antitone (fun i => ell N - ell i) := fun i j hij => sub_le_sub_left (hell hij) _
    have hw0 : ∀ i < N, 0 ≤ ell N - ell i := fun i hi => sub_nonneg.mpr (hell hi.le)
    have ha := cumulative_weighted_prefix_le d n (fun i => ell N - ell i) N hw hw0 (fun k _ => hpre k)
    have ha' : ell N * (∑ i ∈ Finset.range N, d i) - (∑ i ∈ Finset.range N, ell i * d i) ≤
        ell N * (∑ i ∈ Finset.range N, n i) - ∑ i ∈ Finset.range N, ell i * n i := by
      simpa only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] using ha
    let q : ℕ → ℝ := fun i => if i < N then (ell N - ell i) * d i else 0
    have hq : Summable q := summable_of_ne_finset_zero (s := Finset.range N) (fun i hi => by
      simp only [Finset.mem_range] at hi
      simp [q, hi])
    have hqsum : (∑' i, q i) = ell N * (∑ i ∈ Finset.range N, d i) -
        ∑ i ∈ Finset.range N, ell i * d i := by
      rw [tsum_eq_sum (s := Finset.range N) (fun i hi => by
        simp only [Finset.mem_range] at hi
        simp [q, hi])]
      have he : (∑ i ∈ Finset.range N, q i) = ∑ i ∈ Finset.range N, (ell N - ell i) * d i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [q, Finset.mem_range.mp hi]
      rw [he]
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpt (i : ℕ) : ell N * d i - q i ≤ ell i * d i := by
      by_cases hi : i < N
      · simp only [q, ite_eq_left hi]
        ring_nf
        exact le_rfl
      · have hh := mul_le_mul_of_nonneg_right (hell (Nat.le_of_not_gt hi)) (hd0 i)
        simpa only [q, ite_eq_right hi, sub_zero] using hh
    have hcost := ((hd.mul_left (ell N)).sub hq).tsum_le_tsum hpt hE
    rw [(hd.mul_left (ell N)).tsum_sub hq, tsum_mul_left, hqsum] at hcost
    have hnpre := hn.sum_le_tsum (Finset.range N) (fun i _ => hn0 i)
    have hnn := mul_le_mul_of_nonneg_left hnpre (hell0 N)
    rw [hmass] at hnn
    linarith
  have hs : Summable (fun i => ell i * n i) := summable_of_sum_range_le
    (fun i => mul_nonneg (hell0 i) (hn0 i)) hbound
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbound⟩

/-- **Ky Fan's inequality for the kinetic energy.** The decreasing occupations weighted by the
increasing free kinetic levels add up to at most the kinetic energy. -/
theorem kyFan_bound (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ)
    (hT : γ.FiniteKinetic L κ) (hanti : Antitone γ.n)
    (e : ℕ ≃ (Fin 3 → ℤ)) (he : Monotone (fun j => L.kin κ (e j))) :
    Summable (fun j => L.kin κ (e j) * γ.n j) ∧
      (∑' j, L.kin κ (e j) * γ.n j) ≤ γ.kineticEnergy L κ hT := by
  have hd : Summable (fun j => γ.modeOccupation (e j)) := (e.summable_iff (f := γ.modeOccupation)).mpr (mode_trace_summable γ)
  have hmass : (∑' j, γ.n j) = ∑' j, γ.modeOccupation (e j) := by
    rw [e.tsum_eq γ.modeOccupation]
    exact (mode_trace γ).symm
  have hpre (k : ℕ) : (∑ j ∈ Finset.range k, γ.modeOccupation (e j)) ≤
      ∑ j ∈ Finset.range k, γ.n j := by
    have hb := mode_mass_le_prefix γ hanti ((Finset.range k).image e)
    have hs : (∑ m ∈ (Finset.range k).image e, γ.modeOccupation m) =
        ∑ j ∈ Finset.range k, γ.modeOccupation (e j) := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => e.injective h
    rw [hs, Finset.card_image_of_injective _ e.injective, Finset.card_range] at hb
    exact hb
  have hE : Summable (fun j => L.kin κ (e j) * γ.modeOccupation (e j)) :=
    (e.summable_iff (f := fun m => L.kin κ m * γ.modeOccupation m)).mpr (kinetic_modes_summable γ L κ hT)
  have hb := increasing_weighted_sum_le γ.trace_summable hd γ.occ_nonneg
    (fun j => γ.modeOccupation_nonneg (e j)) hmass hpre he (fun j => kin_nonneg L κ (e j)) hE
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  rw [e.tsum_eq (fun m => L.kin κ m * γ.modeOccupation m)]
  exact (kineticEnergy_eq_modes γ L κ hT).symm

end ThermalCrystals.OperatorLayerMajorization

import ThermalCrystals.GridFourierOccupations

/-! Finite-truncation bootstrap for the true FD matrices of a prescribed-density
grid. The potential contribution is finite under the single weighted L¹ condition
on the physical prescribed density. The resulting finiteness is preliminary
and may depend on both the mesh and its potential. -/
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.BottomLower

private theorem sublinear_bound {a b x : ℝ} (hx : 0 ≤ x)
    (h : x ≤ a * x ^ (3/4 : ℝ) + b) :
    x ≤ max (2 * max b 0) ((2*a)^4) := by
  by_cases hs : x ≤ 2 * max b 0
  · exact hs.trans (le_max_left _ _)
  have hx' : 0 < x := lt_of_le_of_lt (mul_nonneg (by norm_num) (le_max_right _ _)) (lt_of_not_ge hs)
  have he : x ^ (1/4 : ℝ) * x ^ (3/4 : ℝ) = x := by
    rw [← Real.rpow_add hx']; norm_num
  have hq : x ^ (1/4 : ℝ) ≤ 2*a := by
    apply le_of_mul_le_mul_right (a := x ^ (3/4 : ℝ)) _ (Real.rpow_pos_of_pos hx' _)
    rw [he]
    linarith [le_max_left b 0]
  have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hx (1/4 : ℝ)) hq 4
  have hpow : (x ^ (1/4 : ℝ))^4 = x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]; norm_num
  exact (hpow ▸ h4).trans (le_max_right _ _)

private theorem eigen_kinetic_and_energy_le {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (i : ℕ) :
    (kinForm L κ (E.φ i) (E.φ i)).re ≤
      max (E.ε i) 0 + (∫ x, |v x| * ‖E.φ i x‖^2 ∂μcell) ∧
    |E.ε i| ≤ (kinForm L κ (E.φ i) (E.φ i)).re + ∫ x, |v x| * ‖E.φ i x‖^2 ∂μcell := by
  let F (x : Cell) := (v x : ℂ) * (conj (E.φ i x) * E.φ i x)
  have hF : ‖∫ x, F x ∂μcell‖ ≤ ∫ x, |v x| * ‖E.φ i x‖^2 ∂μcell :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Filter.Eventually.of_forall
      fun x => by simp [F,Complex.norm_real,Real.norm_eq_abs,pow_two]))
  have h := congrArg Complex.re ((E.eigen i).2 (E.φ i) (E.eigen i).1)
  rw [E.orthonormal i i,ite_eq_left rfl,mul_one,Complex.ofReal_re] at h
  change (kinForm L κ (E.φ i) (E.φ i)).re + (∫ x, F x ∂μcell).re = E.ε i at h
  have habs := (Complex.abs_re_le_norm (∫ x, F x ∂μcell)).trans hF
  refine ⟨by linarith [neg_abs_le (∫ x, F x ∂μcell).re, le_max_left (E.ε i) 0],?_⟩
  rw [← h]
  exact (abs_add_le _ _).trans (add_le_add (abs_of_nonneg (kinForm_self_nonneg L κ (E.eigen i).1.1).2).le habs)

private theorem truncated_potential_bound {L : Lattice} {v ρ : Cell → ℝ} {G : ℕ} {β : ℝ}
    (R : GridFDRep L β 0 v ρ G) (hG : 0 < G)
    (hvρ : Integrable (fun x => |v x| * ρ x) μcell) (j : Fin 3 → Fin G) (s : Finset ℕ) :
    let E := R.E (gridPoint G j)
    (∑ i ∈ s, fd β 0 (E.ε i) * ∫ x, |v x| * ‖E.φ i x‖^2 ∂μcell) ≤
      ((G:ℝ)^3 * L.vol) * ∫ x, |v x| * ρ x ∂μcell := by
  let E := R.E (gridPoint G j)
  let f (i : ℕ) (x : Cell) := fd β 0 (E.ε i) * (|v x| * ‖E.φ i x‖^2)
  have hf (i) : Integrable (f i) μcell := (E.eigen i).1.2.const_mul _
  have hw : 0 < (G:ℝ)^3 := by positivity
  have hnode : ∀ᵐ x ∂μcell, fibreDensity β 0 E x ≤ ((G:ℝ)^3 * L.vol) * ρ x := by
    filter_upwards [R.density] with x hx
    rw [mul_assoc,hx,← mul_assoc,mul_inv_cancel₀ hw.ne',one_mul]
    exact Finset.single_le_sum (f := fun k : Fin 3 → Fin G => fibreDensity β 0 (R.E (gridPoint G k)) x)
      (fun k _ => Uniqueness.fibre_density_nonneg _ _ _ _) (Finset.mem_univ j)
  have hpt : (fun x => ∑ i ∈ s, f i x) ≤ᵐ[μcell] fun x => ((G:ℝ)^3 * L.vol) * (|v x| * ρ x) := by
    filter_upwards [hnode] with x hx
    have hsum := (R.summable j x).sum_le_tsum s (fun i _ => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _))
    calc
      _ = |v x| * ∑ i ∈ s, fd β 0 (E.ε i) * ‖E.φ i x‖^2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp [f]; ring
      _ ≤ |v x| * (((G:ℝ)^3 * L.vol) * ρ x) :=
        mul_le_mul_of_nonneg_left (hsum.trans hx) (abs_nonneg _)
      _ = _ := by ring
  have hh := integral_mono_ae (integrable_finsetSum _ fun i _ => hf i) (hvρ.const_mul _) hpt
  rw [integral_finsetSum _ (fun i _ => hf i),integral_const_mul] at hh
  simpa only [f,integral_const_mul] using hh

/-- At each fixed grid node the true FD occupation-weighted kinetic energy is
summable. The estimate is obtained from finite truncations and uses neither a
reference bottom nor any a priori finite-kinetic or occupation-moment premise. -/
theorem grid_fd_kinetic_summable {L : Lattice} {β : ℝ} (hβ : 0 < β) {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hG : 0 < G) (hρ : Integrable ρ μcell)
    (hvρ : Integrable (fun x => |v x| * ρ x) μcell) (j : Fin 3 → Fin G) :
    let E := R.E (gridPoint G j)
    Summable fun i => fd β 0 (E.ε i) * (kinForm L (gridPoint G j) (E.φ i) (E.φ i)).re := by
  let κ := gridPoint G j
  let E := R.E κ
  let n (i : ℕ) := fd β 0 (E.ε i)
  let T (i : ℕ) := (kinForm L κ (E.φ i) (E.φ i)).re
  let P (i : ℕ) := ∫ x, |v x| * ‖E.φ i x‖^2 ∂μcell
  let M := ∑' i, n i
  let V := ((G:ℝ)^3 * L.vol) * ∫ x, |v x| * ρ x ∂μcell
  let D := (occupationFreeTail L) ^ (1/4 : ℝ)
  have hD : 0 ≤ D := Real.rpow_nonneg (occupationFreeTail_nonneg L) _
  have hn (i) : 0 ≤ n i := (fd_pos _ _ _).le
  have hT (i) : 0 ≤ T i := (kinForm_self_nonneg L κ (E.eigen i).1.1).2
  have hM : 0 ≤ M := tsum_nonneg hn
  obtain ⟨C,hC,hfd⟩ := fd_positive_moment_bound hβ (q := 3/4) (by norm_num) (r := 1) (by norm_num)
  let K := max (2 * max (M+V) 0) ((2*(C*D))^4)
  apply summable_of_sum_le (fun i => mul_nonneg (hn i) (hT i)) (c := K)
  intro s
  let t := ∑ i ∈ s, n i * T i
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (hT i)
  have hmass : (∑ i ∈ s, n i) ≤ M := (Passage.grid_fd_summable R hρ hG j).sum_le_tsum s fun i _ => hn i
  have hocc : (∑ i ∈ s, n i ^ (3/4 : ℝ)) ≤ (M+t) ^ (3/4 : ℝ) * D := by
    apply (truncated_fd_occupation (gridPoint_mem_BZ hG j) β 0 E s).trans
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (add_nonneg (Finset.sum_nonneg fun i _ => hn i) ht) (add_le_add_left hmass t) (by norm_num)) hD
  have hpot : (∑ i ∈ s, n i * P i) ≤ V := truncated_potential_bound R hG hvρ j s
  have htr : t ≤ C * (∑ i ∈ s, n i ^ (3/4 : ℝ)) + V := by
    calc
      _ ≤ ∑ i ∈ s, (C * n i ^ (3/4 : ℝ) + n i * P i) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : n i * max (E.ε i) 0 ≤ C * n i ^ (3/4 : ℝ) := by
          simpa only [Real.rpow_one] using hfd (E.ε i)
        have htest := mul_le_mul_of_nonneg_left (eigen_kinetic_and_energy_le E i).1 (hn i)
        change n i * T i ≤ n i * (max (E.ε i) 0 + P i) at htest
        rw [mul_add] at htest
        exact htest.trans (add_le_add_left hi _)
      _ ≤ _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; exact add_le_add_right hpot _
  have hsub : M+t ≤ (C*D)*(M+t)^(3/4 : ℝ) + (M+V) := by
    nlinarith only [htr, mul_le_mul_of_nonneg_left hocc hC]
  exact (le_add_of_nonneg_left hM).trans (sublinear_bound (add_nonneg hM ht) hsub)

/-- Absolute summability of the spectral first moment at each actual node,
under the same weighted potential hypothesis as the preliminary kinetic bound. -/
theorem grid_fd_abs_energy_summable {L : Lattice} {β : ℝ} (hβ : 0 < β) {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hG : 0 < G) (hρ : Integrable ρ μcell)
    (hvρ : Integrable (fun x => |v x| * ρ x) μcell) (j : Fin 3 → Fin G) :
    let E := R.E (gridPoint G j)
    Summable fun i => fd β 0 (E.ε i) * |E.ε i| := by
  let E := R.E (gridPoint G j)
  let n (i : ℕ) := fd β 0 (E.ε i)
  let P (i : ℕ) := ∫ x, |v x| * ‖E.φ i x‖^2 ∂μcell
  have hp : Summable fun i => n i * P i := summable_of_sum_le
    (fun i => mul_nonneg (fd_pos _ _ _).le (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
    (truncated_potential_bound R hG hvρ j)
  have hk := grid_fd_kinetic_summable hβ R hG hρ hvρ j
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (fd_pos _ _ _).le (abs_nonneg _)) _ (hk.add hp)
  intro i
  exact (mul_le_mul_of_nonneg_left (eigen_kinetic_and_energy_le E i).2 (fd_pos β 0 (E.ε i)).le).trans_eq
    (mul_add _ _ _)

end ThermalCrystals.BottomLower

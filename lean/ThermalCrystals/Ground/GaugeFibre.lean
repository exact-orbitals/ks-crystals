module

public import ThermalCrystals.Ground.BlochCoefficientsSummable
public import ThermalCrystals.Ground.GroundFilling
public import ThermalCrystals.Uniqueness.Fourier
public import ThermalCrystals.FourierCoefficients
public import ThermalCrystals.MeasurableEigen

/-!
# The potential difference on the occupied space of one fibre

Let the occupations of an eigenbasis of `v` obey the filling rule of `w`: every level of `w` below
`μ'` is filled twice and every level above is empty. The range of the density matrix `γ` is then
invariant under both fibre Hamiltonians, and both commute with `γ` there. The two weak equations
tested with plane waves show that multiplication by `w - v` acts on the occupied orbitals as a
finite Hermitian matrix that commutes with the occupations. Hence `((w - v)(x) - (w - v)(y)) γ(x,
y) = 0` almost everywhere. Both potentials need only be integrable.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

open Uniqueness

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

/-- The finite expansion in an orthonormal eigenbasis. -/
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

section

variable {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ} (E : Eigenbasis L v κ)
  (F : Eigenbasis L w κ) (μ' : ℝ)

theorem conj_inner2_basis (i j : ℕ) :
    conj (inner2 (F.φ j) (E.φ i)) = inner2 (E.φ i) (F.φ j) := by
  simp only [← MeasurableEigen.inner_toLp_eq_inner2 (F.memL2 j) (E.memL2 i), ← MeasurableEigen.inner_toLp_eq_inner2 (E.memL2 i) (F.memL2 j),
    inner_conj_symm]

/-- The filling rule of `w` for the occupation `γ` of an eigenbasis of `v`, orbital by orbital: an
overlap with a level below `μ'` forces occupation two, with a level above `μ'` occupation zero. -/
theorem overlap_forces {γ : DensityMatrix} (hγ : γ.φ = E.φ) {j : ℕ}
    (rule : (F.ε j < μ' → γ.operator (hilbertBasis F j) = (2 : ℂ) • hilbertBasis F j) ∧
      (μ' < F.ε j → γ.operator (hilbertBasis F j) = 0))
    {i : ℕ} (h : inner2 (E.φ i) (F.φ j) ≠ 0) :
    (F.ε j < μ' → γ.n i = 2) ∧ (μ' < F.ε j → γ.n i = 0) := by
  have hinner : inner ℂ (γ.vector i) (hilbertBasis F j) = inner2 (E.φ i) (F.φ j) := by
    rw [hilbertBasis_apply, ← hγ]
    exact MeasurableEigen.inner_toLp_eq_inner2 (γ.memL2 i) (F.memL2 j)
  have he := γ.inner_vector_operator i (hilbertBasis F j)
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rw [rule.1 hj, inner_smul_right, hinner] at he
    exact_mod_cast (mul_right_cancel₀ h he).symm
  · rw [rule.2 hj, inner_zero_right, hinner] at he
    exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right h

/-- The matrix of `h_w - h_v` on the occupied orbitals: `h_w` is `μ'` there, corrected on the
finitely many levels `J` below `μ'`. -/
def occupiedMatrix (J : Finset ℕ) (i l : ℕ) : ℂ :=
  (∑ j ∈ J, inner2 (F.φ j) (E.φ i) * ((F.ε j : ℂ) - μ') * inner2 (E.φ l) (F.φ j)) +
    if l = i then ((μ' : ℂ) - E.ε i) else 0

theorem occupiedMatrix_conj (J : Finset ℕ) (i l : ℕ) :
    conj (occupiedMatrix E F μ' J l i) = occupiedMatrix E F μ' J i l := by
  simp only [occupiedMatrix, map_add, map_sum, map_mul, map_sub, Complex.conj_ofReal]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [conj_inner2_basis, ← conj_inner2_basis E F i j, Complex.conj_conj]
    ring
  · by_cases h : l = i
    · subst h; simp
    · simp [h, Ne.symm h]

/-- The occupations commute with the matrix of the potential difference. -/
theorem occupiedMatrix_commute {n : ℕ → ℝ} {J : Finset ℕ}
    (h2 : ∀ j ∈ J, ∀ i, inner2 (E.φ i) (F.φ j) ≠ 0 → n i = 2) (i l : ℕ) :
    (n i : ℂ) * occupiedMatrix E F μ' J i l = n l * occupiedMatrix E F μ' J i l := by
  simp only [occupiedMatrix, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hi : inner2 (F.φ j) (E.φ i) = 0
    · simp [hi]
    by_cases hl : inner2 (E.φ l) (F.φ j) = 0
    · simp [hl]
    rw [h2 j hj i (conj_inner2_basis E F i j ▸ (map_ne_zero _).mpr hi), h2 j hj l hl]
  · by_cases h : l = i
    · rw [h]
    · simp [h]

end

/-- On the occupied orbitals, multiplication by the potential difference is the matrix
`occupiedMatrix`. -/
theorem fibre_matrix_identity {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) {μ' : ℝ}
    (hv : Integrable v μcell) (hw : Integrable w μcell)
    (hEw : ∀ i, FormDom w (E.φ i)) (O J : Finset ℕ)
    (hc0 : ∀ i ∈ O, ∀ j, j ∉ J → inner2 (F.φ j) (E.φ i) = 0)
    (hle : ∀ j ∈ J, F.ε j ≤ μ')
    (hd0 : ∀ j ∈ J.filter fun j => F.ε j < μ', ∀ l, l ∉ O → inner2 (E.φ l) (F.φ j) = 0) :
    ∀ i ∈ O, (fun x => ((w x - v x : ℝ) : ℂ) * E.φ i x) =ᵐ[μcell]
      fun x => ∑ l ∈ O, occupiedMatrix E F μ' (J.filter fun j => F.ε j < μ') i l * E.φ l x := by
  classical
  intro i hi
  let J' := J.filter fun j => F.ε j < μ'
  let c : ℕ → ℕ → ℂ := fun i j => inner2 (F.φ j) (E.φ i)
  let d : ℕ → ℕ → ℂ := fun j l => inner2 (E.φ l) (F.φ j)
  have hexpE : ∀ i ∈ O, E.φ i =ᵐ[μcell] fun x => ∑ j ∈ J, c i j * F.φ j x :=
    fun i hi => eigenbasis_expansion F (E.memL2 i) J (hc0 i hi)
  have hexpF : ∀ j ∈ J', F.φ j =ᵐ[μcell] fun x => ∑ l ∈ O, d j l * E.φ l x :=
    fun j hj => eigenbasis_expansion E (F.memL2 j) O (hd0 j hj)
  let M : ℕ → ℕ → ℂ := occupiedMatrix E F μ' J'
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
      rw [coeff_congr_ae hEwexp, coeff_finsetSum J (fun j _ => (hint hw (F.eigen j).1).const_mul _)]
      exact Finset.sum_congr rfl fun j _ => coeff_const_mul _ _ n
    have hcE : coeff (E.φ i) n = ∑ j ∈ J, c i j * coeff (F.φ j) n := by
      rw [coeff_congr_ae (hexpE i hi), coeff_finsetSum J (fun j _ => (hL1 (F.memL2 j)).const_mul _)]
      exact Finset.sum_congr rfl fun j _ => coeff_const_mul _ _ n
    have hcF : ∀ j ∈ J', coeff (F.φ j) n = ∑ l ∈ O, d j l * coeff (E.φ l) n := by
      intro j hj
      rw [coeff_congr_ae (hexpF j hj), coeff_finsetSum O (fun l _ => (hL1 (E.memL2 l)).const_mul _)]
      exact Finset.sum_congr rfl fun l _ => coeff_const_mul _ _ n
    have hcR : coeff R n = ∑ l ∈ O, M i l * coeff (E.φ l) n := by
      rw [coeff_finsetSum O (fun l _ => (hL1 (E.memL2 l)).const_mul _)]
      exact Finset.sum_congr rfl fun l _ => coeff_const_mul _ _ n
    have hev := eigen_coeff hv (E.eigen i) n
    have hfw : ∀ j, coeff (fun x => F.φ j x * (w x : ℂ)) n =
        ((F.ε j : ℂ) - L.kin κ n) * coeff (F.φ j) n := by
      intro j
      have := eigen_coeff hw (F.eigen j) n
      linear_combination this
    have hsumM : (∑ l ∈ O, M i l * coeff (E.φ l) n) =
        (∑ j ∈ J', c i j * ((F.ε j : ℂ) - μ') * coeff (F.φ j) n) +
          ((μ' : ℂ) - E.ε i) * coeff (E.φ i) n := by
      simp only [M, occupiedMatrix, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', ite_eq_left hi]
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
      · have : F.ε j = μ' := le_antisymm (hle j hj) (le_of_not_gt hlt)
        simp [this]
    change coeff (fun x => (E.φ i x * (w x : ℂ) - E.φ i x * (v x : ℂ)) - R x) n = 0
    rw [coeff_sub_of_integrable (f := fun x => E.φ i x * (w x : ℂ) - E.φ i x * (v x : ℂ))
      (hiEw.sub hiEv) (hL1 hR), coeff_sub_of_integrable hiEw hiEv, hcEw, hcR, hsumM,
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

/-- The commutator of the potential difference with the occupation vanishes as a kernel. -/
theorem fibre_commutator {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) {μ' : ℝ} (γ : DensityMatrix) (hγ : γ.φ = E.φ)
    (hv : Integrable v μcell) (hw : Integrable w μcell)
    (hEw : ∀ i, FormDom w (E.φ i))
    (hO : {i | γ.n i ≠ 0}.Finite) (hJ : {j | F.ε j ≤ μ'}.Finite)
    (rule : ∀ j, (F.ε j < μ' → γ.operator (hilbertBasis F j) = (2 : ℂ) • hilbertBasis F j) ∧
      (μ' < F.ε j → γ.operator (hilbertBasis F j) = 0)) :
    ∀ᵐ p ∂(μcell.prod μcell), (((w p.1 - v p.1 : ℝ) : ℂ) - ((w p.2 - v p.2 : ℝ) : ℂ)) *
      ∑ i ∈ hO.toFinset, (γ.n i : ℂ) * (γ.φ i p.1 * conj (γ.φ i p.2)) = 0 := by
  classical
  let J' := hJ.toFinset.filter fun j => F.ε j < μ'
  let M := occupiedMatrix E F μ' J'
  have htwo : ∀ j ∈ J', ∀ i, inner2 (E.φ i) (F.φ j) ≠ 0 → γ.n i = 2 := fun j hj i h =>
    (overlap_forces E F μ' hγ (rule j) h).1 (Finset.mem_filter.mp hj).2
  have heq := fibre_matrix_identity E F hv hw hEw hO.toFinset hJ.toFinset
    (fun i hi j hj => by
      by_contra hne
      exact (hO.mem_toFinset.mp hi) ((overlap_forces E F μ' hγ (rule j)
        (conj_inner2_basis E F i j ▸ (map_ne_zero _).mpr hne)).2
        (lt_of_not_ge fun h => hj (hJ.mem_toFinset.mpr h))))
    (fun j hj => hJ.mem_toFinset.mp hj)
    (fun j hj l hl => by
      by_contra hne
      exact hl (hO.mem_toFinset.mpr (by simp [htwo j hj l hne])))
  have hall : ∀ᵐ x ∂μcell, ∀ i ∈ hO.toFinset, ((w x - v x : ℝ) : ℂ) * E.φ i x =
      ∑ l ∈ hO.toFinset, M i l * E.φ l x := (Filter.eventually_all_finset _).mpr heq
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall,
    Measure.quasiMeasurePreserving_snd.ae hall] with p h1 h2
  rw [hγ, sub_mul, sub_eq_zero, Finset.mul_sum, Finset.mul_sum]
  calc _ = ∑ i ∈ hO.toFinset, ∑ l ∈ hO.toFinset,
        (γ.n i : ℂ) * M i l * (E.φ l p.1 * conj (E.φ i p.2)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [show ∀ a b c d : ℂ, a * (b * (c * d)) = b * ((a * c) * d) by intros; ring, h1 i hi,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l ∈ hO.toFinset, ∑ i ∈ hO.toFinset,
        (γ.n i : ℂ) * M i l * (E.φ l p.1 * conj (E.φ i p.2)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have h := congrArg conj (h2 l hl)
        rw [map_mul, Complex.conj_ofReal, map_sum] at h
        rw [show ∀ a b c d : ℂ, a * (b * (c * d)) = b * c * (a * d) by intros; ring, h,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [occupiedMatrix_commute E F μ' htwo i l, map_mul, occupiedMatrix_conj]
        ring

end ThermalCrystals.Ground

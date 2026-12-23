module

public import ThermalCrystals.GibbsNonvacuity.KatoResolvent

/-!
# A complete eigenbasis in every fermionic spin sector

The eigenvectors of the compact resolvent of `T + V` are strong H² eigenfunctions of `T + V`. The
basis is countable because the whole space has the countable plane-wave basis. It is infinite
because every spin sector with at least one electron contains antisymmetrized plane waves with
infinitely many disjoint sets of frequencies. Hence it can be indexed by `ℕ`. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace ThermalCrystals.GibbsNonvacuity

open Interacting

variable {N : ℕ} {S : Lattice} {V : ConfigPot N}

/-! ## Eigenpairs of the sector resolvent -/

theorem exists_sector_levels (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, V (x ∘ σ) = V x)
    (K : KatoQuarter S N V) (t : SpinTrace N) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (t.space S)) (E : ι → ℝ), ∀ j,
      ∀ ψ : SpaceSpinL2 S N, ψ = ((e j : t.space S) : SpaceSpinL2 S N) →
      ∃ h2 : sectorMemH2 S ψ,
      ∃ hm : MemLp (fun x => (V x : ℂ) * ψ x) 2 (fermionConfigMeasure S N),
        sectorKinOp S ψ h2 + potMul V ψ hm = (E j : ℂ) • ψ := by
  obtain ⟨ι, e, eig, he⟩ := compact_symmetric_eigenbasis (H := t.space S) (sectorRes hperm K t)
    (sectorRes_compact hperm K t) (sectorRes_symmetric hperm K t)
  have hne (j : ι) : eig j ≠ 0 := by
    intro h0
    have h := he j
    rw [h0, zero_smul] at h
    exact (e.orthonormal.ne_zero j) (sectorRes_injective hperm K t _ h)
  have hreal (j : ι) : conj (eig j) = eig j := by
    have h := sectorRes_symmetric hperm K t (e j) (e j)
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [he j, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      e.orthonormal.norm_eq_one j] at h
    simpa using h
  refine ⟨ι, e, fun j => (eig j)⁻¹.re - K.shift, fun j ψ hψ => ?_⟩
  subst hψ
  have hR : ((sectorRes hperm K t ((eig j)⁻¹ • e j) : t.space S) : SpaceSpinL2 S N) = e j := by
    rw [map_smul, he j, smul_smul, inv_mul_cancel₀ (hne j), one_smul]
  obtain ⟨h2, hm, hq⟩ := sectorRes_eqn hperm K t _ _ hR
  refine ⟨h2, hm, ?_⟩
  have hinv : (((eig j)⁻¹.re : ℝ) : ℂ) = (eig j)⁻¹ := by
    apply Complex.conj_eq_iff_re.mp
    rw [map_inv₀, hreal j]
  rw [Submodule.coe_smul] at hq
  push_cast
  rw [hinv, sub_smul, ← hq]
  abel

/-! ## Countability -/

theorem countable_of_orthonormal {ι J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Countable J] (b : HilbertBasis J ℂ E) (v : ι → E) (hv : Orthonormal ℂ v) : Countable ι := by
  have hcover : (Set.univ : Set ι) ⊆ ⋃ p, {j | inner ℂ (b p) (v j) ≠ 0} := by
    intro j _
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hcon
    apply hv.ne_zero j
    apply b.repr.injective
    ext p
    rw [HilbertBasis.repr_apply_apply, hcon p, map_zero]
    rfl
  have hc : (⋃ p, {j | inner ℂ (b p) (v j) ≠ 0}).Countable := by
    apply Set.countable_iUnion
    intro p
    apply ((hv.inner_products_summable (b p)).countable_support).mono
    intro j hj
    simp only [Set.mem_ofPred_eq] at hj
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff (two_ne_zero), norm_eq_zero]
    intro h0
    apply hj
    rw [← inner_conj_symm, h0, map_zero]
  exact Set.countable_univ_iff.mp (hc.mono hcover)

/-! ## Infinitely many orthogonal antisymmetric states -/

/-- The antisymmetrization of one plane wave with spin. -/
def antiMode (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) : SpaceSpinL2 S N :=
  ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ (sectorMode S s n)

theorem coeff_antiMode (S : Lattice) (s : SectorSpin N) (n : SectorFreq N)
    (s' : SectorSpin N) (n' : SectorFreq N) :
    sectorCoeff S (antiMode S s n) s' n' = ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((if s' = sectorRelabel σ s then 1 else 0) *
        (if n' = sectorRelabel σ n then 1 else 0)) := by
  unfold antiMode
  simp only [sectorCoeff, inner_sum, inner_smul_right, sectorMode_perm]
  apply Finset.sum_congr rfl
  intro σ _
  have h := sectorCoeff_mode S s' (sectorRelabel σ s) n' (sectorRelabel σ n)
  simp only [sectorCoeff] at h
  rw [h]

theorem antiMode_mem_fermion (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    antiMode S s n ∈ FermionSpace S N := by
  apply (mem_fermionSpace _).mpr
  intro τ
  have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  simp only [antiMode, map_sum, map_smul, ← fermionPerm_mul, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
  simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  congr 1
  rw [← mul_assoc, hsq, one_mul]

theorem count_relabel (σ : Equiv.Perm (Fin N)) (s : SectorSpin N) :
    (Finset.univ.filter fun i => sectorRelabel σ s i = 0).card =
      (Finset.univ.filter fun i => s i = 0).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ.symm (fun i => if s i = 0 then (1 : ℕ) else 0)

theorem antiMode_mem_trace (S : Lattice) (t : SpinTrace N) (s : SectorSpin N)
    (hs : ∀ k : Fin (N + 1), t = .fixed k → (Finset.univ.filter fun i => s i = 0).card = k)
    (n : SectorFreq N) : antiMode S s n ∈ t.space S := by
  cases t with
  | full => exact antiMode_mem_fermion S s n
  | fixed k =>
    apply mem_spinSector_of_coeff S _ (antiMode_mem_fermion S s n)
    intro s' hs' n'
    rw [coeff_antiMode]
    apply Finset.sum_eq_zero
    intro σ _
    have : s' ≠ sectorRelabel σ s := by
      rintro rfl
      exact hs' (by rw [count_relabel, hs k rfl])
    simp [this]

theorem relabel_eq_self {α : Type*} {n : Fin N → α} (hn : Function.Injective n)
    {σ : Equiv.Perm (Fin N)} (h : sectorRelabel σ n = n) : σ = 1 := by
  ext i
  have hi := congrFun h (σ i)
  change n (σ.symm (σ i)) = n (σ i) at hi
  rw [Equiv.symm_apply_apply] at hi
  simpa using congrArg Fin.val (hn hi).symm

theorem coeff_antiMode_self (S : Lattice) (s : SectorSpin N) {n : SectorFreq N}
    (hn : Function.Injective n) : sectorCoeff S (antiMode S s n) s n = 1 := by
  have h1 : ∀ {α : Type} (f : Fin N → α), sectorRelabel 1 f = f := fun _ => rfl
  rw [coeff_antiMode, Finset.sum_eq_single 1]
  · simp [h1]
  · intro σ _ hσ
    have : n ≠ sectorRelabel σ n := fun h => hσ (relabel_eq_self hn h.symm)
    simp [this]
  · simp

/-- The `m`-th frequency block: particle `i` carries first reduced frequency `mN + i`. -/
def blockFreq (N m : ℕ) : SectorFreq N := fun i j => if j = 0 then ((m * N + i : ℕ) : ℤ) else 0

theorem blockFreq_injective (N m : ℕ) : Function.Injective (blockFreq N m) := by
  intro i i' h
  have h0 := congrFun h 0
  simp only [blockFreq, ite_true] at h0
  have : m * N + (i : ℕ) = m * N + i' := by exact_mod_cast h0
  exact Fin.ext (by omega)

theorem blockFreq_disjoint (hN : 0 < N) {m m' : ℕ} (hm : m ≠ m') (σ τ : Equiv.Perm (Fin N)) :
    sectorRelabel σ (blockFreq N m) ≠ sectorRelabel τ (blockFreq N m') := by
  intro h
  have h0 := congrFun (congrFun h ⟨0, hN⟩) 0
  change blockFreq N m (σ.symm ⟨0, hN⟩) 0 = blockFreq N m' (τ.symm ⟨0, hN⟩) 0 at h0
  simp only [blockFreq, ite_true] at h0
  have e : m * N + (σ.symm ⟨0, hN⟩ : ℕ) = m' * N + (τ.symm ⟨0, hN⟩ : ℕ) := by exact_mod_cast h0
  have h1 := (σ.symm ⟨0, hN⟩).isLt
  have h2 := (τ.symm ⟨0, hN⟩).isLt
  apply hm
  rcases Nat.lt_or_gt_of_ne hm with hlt | hlt
  · have : (m + 1) * N ≤ m' * N := Nat.mul_le_mul_right N hlt
    nlinarith
  · have : (m' + 1) * N ≤ m * N := Nat.mul_le_mul_right N hlt
    nlinarith

theorem antiMode_orthogonal (S : Lattice) (hN : 0 < N) (s : SectorSpin N) {m m' : ℕ}
    (hm : m ≠ m') : inner ℂ (antiMode S s (blockFreq N m)) (antiMode S s (blockFreq N m')) = 0 := by
  have h := sector_parseval S (antiMode S s (blockFreq N m)) (antiMode S s (blockFreq N m'))
  refine h.unique ?_
  convert hasSum_zero with p
  by_cases h1 : ∃ σ : Equiv.Perm (Fin N), p.2 = sectorRelabel σ (blockFreq N m)
  · obtain ⟨σ, hσ⟩ := h1
    have : sectorCoeff S (antiMode S s (blockFreq N m')) p.1 p.2 = 0 := by
      rw [coeff_antiMode]
      apply Finset.sum_eq_zero
      intro τ _
      have : p.2 ≠ sectorRelabel τ (blockFreq N m') := by
        rw [hσ]; exact blockFreq_disjoint hN hm σ τ
      simp [this]
    rw [this, mul_zero]
  · push Not at h1
    have : sectorCoeff S (antiMode S s (blockFreq N m)) p.1 p.2 = 0 := by
      rw [coeff_antiMode]
      apply Finset.sum_eq_zero
      intro τ _
      simp [h1 τ]
    rw [this, map_zero, zero_mul]

/-- Every spin trace sector with at least one electron is infinite dimensional. -/
theorem trace_not_finite_basis (S : Lattice) (hN : 0 < N) (t : SpinTrace N) {ι : Type*}
    (e : HilbertBasis ι ℂ (t.space S)) : Infinite ι := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : SectorSpin N,
      ∀ k : Fin (N + 1), t = .fixed k → (Finset.univ.filter fun i => s i = 0).card = k := by
    cases t with
    | full => exact ⟨fun _ => 0, fun k h => by cases h⟩
    | fixed k =>
      obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin N))) (n := k.val) (by simpa using Nat.le_of_lt_succ k.isLt)
      refine ⟨fun i => if i ∈ T then 0 else 1, fun k' hk' => ?_⟩
      cases hk'
      have eqn : (Finset.univ.filter fun i => (if i ∈ T then (0 : Fin 2) else 1) = 0) = T := by
        ext i; simp
      rw [eqn, hT]
  let v : ℕ → t.space S := fun m => ⟨antiMode S s (blockFreq N m), antiMode_mem_trace S t s hs _⟩
  have hv0 (m : ℕ) : v m ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    have hc := coeff_antiMode_self S s (blockFreq_injective N m)
    change antiMode S s (blockFreq N m) = 0 at h'
    rw [h'] at hc
    simp [sectorCoeff] at hc
  have hli : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero hv0
    intro m m' hm
    rw [Submodule.coe_inner]
    exact antiMode_orthogonal S hN s hm
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let := Fintype.ofFinite ι
  have hspan : Set.range v ≤ Submodule.span ℂ (Set.range e) := by
    rintro _ ⟨m, rfl⟩
    have hx : v m = ∑ i, e.repr (v m) i • e i :=
      ((e.hasSum_repr (v m)).unique (hasSum_fintype _))
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have := hli.finite_of_le_span_finite v (Set.range e) hspan
  exact not_finite ℕ

/-! ## The ℕ-indexed sector eigenbasis -/

/-- **Eigenbasis of a spin sector.** For a permutation-invariant potential with a Kato–Rellich
bound, every spin sector has a complete orthonormal sequence of H² eigenfunctions of `T + V`, with
energies at least `(3/4) ⟪ψ, T ψ⟫ - 2b`. -/
theorem exists_nat_sector_levels (hN : 0 < N)
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, V (x ∘ σ) = V x)
    (K : KatoQuarter S N V) (t : SpinTrace N) :
    ∃ (ψ : ℕ → SpaceSpinL2 S N) (E : ℕ → ℝ), Orthonormal ℂ ψ ∧ (∀ n, ψ n ∈ t.space S) ∧
      (∀ f ∈ t.space S, (∀ n, inner ℂ (ψ n) f = 0) → f = 0) ∧
      ∀ n, ∃ h2 : sectorMemH2 S (ψ n),
        ∃ hm : MemLp (fun x => (V x : ℂ) * ψ n x) 2 (fermionConfigMeasure S N),
          sectorKinOp S (ψ n) h2 + potMul V (ψ n) hm = (E n : ℂ) • ψ n ∧
          (3/4) * (sectorKin S (ψ n) (ψ n)).re - 2 * K.b ≤ E n := by
  obtain ⟨ι, e, E, he⟩ := exists_sector_levels hperm K t
  have horth : Orthonormal ℂ (fun j => (e j : SpaceSpinL2 S N)) :=
    e.orthonormal.comp_linearIsometry (t.space S).subtypeₗᵢ
  have : Countable ι := countable_of_orthonormal (modeBasis S N) _ horth
  have : Infinite ι := trace_not_finite_basis S hN t e
  obtain ⟨D⟩ := nonempty_denumerable ι
  let q : ℕ ≃ ι := (Denumerable.eqv ι).symm
  refine ⟨fun n => e (q n), fun n => E (q n), horth.comp q q.injective,
    fun n => (e (q n)).2, ?_, fun n => ?_⟩
  · intro f hf h0
    have : (⟨f, hf⟩ : t.space S) = 0 := by
      apply e.repr.injective
      ext j
      rw [HilbertBasis.repr_apply_apply, map_zero]
      obtain ⟨n, rfl⟩ := q.surjective j
      rw [Submodule.coe_inner]
      exact h0 n
    exact congrArg Subtype.val this
  · obtain ⟨h2, hm, heq⟩ := he (q n) _ rfl
    refine ⟨h2, hm, heq, K.level_lower _ h2 hm ?_ _ heq⟩
    exact horth.norm_eq_one (q n)

end ThermalCrystals.GibbsNonvacuity

import ThermalCrystals.Ground.FibreRepresentatives
import ThermalCrystals.Ground.CoolingGroundOccupation

/-!
# Fixed-target cooling: the measurable ground occupation

The cooling limit field
`Γ` is written, on almost every fibre, in an eigenbasis of the limit fibre Hamiltonian that
depends measurably on the quasi-momentum.

The measurable eigenbasis is that of the single operator `R κ + Γ κ`, where `R κ` is the
shifted resolvent `(h_w(κ) + S)⁻¹`. On each fibre both are diagonal in one joint eigenbasis
(`fibre_ground_matrix`), with multipliers `(ε + S)⁻¹ ∈ (0, 1]` and occupations in `[0, 2]`
equal to `2` below zero energy and `0` above. Their sum separates these pairs
(`shifted_occupation_inj`), so every eigenvector of the sum is a joint eigenvector
(`joint_eigen_of_sum`). The vectors come from `exists_measurable_eigenbasis` and their
pointwise representatives from `exists_joint_representative`.

* `fibre_selected_matrix`: on one fibre, any complete orthonormal eigenbasis of `R + Γ` with any
  representatives is a weak eigenbasis of `h_w(κ)` and the orbitals of a density matrix with
  operator `Γ` obeying the ground filling rule.
* `cooling_ground_occupation`: from the β-uniform cooling bound, a `GroundOccupation` at
  chemical level `0` for the limit potential, with density exactly `n` and the cubic residual.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground

local instance coolFieldOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance coolFieldOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

local notation "H" => Lp ℂ 2 μcell
local notation "Op" => H →L[ℂ] H
local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

open Passage Uniqueness

/-- The shifted inverse energy plus the occupation separates the ground-state pairs. -/
theorem shifted_occupation_inj {S e₁ e₂ g₁ g₂ : ℝ} (hS : 0 < S) (h₁ : 1 ≤ e₁ + S)
    (h₂ : 1 ≤ e₂ + S) (hg₁ : 0 ≤ g₁ ∧ g₁ ≤ 2) (hg₂ : 0 ≤ g₂ ∧ g₂ ≤ 2)
    (r₁ : (e₁ < 0 → g₁ = 2) ∧ (0 < e₁ → g₁ = 0)) (r₂ : (e₂ < 0 → g₂ = 2) ∧ (0 < e₂ → g₂ = 0))
    (h : (e₁ + S)⁻¹ + g₁ = (e₂ + S)⁻¹ + g₂) : (e₁ + S)⁻¹ = (e₂ + S)⁻¹ ∧ g₁ = g₂ := by
  have hp₁ : 0 < e₁ + S := by linarith
  have hp₂ : 0 < e₂ + S := by linarith
  have x₁pos : 0 < (e₁ + S)⁻¹ := inv_pos.mpr hp₁
  have x₂pos : 0 < (e₂ + S)⁻¹ := inv_pos.mpr hp₂
  have x₁le : (e₁ + S)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  have x₂le : (e₂ + S)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₂
  have neg (e : ℝ) (hp : 0 < e + S) (he : e < 0) : S⁻¹ < (e + S)⁻¹ :=
    (inv_lt_inv₀ hS hp).mpr (by linarith)
  have pos (e : ℝ) (he : 0 < e) : (e + S)⁻¹ < S⁻¹ :=
    (inv_lt_inv₀ (by linarith) hS).mpr (by linarith)
  rcases lt_trichotomy e₁ 0 with a | a | a <;> rcases lt_trichotomy e₂ 0 with b | b | b
  · rw [r₁.1 a, r₂.1 b] at h ⊢; exact ⟨by linarith, rfl⟩
  · subst b; have := neg e₁ hp₁ a; rw [r₁.1 a] at h; simp only [zero_add] at h; linarith [hg₂.2]
  · rw [r₁.1 a, r₂.2 b] at h; linarith
  · subst a; have := neg e₂ hp₂ b; rw [r₂.1 b] at h; simp only [zero_add] at h; linarith [hg₁.2]
  · subst a; subst b; exact ⟨rfl, by linarith⟩
  · subst a; have := pos e₂ b; rw [r₂.2 b] at h; simp only [zero_add] at h; linarith [hg₁.1]
  · rw [r₁.2 a, r₂.1 b] at h; linarith
  · subst b; have := pos e₁ a; rw [r₁.2 a] at h; simp only [zero_add] at h; linarith [hg₂.1]
  · rw [r₁.2 a, r₂.2 b] at h ⊢; exact ⟨by linarith, rfl⟩

/-- Two operators diagonal in one Hilbert basis, whose summed multipliers separate the pairs of
multipliers: every eigenvector of the sum is a joint eigenvector. -/
theorem joint_eigen_of_sum {R Γ : Op} (hR : R.IsSymmetric) (hΓ : Γ.IsSymmetric)
    (b : HilbertBasis ℕ ℂ H) {r g : ℕ → ℝ} (hRb : ∀ i, R (b i) = (r i : ℂ) • b i)
    (hΓb : ∀ i, Γ (b i) = (g i : ℂ) • b i)
    (hinj : ∀ i j, r i + g i = r j + g j → r i = r j ∧ g i = g j) {y : H} (hy : y ≠ 0) {e : ℝ}
    (he : (R + Γ) y = (e : ℂ) • y) :
    ∃ j, R y = (r j : ℂ) • y ∧ Γ y = (g j : ℂ) • y := by
  have hRi (k : ℕ) : inner ℂ (b k) (R y) = (r k : ℂ) * inner ℂ (b k) y := by
    have h := hR (b k) y
    change inner ℂ (R (b k)) y = inner ℂ (b k) (R y) at h
    rw [← h, hRb, inner_smul_left, Complex.conj_ofReal]
  have hΓi (k : ℕ) : inner ℂ (b k) (Γ y) = (g k : ℂ) * inner ℂ (b k) y := by
    have h := hΓ (b k) y
    change inner ℂ (Γ (b k)) y = inner ℂ (b k) (Γ y) at h
    rw [← h, hΓb, inner_smul_left, Complex.conj_ofReal]
  have hcoef (k : ℕ) (hk : inner ℂ (b k) y ≠ 0) : r k + g k = e := by
    have h1 : inner ℂ (b k) ((R + Γ) y) = ((r k + g k : ℝ) : ℂ) * inner ℂ (b k) y := by
      rw [ContinuousLinearMap.add_apply, inner_add_right, hRi, hΓi]
      push_cast; ring
    rw [he, inner_smul_right] at h1
    exact_mod_cast (mul_right_cancel₀ hk h1).symm
  obtain ⟨j, hj⟩ : ∃ j, inner ℂ (b j) y ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (eq_zero_of_inner_basis b h)
  have hk (k : ℕ) (h0 : inner ℂ (b k) y ≠ 0) : r k = r j ∧ g k = g j :=
    hinj k j (by rw [hcoef k h0, hcoef j hj])
  refine ⟨j, ?_, ?_⟩
  · rw [← sub_eq_zero]
    apply eq_zero_of_inner_basis b
    intro k
    rw [inner_sub_right, inner_smul_right, hRi]
    by_cases h0 : inner ℂ (b k) y = 0
    · simp [h0]
    · rw [(hk k h0).1, sub_self]
  · rw [← sub_eq_zero]
    apply eq_zero_of_inner_basis b
    intro k
    rw [inner_sub_right, inner_smul_right, hΓi]
    by_cases h0 : inner ℂ (b k) y = 0
    · simp [h0]
    · rw [(hk k h0).2, sub_self]

theorem densityMatrix_vector_eq {D : DensityMatrix} {L : Lattice} {w : Cell → ℝ} {κ : K}
    {E : Eigenbasis L w κ} (h : D.φ = E.φ) (i : ℕ) : D.vector i = hilbertBasis E i := by
  rw [hilbertBasis_apply]
  apply Lp.ext
  filter_upwards [(D.memL2 i).coeFn_toLp, (E.memL2 i).coeFn_toLp] with x h1 h2
  change ((D.memL2 i).toLp (D.φ i) : Cell → ℂ) x = ((E.memL2 i).toLp (E.φ i) : Cell → ℂ) x
  rw [h1, h2, h]

/-- **One fibre.** Every complete orthonormal eigenbasis of the shifted resolvent plus the limit
occupation, with any pointwise representatives, is a weak eigenbasis of the fibre Hamiltonian
and the orbitals of a density matrix whose operator is the limit occupation, filled below zero
energy and empty above. -/
theorem fibre_selected_matrix (L : Lattice) {w : Cell → ℝ} (hw : MemLp w 2 μcell) {κ : K}
    (hκ : κ ∈ BZ) {S : ℝ} (hS : 0 < S) (R Γ : Op) (hRs : (R : H →ₗ[ℂ] H).IsSymmetric)
    (hR : ∀ (E : Eigenbasis L w κ) (i : ℕ), 1 ≤ E.ε i + S ∧
      R (hilbertBasis E i) = (((E.ε i + S)⁻¹ : ℝ) : ℂ) • hilbertBasis E i)
    (hΓq : ∀ x, (inner ℂ x (Γ x)).im = 0 ∧ 0 ≤ (inner ℂ x (Γ x)).re ∧
      (inner ℂ x (Γ x)).re ≤ 2 * ‖x‖ ^ 2)
    (rule : ∀ (E : Eigenbasis L w κ) (i : ℕ),
      (E.ε i < 0 → Γ (hilbertBasis E i) = (2 : ℂ) • hilbertBasis E i) ∧
      (0 < E.ε i → Γ (hilbertBasis E i) = 0))
    (B : ℕ → H) (hBo : Orthonormal ℂ B)
    (hBd : ⊤ ≤ (Submodule.span ℂ (Set.range B)).topologicalClosure)
    (hBe : ∀ i, ∃ e : ℝ, (R + Γ) (B i) = (e : ℂ) • B i)
    (φ : ℕ → Cell → ℂ) (hφ : ∀ i, φ i =ᵐ[μcell] B i) :
    ∃ (E' : Eigenbasis L w κ) (D' : DensityMatrix), E'.φ = φ ∧ D'.φ = φ ∧
      (∀ i, D'.n i = (inner ℂ (B i) (Γ (B i))).re) ∧ D'.operator = Γ ∧
      ∀ i, (E'.ε i < 0 → D'.n i = 2) ∧ (0 < E'.ε i → D'.n i = 0) := by
  classical
  have hΓs := isSymmetric_of_capTwo Γ hΓq
  obtain ⟨D, E, hDE, hDop, hfill⟩ := fibre_ground_matrix L hw hκ Γ hΓq rule
  set b := hilbertBasis E
  let r : ℕ → ℝ := fun k => (E.ε k + S)⁻¹
  have hRb (k : ℕ) : R (b k) = (r k : ℂ) • b k := (hR E k).2
  have hΓb (k : ℕ) : Γ (b k) = (D.n k : ℂ) • b k := by
    rw [← densityMatrix_vector_eq hDE k, ← hDop, D.operator_vector]
  have hinj (i j : ℕ) (h : r i + D.n i = r j + D.n j) : r i = r j ∧ D.n i = D.n j :=
    shifted_occupation_inj hS (hR E i).1 (hR E j).1 ⟨D.occ_nonneg i, D.occ_le_two i⟩
      ⟨D.occ_nonneg j, D.occ_le_two j⟩ (hfill i) (hfill j) h
  have hjoint (i : ℕ) : ∃ j, R (B i) = (r j : ℂ) • B i ∧ Γ (B i) = (D.n j : ℂ) • B i := by
    obtain ⟨e, he⟩ := hBe i
    exact joint_eigen_of_sum hRs hΓs b hRb hΓb hinj (hBo.ne_zero i) he
  choose j hjR hjΓ using hjoint
  have hBnorm (i : ℕ) : ‖B i‖ = 1 := hBo.norm_eq_one i
  have hφL2 (i : ℕ) : MemLp (φ i) 2 μcell := (Lp.memLp (B i)).ae_eq (hφ i).symm
  have hφto (i : ℕ) : (hφL2 i).toLp (φ i) = B i := by
    apply Lp.ext
    filter_upwards [(hφL2 i).coeFn_toLp, hφ i] with x h1 h2
    rw [h1, h2]
  have hinner (i k : ℕ) : inner2 (φ i) (φ k) = inner ℂ (B i) (B k) := by
    rw [← MeasurableEigen.inner_toLp_eq_inner2 (hφL2 i) (hφL2 k), hφto, hφto]
  -- each selected vector is a finite combination of eigenvectors with one energy
  have hweak (i : ℕ) : IsWeakEigen L w κ (φ i) (E.ε (j i)) := by
    set ej := E.ε (j i)
    have hfin : {k | E.ε k ≤ ej}.Finite := finite_energy_le L hw hκ E ej
    have hfin' : {k | E.ε k = ej}.Finite := hfin.subset fun k hk => by
      simp only [Set.mem_setOf_eq] at hk ⊢
      exact hk.le
    set J := hfin'.toFinset
    have hJ (k : ℕ) : k ∈ J ↔ E.ε k = ej := by simp [J]
    have hcoef (k : ℕ) (hk : k ∉ J) : inner ℂ (b k) (B i) = 0 := by
      have h1 := hRs (b k) (B i)
      change inner ℂ (R (b k)) (B i) = inner ℂ (b k) (R (B i)) at h1
      rw [hRb, hjR i, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
      have hne : r k ≠ r (j i) := by
        intro h
        apply hk
        rw [hJ]
        have := inv_inj.mp h
        linarith
      have hne' : ((r k : ℝ) : ℂ) - r (j i) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
      have : ((r k : ℂ) - r (j i)) * inner ℂ (b k) (B i) = 0 := by rw [sub_mul, h1, sub_self]
      exact (mul_eq_zero.mp this).resolve_left hne'
    have hsum : B i = ∑ k ∈ J, inner ℂ (b k) (B i) • b k := by
      have h1 := b.hasSum_repr (B i)
      simp only [HilbertBasis.repr_apply_apply] at h1
      exact h1.unique (hasSum_sum_of_ne_finset_zero fun k hk => by rw [hcoef k hk, zero_smul])
    obtain ⟨u, hu, hu2, hut⟩ := weakEigen_of_finite_combination hw.aestronglyMeasurable E J
      (fun k hk => (hJ k).mp hk) (fun k => inner ℂ (b k) (B i))
    rw [← hsum] at hut
    have hae : u =ᵐ[μcell] φ i := by
      have h1 := hu2.coeFn_toLp
      rw [hut] at h1
      exact h1.symm.trans (hφ i).symm
    exact MeasurableEigen.isWeakEigen_congr_ae hae hu
  let E' : Eigenbasis L w κ :=
    { φ := φ
      ε := fun i => E.ε (j i)
      memL2 := hφL2
      orthonormal := fun i k => by
        rw [hinner]
        exact orthonormal_iff_ite.mp hBo i k
      complete := fun f hf horth => by
        have hz : hf.toLp f = 0 := by
          have hperp : hf.toLp f ∈ (Submodule.span ℂ (Set.range B))ᗮ := by
            rw [Submodule.mem_orthogonal]
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨i, rfl⟩
              rw [← hφto i, MeasurableEigen.inner_toLp_eq_inner2]
              exact horth i
            · exact inner_zero_left _
            · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
            · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
          have hbot : (Submodule.span ℂ (Set.range B))ᗮ = ⊥ := by
            rw [← Submodule.orthogonal_closure, top_le_iff.mp hBd, Submodule.top_orthogonal_eq_bot]
          rw [hbot] at hperp
          exact (Submodule.mem_bot ℂ).mp hperp
        have h := hf.coeFn_toLp
        rw [hz] at h
        exact h.symm.trans (Lp.coeFn_zero ℂ 2 μcell)
      eigen := hweak }
  have hocc (i : ℕ) : D.n (j i) = (inner ℂ (B i) (Γ (B i))).re := by
    rw [hjΓ i, inner_smul_right, inner_self_eq_norm_sq_to_K, hBnorm]
    simp
  have hfinite : {i | D.n (j i) ≠ 0}.Finite := by
    refine (finite_energy_le L hw hκ E' 0).subset fun i hi => ?_
    simp only [Set.mem_setOf_eq] at hi ⊢
    by_contra hpos
    exact hi ((hfill (j i)).2 (lt_of_not_ge hpos))
  let D' : DensityMatrix :=
    { φ := φ
      n := fun i => D.n (j i)
      memL2 := hφL2
      orthonormal := fun i k => by
        rw [hinner]
        exact orthonormal_iff_ite.mp hBo i k
      occ_nonneg := fun i => D.occ_nonneg _
      occ_le_two := fun i => D.occ_le_two _
      trace_summable := summable_of_ne_finset_zero (s := hfinite.toFinset)
        fun i hi => by simpa [Set.Finite.mem_toFinset] using hi }
  have hD'v (i : ℕ) : D'.vector i = B i := hφto i
  refine ⟨E', D', rfl, rfl, hocc, ?_, fun i => hfill (j i)⟩
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (top_le_iff.mp hBd))
  rintro _ ⟨i, rfl⟩
  rw [← hD'v i, D'.operator_vector, hD'v i, hjΓ i]

/-- Weak measurability of an operator field from the measurability of its Fourier columns. -/
theorem aestronglyMeasurable_of_columns {K' : Type*} [MeasurableSpace K'] {ν : Measure K'}
    {T : K' → Op} (hT : ∀ b, AEStronglyMeasurable (fun κ => T κ (fourierVector b)) ν) (x : H) :
    AEStronglyMeasurable (fun κ => T κ x) ν := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Z))
    (f := fun s κ => ∑ a ∈ s, inner ℂ (fourierVector a) x • T κ (fourierVector a))
    (fun s => ?_) (Eventually.of_forall fun κ => ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun a _ => (hT a).fun_const_smul _
  · have h : HasSum (fun a => inner ℂ (fourierVector a) x • T κ (fourierVector a)) (T κ x) := by
      simpa only [map_smul] using (fourier_hasSum x).mapL (T κ)
    exact h

/-- **Ground occupation from fixed-target cooling.** From the β-uniform cooling bound, the
weak L² limit `w` of the cooling potentials of the fixed positive H² target `n` carries a
`GroundOccupation` at chemical level `0` whose filling is `A.vol ∫ n` and whose density is
exactly `n`; the cubic residual of `w` is finite. RealAnalysis, occupations and the joint density
are measurable through `exists_measurable_eigenbasis`; no measurable-selection input is used. -/
theorem cooling_ground_occupation (A : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g)
    (hg : MemLp g 2 μcell) (bound : FixedTargetCoolingBound A n g) :
    ∃ (w : Cell → ℝ) (G : GroundOccupation A w 0 (A.vol * ∫ x, n x ∂μcell)),
      MemLp w 2 μcell ∧ MemLp (fun x => w x - g x / (4 * n x)) 3 μcell ∧
      G.density =ᵐ[μcell] n := by
  classical
  obtain ⟨β, hβ, u, B, w, T, Γ, -, hw, hwr, -, hΓ, -, hpsd, hsum, hint, hle, hkin, hdens,
    hrule⟩ := cooling_ground_spectral A hn hm floor lap hg bound
  -- the shifted resolvent field of the limit potential
  have hW : 0 ≤ (eLpNorm w 2 μcell).toReal := ENNReal.toReal_nonneg
  have hwW : eLpNorm w 2 μcell ≤ ENNReal.ofReal (eLpNorm w 2 μcell).toReal := by
    rw [ENNReal.ofReal_toReal hw.eLpNorm_ne_top]
  obtain ⟨S, hS, shift⟩ := ContinuumTarget.joint_fibre_resolvent A hW
  have hw2 : MemLp w (ENNReal.ofReal 2) μcell := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact hw
  let F : ∀ κ : K, Eigenbasis A w κ := fun κ =>
    (Passage.exists_eigenbasis_of_memLp A (p := 2) (by norm_num) hw2 κ).some
  have gF (κ : K) (hκ : κ ∈ BZ) : ∀ i, 1 ≤ (F κ).ε i + S := by
    obtain ⟨-, g, -⟩ := shift (fun _ => ⟨κ, hκ⟩) ⟨κ, hκ⟩ (fun _ => F κ) (F κ) (fun _ => hwW)
      hwW (fun f _ => tendsto_const_nhds) tendsto_const_nhds
    exact g
  let R : K → Op := fun κ => if hκ : κ ∈ BZ then spectralResolvent (F κ) S (gF κ hκ) else 0
  have hRbasis (κ : K) (hκ : κ ∈ BZ) (E : Eigenbasis A w κ) (i : ℕ) : 1 ≤ E.ε i + S ∧
      R κ (hilbertBasis E i) = (((E.ε i + S)⁻¹ : ℝ) : ℂ) • hilbertBasis E i := by
    obtain ⟨gE, gF₀, hlim⟩ := shift (fun _ => ⟨κ, hκ⟩) ⟨κ, hκ⟩ (fun _ => E) (F κ)
      (fun _ => hwW) hwW (fun f _ => tendsto_const_nhds) tendsto_const_nhds
    have hReq : spectralResolvent E S (gE 0) = spectralResolvent (F κ) S (gF κ hκ) :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    refine ⟨gE 0 i, ?_⟩
    simp only [R, dif_pos hκ]
    rw [← hReq, spectralResolvent_basis]
  have hRsym (κ : K) : (R κ : H →ₗ[ℂ] H).IsSymmetric := by
    by_cases hκ : κ ∈ BZ
    · have h := spectralResolvent_isSelfAdjoint (F κ) S (gF κ hκ)
      have he : R κ = spectralResolvent (F κ) S (gF κ hκ) := by simp only [R, dif_pos hκ]
      rw [he]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h
    · have he : R κ = 0 := by simp only [R, dif_neg hκ]
      rw [he]
      intro x y
      simp
  have hRmeas (x : H) : AEStronglyMeasurable (fun κ => R κ x) zoneMeasure := by
    have hon : ContinuousOn R BZ := by
      rw [continuousOn_iff_continuous_restrict]
      change Continuous fun k : BZ => R k.val
      have he : (fun k : BZ => R k.val) =
          fun k : BZ => spectralResolvent (F k.val) S (gF k.val k.2) := by
        funext k
        simp only [R, dif_pos k.2]
      rw [he]
      apply continuous_iff_continuousAt.mpr
      intro k
      apply tendsto_nhds_iff_seq_tendsto.mpr
      intro ks hks
      obtain ⟨gE, gF', hlim⟩ := shift ks k (fun j => F (ks j).val) (F k.val) (fun _ => hwW) hwW
        (fun f _ => tendsto_const_nhds) hks
      exact hlim
    exact ((ContinuousLinearMap.apply ℂ H x).continuous.comp_continuousOn hon).aestronglyMeasurable
      measurableSet_BZ
  -- the limit occupation operator field
  let good (κ : K) : Prop := (∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn (fun a b => Γ a b κ) S c) ∧
    Summable fun a => (Γ a a κ).re
  let Γop : K → Op := fun κ => if h : good κ then fourierFieldOperator h.1 h.2 else 0
  have hgood : ∀ᵐ κ ∂zoneMeasure, good κ := by
    filter_upwards [hpsd, hsum] with κ h1 h2 using ⟨h1, h2⟩
  have hΓeq (κ : K) (h : good κ) : Γop κ = fourierFieldOperator h.1 h.2 := by
    simp only [Γop, dif_pos h]
  have hΓmeas : ∀ x, AEStronglyMeasurable (fun κ => Γop κ x) zoneMeasure := by
    apply aestronglyMeasurable_of_columns
    intro b
    apply aestronglyMeasurable_of_fourier
    intro a
    refine (hΓ a b).aestronglyMeasurable.congr ?_
    filter_upwards [hgood] with κ hκ
    rw [hΓeq κ hκ, fourierFieldOperator_entry]
  -- on almost every fibre the sum is diagonal with separated nonzero eigenvalues
  have hdiag : ∀ᵐ κ ∂zoneMeasure, Nonempty (DiagData (R κ + Γop κ) 3) := by
    filter_upwards [hgood, hrule, ae_restrict_mem measurableSet_BZ] with κ hκ hrk hBZ
    have hq := fourierFieldOperator_quadratic hκ.1 hκ.2
    have hrk' := hrk hκ.1 hκ.2
    rw [← hΓeq κ hκ] at hq hrk'
    obtain ⟨D, E, hDE, hDop, hfill⟩ := fibre_ground_matrix A hw hBZ (Γop κ) hq hrk'
    have hΓb (i : ℕ) : Γop κ (hilbertBasis E i) = (D.n i : ℂ) • hilbertBasis E i := by
      rw [← densityMatrix_vector_eq hDE i, ← hDop, D.operator_vector]
    have hr (i : ℕ) : 0 < (E.ε i + S)⁻¹ ∧ (E.ε i + S)⁻¹ ≤ 1 :=
      ⟨inv_pos.mpr (by linarith [(hRbasis κ hBZ E i).1]),
        inv_le_one_of_one_le₀ (hRbasis κ hBZ E i).1⟩
    refine ⟨{ b := hilbertBasis E
              ev := fun i => (E.ε i + S)⁻¹ + D.n i
              eigen := fun i => ?_
              bound := fun i => ?_
              ev_ne := fun i => ?_
              discrete := fun δ hδ => ?_ }⟩
    · rw [ContinuousLinearMap.add_apply, (hRbasis κ hBZ E i).2, hΓb, ← add_smul]
      push_cast
      rfl
    · rw [abs_of_nonneg (by linarith [(hr i).1, D.occ_nonneg i])]
      linarith [(hr i).2, D.occ_le_two i]
    · linarith [(hr i).1, D.occ_nonneg i]
    · refine (finite_energy_le A hw hBZ E (max (2 / δ - S) 0)).subset fun i hi => ?_
      simp only [Set.mem_setOf_eq] at hi ⊢
      by_contra hgt
      push Not at hgt
      have hpos : 0 < E.ε i := lt_of_le_of_lt (le_max_right _ _) hgt
      have hn0 := (hfill i).2 hpos
      have h1 : 2 / δ - S < E.ε i := lt_of_le_of_lt (le_max_left _ _) hgt
      have h2 : 2 / δ < E.ε i + S := by linarith
      have h3 : (E.ε i + S)⁻¹ < δ / 2 := by
        rw [inv_lt_comm₀ (by linarith [(hRbasis κ hBZ E i).1]) (by positivity), inv_div]
        exact h2
      rw [hn0, add_zero, abs_of_pos (hr i).1] at hi
      linarith
  obtain ⟨Bv, hBm, hBae⟩ := exists_measurable_eigenbasis
    (T := fun κ => R κ + Γop κ) (fun x => (hRmeas x).add (hΓmeas x)) hdiag
  choose Φ hΦm hΦ using fun i => exists_joint_representative (hBm i)
  -- the fibres on which the selected eigenbasis gives the occupation
  let P (κ : K) : Prop := good κ ∧ κ ∈ BZ ∧
    (∀ (E : Eigenbasis A w κ) (i : ℕ),
      (E.ε i < 0 → Γop κ (hilbertBasis E i) = (2 : ℂ) • hilbertBasis E i) ∧
      (0 < E.ε i → Γop κ (hilbertBasis E i) = 0)) ∧
    Orthonormal ℂ (Bv κ) ∧ ⊤ ≤ (Submodule.span ℂ (Set.range (Bv κ))).topologicalClosure ∧
    ∀ i, ∃ e : ℝ, (R κ + Γop κ) (Bv κ i) = (e : ℂ) • Bv κ i
  have hP : ∀ᵐ κ ∂zoneMeasure, P κ := by
    filter_upwards [hgood, hrule, ae_restrict_mem measurableSet_BZ, hBae] with κ hκ hrk hBZ hB
    refine ⟨hκ, hBZ, ?_, hB⟩
    rw [hΓeq κ hκ]
    exact hrk hκ.1 hκ.2
  let G' : Set K := (toMeasurable zoneMeasure {κ | P κ}ᶜ)ᶜ
  have hG'sub (κ : K) (hκ : κ ∈ G') : P κ := by
    by_contra h
    exact hκ (subset_toMeasurable zoneMeasure {κ | P κ}ᶜ h)
  have hG'ae : ∀ᵐ κ ∂zoneMeasure, κ ∈ G' := by
    have h0 : zoneMeasure {κ | P κ}ᶜ = 0 := hP
    change zoneMeasure (G'ᶜ) = 0
    simp only [G', compl_compl, measure_toMeasurable]
    exact h0
  have hfib (κ : K) (hκ : κ ∈ G') : ∃ (E' : Eigenbasis A w κ) (D' : DensityMatrix),
      E'.φ = (fun i x => Φ i (κ, x)) ∧ D'.φ = (fun i x => Φ i (κ, x)) ∧
      (∀ i, D'.n i = (inner ℂ (Bv κ i) (Γop κ (Bv κ i))).re) ∧ D'.operator = Γop κ ∧
      ∀ i, (E'.ε i < 0 → D'.n i = 2) ∧ (0 < E'.ε i → D'.n i = 0) := by
    obtain ⟨hκg, hBZ, hrk, hBo, hBd, hBe⟩ := hG'sub κ hκ
    have hq := fourierFieldOperator_quadratic hκg.1 hκg.2
    rw [← hΓeq κ hκg] at hq
    exact fibre_selected_matrix A hw hBZ hS (R κ) (Γop κ) (hRsym κ) (hRbasis κ hBZ) hq hrk
      (Bv κ) hBo hBd hBe (fun i x => Φ i (κ, x)) (fun i => hΦ i κ)
  let D0 : DensityMatrix :=
    { φ := (F 0).φ
      n := fun _ => 0
      memL2 := (F 0).memL2
      orthonormal := (F 0).orthonormal
      occ_nonneg := fun _ => le_refl 0
      occ_le_two := fun _ => by norm_num
      trace_summable := summable_zero }
  let D : K → DensityMatrix := fun κ => if hκ : κ ∈ G' then (hfib κ hκ).choose_spec.choose else D0
  have hDspec (κ : K) (hκ : κ ∈ G') :
      (D κ).φ = (fun i x => Φ i (κ, x)) ∧
      (∀ i, (D κ).n i = (inner ℂ (Bv κ i) (Γop κ (Bv κ i))).re) ∧ (D κ).operator = Γop κ ∧
      ∃ E' : Eigenbasis A w κ, (D κ).φ = E'.φ ∧
        ∀ i, (E'.ε i < 0 → (D κ).n i = 2) ∧ (0 < E'.ε i → (D κ).n i = 0) := by
    have h := (hfib κ hκ).choose_spec.choose_spec
    simp only [D, dif_pos hκ]
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, (hfib κ hκ).choose, h.2.1.trans h.1.symm, h.2.2.2.2⟩
  -- measurability of the occupations, orbitals and joint density
  have hnf (i : ℕ) : AEStronglyMeasurable
      (fun κ => (inner ℂ (Bv κ i) (Γop κ (Bv κ i))).re) zoneMeasure :=
    Complex.continuous_re.comp_aestronglyMeasurable ((hBm i).aestronglyMeasurable.inner
      (aestronglyMeasurable_apply hΓmeas (hBm i).aestronglyMeasurable))
  have mo (i : ℕ) : AEStronglyMeasurable (fun κ => (D κ).n i) zoneMeasure := by
    refine (hnf i).congr ?_
    filter_upwards [hG'ae] with κ hκ
    exact ((hDspec κ hκ).2.1 i).symm
  have hvec (κ : K) (hκ : κ ∈ G') (i : ℕ) : (D κ).vector i = Bv κ i := by
    apply Lp.ext
    filter_upwards [((D κ).memL2 i).coeFn_toLp, hΦ i κ] with x h1 h2
    change (((D κ).memL2 i).toLp ((D κ).φ i) : Cell → ℂ) x = _
    rw [h1, (hDspec κ hκ).1]
    exact h2
  have mv (i : ℕ) : AEStronglyMeasurable (fun κ => (D κ).vector i) zoneMeasure := by
    refine (hBm i).aestronglyMeasurable.congr ?_
    filter_upwards [hG'ae] with κ hκ
    exact (hvec κ hκ i).symm
  have md : AEStronglyMeasurable (fun p : K × Cell => (D p.1).density p.2)
      (zoneMeasure.prod μcell) := by
    let Ψ : K × Cell → ℝ := fun p => (∑' i, ENNReal.ofReal
      ((inner ℂ (Bv p.1 i) (Γop p.1 (Bv p.1 i))).re * ‖Φ i p‖ ^ 2)).toReal
    have hΨ : AEStronglyMeasurable Ψ (zoneMeasure.prod μcell) := by
      refine (AEMeasurable.ennreal_toReal (AEMeasurable.tsum fun i => ?_)).aestronglyMeasurable
      refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
      exact ((hnf i).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul ((hΦm i).measurable.norm.pow_const 2).aemeasurable
    refine hΨ.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG'ae] with p hp
    obtain ⟨hφ, hn, -⟩ := hDspec p.1 hp
    simp only [Ψ, DensityMatrix.density, DensityMatrix.densityENN, hφ, hn]
  have hentry : ∀ᵐ κ ∂zoneMeasure, ∀ a b, fourierEntry (D κ) a b = Γ a b κ := by
    filter_upwards [hG'ae] with κ hκ a b
    obtain ⟨hκg, -⟩ := hG'sub κ hκ
    rw [fourierEntry, (hDspec κ hκ).2.2.1, hΓeq κ hκg, fourierFieldOperator_entry]
  have hspec : ∀ᵐ κ ∂zoneMeasure, ∃ E : Eigenbasis A w κ, (D κ).φ = E.φ ∧
      ∀ i, (E.ε i < 0 → (D κ).n i = 2) ∧ (0 < E.ε i → (D κ).n i = 0) := by
    filter_upwards [hG'ae] with κ hκ
    exact (hDspec κ hκ).2.2.2
  have hpos : 0 < ∫ x, n x ∂μcell := by
    have h := integral_mono (integrable_const m) lap.1 floor
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    linarith
  obtain ⟨G, -, hG⟩ := groundOccupation_of_limit_field A lap.1 hpos hΓ hint hle hkin hdens D
    hentry hspec mo mv md
  exact ⟨w, G, hw, hwr, hG⟩

end ThermalCrystals.Ground

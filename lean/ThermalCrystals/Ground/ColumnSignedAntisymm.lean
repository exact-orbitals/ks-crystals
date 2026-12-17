import ThermalCrystals.Ground.ColumnPointTraceDensity

/-!
# Signed spectator antisymmetry of columns

`ColumnSpectatorSymm` (permutation invariance of `‖v‖²`) is the symmetry premise of
`isColumnDensity_columnPointDensity`. This file supplies it in signed form.

* `fermion_ae_perm_eq_sign`: a vector of `FermionSpace S N` satisfies
  `ψ (c ∘ π) = sign π * ψ c` for almost every configuration `c`.
* `tagJoin_ae_spectator_antisymm`, `tagJoin_ae_fibre_antisymm`: the same with the tag slot
  fixed and `σ` permuting the spectators, `ψ(x, y ∘ σ) = sign σ * ψ(x, y)`, jointly a.e. and,
  for almost every tag position `x`, a.e. in the remaining variables.
* `ColumnSpectatorAntisymm S v` is exactly the hypothesis of
  `colTrace_spectatorSymm_of_antisymm`; `ColumnSpectatorAntisymm.spectatorSymm` applies it.
* `columnSpectatorAntisymm_of_levels`: a column whose entries are `a x k * ψ_k(x, ·)` with every
  `ψ_k` antisymmetric is signed antisymmetric at almost every tag position `x`;
  `colTrace_groundColumn_antisymm` is the case of the ground column `E.column`.
* Closure: the signed antisymmetric columns form a closed complex subspace
  `columnAntisymmSubspace S n`, so they are stable under finite linear combinations,
  scalars and normalisation (`columnSpectatorAntisymm_smul`),
  multiplication by a permutation-invariant symbol (`columnSpectatorAntisymm_of_ae_mul`),
  and limits (`columnSpectatorAntisymm_of_tendsto`).

The symmetry is in the spectator variables only; the tag position is a parameter (for a fixed
column) or the differentiation variable (for a column-valued function).
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

/-! ## Signed antisymmetry of a fermion vector, a.e. -/

section Fermion

/-- **Signed antisymmetry a.e.** A vector of `FermionSpace S N` changes by the sign of the
permutation: `ψ (c ∘ π) = sign π * ψ c` for almost every configuration `c`. -/
theorem fermion_ae_perm_eq_sign {S : Lattice} {N : ℕ} {ψ : SpaceSpinL2 S N}
    (hψ : ψ ∈ FermionSpace S N) (π : Equiv.Perm (Fin N)) :
    ∀ᵐ c ∂fermionConfigMeasure S N, ψ (c ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ c := by
  have hsign := (mem_fermionSpace ψ).1 hψ π
  filter_upwards [fermionPerm_apply_ae π ψ, Lp.coeFn_smul ((Equiv.Perm.sign π : ℤ) : ℂ) ψ]
    with c h₁ h₂
  rw [hsign] at h₁
  rw [← h₁, h₂, Pi.smul_apply, smul_eq_mul]

/-- The lift of a spectator permutation to all `N = n + 1` electrons, fixing the tag slot. -/
def spectatorLiftPerm {N n : ℕ} (hN : N = n + 1) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin N) :=
  (finCongr hN).trans ((Equiv.Perm.decomposeFin.symm (0, σ)).trans (finCongr hN).symm)

/-- The lifted permutation has the sign of the spectator permutation. -/
theorem sign_spectatorLiftPerm {N n : ℕ} (hN : N = n + 1) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (spectatorLiftPerm hN σ) = Equiv.Perm.sign σ := by
  rw [spectatorLiftPerm, ← Equiv.trans_assoc, Equiv.Perm.sign_trans_trans_symm,
    Equiv.Perm.decomposeFin.symm_sign]
  simp

/-- Permuting the spectators before reinserting the tag is permuting the electrons by the
lifted permutation. -/
theorem tagJoin_comp_spectatorLiftPerm {N n : ℕ} (hN : N = n + 1) (σ : Equiv.Perm (Fin n))
    (t : Cell × Fin 2) (q : Fin n → Cell × Fin 2) :
    tagJoin hN (t, q ∘ σ) = tagJoin hN (t, q) ∘ spectatorLiftPerm hN σ := by
  funext i
  simp only [Function.comp_apply, tagJoin_apply, spectatorLiftPerm, Equiv.trans_apply,
    finCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_eq_self]
  generalize Fin.cast hN i = j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp

/-- **Levelwise signed antisymmetry in the spectators.** For `ψ ∈ FermionSpace S N` and a
permutation `σ` of the `n` spectators, `ψ(t, q ∘ σ) = sign σ * ψ(t, q)` for almost every tag
`t` and spectator configuration `q` (the tag slot is fixed). -/
theorem tagJoin_ae_spectator_antisymm {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    {ψ : SpaceSpinL2 S N} (hψ : ψ ∈ FermionSpace S N) (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ w ∂(spaceSpinMeasure S).prod (fermionConfigMeasure S n),
      ψ (tagJoin hN (w.1, w.2 ∘ σ)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ (tagJoin hN w) := by
  have h1 := fermion_ae_perm_eq_sign hψ (spectatorLiftPerm hN σ)
  have h2 := (measurePreserving_tagJoin S hN).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with w hw
  rw [tagJoin_comp_spectatorLiftPerm, ← sign_spectatorLiftPerm hN σ]
  exact hw

/-- **Fibrewise form.** For almost every tag position `x`, for almost every tag spin and
spectator configuration `y`, `ψ((x, y.1), y.2 ∘ σ) = sign σ * ψ((x, y.1), y.2)`. -/
theorem tagJoin_ae_fibre_antisymm {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    {ψ : SpaceSpinL2 S N} (hψ : ψ ∈ FermionSpace S N) (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ x ∂cellMeasure S, ∀ᵐ y ∂(Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n),
      ψ (tagJoin hN ((x, y.1), y.2 ∘ σ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ (tagJoin hN ((x, y.1), y.2)) := by
  have h2 := tagJoin_ae_spectator_antisymm hN hψ σ
  have h3 := (MeasurePreserving.symm _ (measurePreserving_prodAssoc (cellMeasure S)
    (Measure.count : Measure (Fin 2)) (fermionConfigMeasure S n))).quasiMeasurePreserving.ae h2
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with x hx
  filter_upwards [hx] with y hy
  exact hy

end Fermion

/-! ## Signed antisymmetric columns -/

section Column

variable {S : Lattice} {n : ℕ}

/-- A column is signed antisymmetric in the spectators:
`v(k, s, q ∘ σ) = sign σ * v(k, s, q)` a.e., for every permutation `σ` of the spectators. This
is the hypothesis of `colTrace_spectatorSymm_of_antisymm`. -/
def ColumnSpectatorAntisymm (S : Lattice) {n : ℕ} (v : ColumnSpace S n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
    v (p.1, p.2.1, p.2.2 ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * v p

/-- A signed antisymmetric column has the spectator symmetry `ColumnSpectatorSymm`. -/
theorem ColumnSpectatorAntisymm.spectatorSymm {v : ColumnSpace S n}
    (hv : ColumnSpectatorAntisymm S v) : ColumnSpectatorSymm S v :=
  colTrace_spectatorSymm_of_antisymm S v hv

/-- A property that holds a.e. in every fibre over `ℕ` holds a.e. for `count × ν`. -/
private theorem colAnti_ae_count_prod {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    {P : ℕ × β → Prop} (h : ∀ k, ∀ᵐ y ∂ν, P (k, y)) :
    ∀ᵐ p ∂((Measure.count : Measure ℕ).prod ν), P p := by
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ k, ({k} : Set ℕ) ×ˢ {y | ¬ P (k, y)}) ?_
    (measure_iUnion_null fun k => ?_)
  · intro p hp
    exact mem_iUnion.2 ⟨p.1, rfl, hp⟩
  · rw [Measure.prod_prod, ae_iff.1 (h k), mul_zero]

/-- **Columns built from antisymmetric levels.** If the entries of `v x` are
`a x k * ψ_k((x, s), q)` at index `(k, s, q)` (a.e.), with every level `ψ_k` antisymmetric, then
`v x` is signed antisymmetric in the spectators for almost every tag position `x`. -/
theorem columnSpectatorAntisymm_of_levels {N : ℕ} (hN : N = n + 1) {ψ : ℕ → SpaceSpinL2 S N}
    (hψ : ∀ k, ψ k ∈ FermionSpace S N) (a : Cell → ℕ → ℂ) {v : Cell → ColumnSpace S n}
    (hv : ∀ᵐ x ∂cellMeasure S, ⇑(v x) =ᵐ[columnMeasure S n]
      fun p => a x p.1 * ψ p.1 (tagJoin hN ((x, p.2.1), p.2.2))) :
    ∀ᵐ x ∂cellMeasure S, ColumnSpectatorAntisymm S (v x) := by
  have hall : ∀ᵐ x ∂cellMeasure S, ∀ k (σ : Equiv.Perm (Fin n)),
      ∀ᵐ y ∂(Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n),
        ψ k (tagJoin hN ((x, y.1), y.2 ∘ σ)) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ k (tagJoin hN ((x, y.1), y.2)) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    exact tagJoin_ae_fibre_antisymm hN (hψ k)
  filter_upwards [hall, hv] with x hx hvx σ
  have hfun : ∀ᵐ p ∂columnMeasure S n,
      a x p.1 * ψ p.1 (tagJoin hN ((x, p.2.1), p.2.2 ∘ σ)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (a x p.1 * ψ p.1 (tagJoin hN ((x, p.2.1), p.2.2))) := by
    refine colAnti_ae_count_prod fun k => ?_
    filter_upwards [hx k σ] with y hy
    rw [hy, mul_left_comm]
  filter_upwards [(Ground.Transport.colTrace_perm_mp S σ).quasiMeasurePreserving.ae hvx, hvx, hfun]
    with p h1 h2 h3
  rw [h1, h2]
  exact h3

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The ground column is signed antisymmetric** in the spectators at almost every tag
position. -/
theorem colTrace_groundColumn_antisymm (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure (Λ.supercell l hl),
      ColumnSpectatorAntisymm (Λ.supercell l hl) (E.column x) := by
  have hmem : ∀ᵐ x ∂cellMeasure (Λ.supercell l hl),
      MemLp (E.columnFun x) 2 (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    ae_memLp_slice E.columnFun_stronglyMeasurable
      (by rw [E.lintegral_columnFun_total]; exact ENNReal.natCast_lt_top _)
  refine columnSpectatorAntisymm_of_levels (particles_succ M hl) E.member_fermion
    (fun _ k => (Real.sqrt (E.weight k * (M.q * l ^ 3 : ℕ)) : ℂ)) ?_
  filter_upwards [hmem] with x hmx
  exact coeFn_curryL2 hmx

/-! ## Closure properties -/

/-- `v ∘ σ = sign σ • v` in `L²`, as an equation between `L²` vectors. -/
private theorem colAnti_iff_comp (v : ColumnSpace S n) (σ : Equiv.Perm (Fin n)) :
    (∀ᵐ p ∂columnMeasure S n, v (p.1, p.2.1, p.2.2 ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * v p) ↔
      Lp.compMeasurePreserving _ (Ground.Transport.colTrace_perm_mp S σ) v = ((Equiv.Perm.sign σ : ℤ) : ℂ) • v := by
  rw [Lp.ext_iff]
  have h1 := Lp.coeFn_compMeasurePreserving v (Ground.Transport.colTrace_perm_mp S σ)
  have h2 := Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) v
  constructor
  · intro h
    filter_upwards [h1, h2, h] with p a b c
    rw [a, b, Function.comp_apply, c, Pi.smul_apply, smul_eq_mul]
  · intro h
    filter_upwards [h1, h2, h] with p a b c
    exact a.symm.trans (c.trans b)

/-- The signed antisymmetric columns, as a complex subspace of the column space. -/
def columnAntisymmSubspace (S : Lattice) (n : ℕ) : Submodule ℂ (ColumnSpace S n) where
  carrier := {v | ColumnSpectatorAntisymm S v}
  add_mem' {u v} hu hv σ := by
    filter_upwards [(Ground.Transport.colTrace_perm_mp S σ).quasiMeasurePreserving.ae (Lp.coeFn_add u v),
      Lp.coeFn_add u v, hu σ, hv σ] with p h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, mul_add]
  zero_mem' σ := by
    filter_upwards [(Ground.Transport.colTrace_perm_mp S σ).quasiMeasurePreserving.ae
      (Lp.coeFn_zero ℂ 2 (columnMeasure S n)), Lp.coeFn_zero ℂ 2 (columnMeasure S n)]
      with p h1 h2
    rw [h1, h2, Pi.zero_apply, Pi.zero_apply, mul_zero]
  smul_mem' c v hv σ := by
    filter_upwards [(Ground.Transport.colTrace_perm_mp S σ).quasiMeasurePreserving.ae (Lp.coeFn_smul c v),
      Lp.coeFn_smul c v, hv σ] with p h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3, mul_left_comm]

@[simp] theorem mem_columnAntisymmSubspace {v : ColumnSpace S n} :
    v ∈ columnAntisymmSubspace S n ↔ ColumnSpectatorAntisymm S v :=
  Iff.rfl

/-- The signed antisymmetric columns form a closed set. -/
theorem isClosed_columnAntisymmSubspace (S : Lattice) (n : ℕ) :
    IsClosed (columnAntisymmSubspace S n : Set (ColumnSpace S n)) := by
  have hset : (columnAntisymmSubspace S n : Set (ColumnSpace S n)) =
      ⋂ σ : Equiv.Perm (Fin n), {v | Lp.compMeasurePreserving _ (Ground.Transport.colTrace_perm_mp S σ) v =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • v} := by
    ext v
    simp only [SetLike.mem_coe, mem_columnAntisymmSubspace, Set.mem_iInter, Set.mem_ofPred_eq]
    exact forall_congr' fun σ => colAnti_iff_comp v σ
  rw [hset]
  exact isClosed_iInter fun σ => isClosed_eq
    (Lp.compMeasurePreservingₗᵢ ℂ _ (Ground.Transport.colTrace_perm_mp S σ)).continuous (continuous_const_smul _)

/-- **Scalars and normalisation** keep signed antisymmetry, for complex or real scalars (for
example `‖v‖⁻¹ • v`); any scalar type acting on `ℂ` and compatibly on the column space works. -/
theorem columnSpectatorAntisymm_smul {R : Type*} [SMul R ℂ] [SMul R (ColumnSpace S n)]
    [IsScalarTower R ℂ (ColumnSpace S n)] (c : R) {v : ColumnSpace S n}
    (hv : ColumnSpectatorAntisymm S v) : ColumnSpectatorAntisymm S (c • v) := by
  rw [← smul_one_smul ℂ c v]
  exact (columnAntisymmSubspace S n).smul_mem _ hv

/-- Scalar multiples (normalisation) of a signed antisymmetric column are spectator
symmetric. -/
theorem columnSpectatorSymm_smul {R : Type*} [SMul R ℂ] [SMul R (ColumnSpace S n)]
    [IsScalarTower R ℂ (ColumnSpace S n)] (c : R) {v : ColumnSpace S n}
    (hv : ColumnSpectatorAntisymm S v) : ColumnSpectatorSymm S (c • v) :=
  (columnSpectatorAntisymm_smul c hv).spectatorSymm

theorem columnSpectatorAntisymm_sub {u v : ColumnSpace S n} (hu : ColumnSpectatorAntisymm S u)
    (hv : ColumnSpectatorAntisymm S v) : ColumnSpectatorAntisymm S (u - v) :=
  (columnAntisymmSubspace S n).sub_mem hu hv

theorem columnSpectatorAntisymm_zero : ColumnSpectatorAntisymm S (0 : ColumnSpace S n) :=
  (columnAntisymmSubspace S n).zero_mem

/-- **Permutation-invariant symbols** keep signed antisymmetry: if `u = g · v` a.e. and
`g(k, s, q ∘ σ) = g(k, s, q)` a.e. for every `σ`, then `u` is antisymmetric with `v`. -/
theorem columnSpectatorAntisymm_of_ae_mul {u v : ColumnSpace S n} (g : ColumnIndex n → ℂ)
    (hg : ∀ σ : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n, g (p.1, p.2.1, p.2.2 ∘ σ) = g p)
    (hu : ⇑u =ᵐ[columnMeasure S n] fun p => g p * v p) (hv : ColumnSpectatorAntisymm S v) :
    ColumnSpectatorAntisymm S u := fun σ => by
  filter_upwards [(Ground.Transport.colTrace_perm_mp S σ).quasiMeasurePreserving.ae hu, hu, hv σ, hg σ]
    with p h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_left_comm]

/-- The one-hole mask keeps signed antisymmetry: its symbol is permutation invariant. -/
theorem columnSpectatorAntisymm_oneHoleMask (c : Cell) (δ : ℝ) {v : ColumnSpace S n}
    (hv : ColumnSpectatorAntisymm S v) :
    ColumnSpectatorAntisymm S (oneHoleMask S n c δ v) := by
  refine columnSpectatorAntisymm_of_ae_mul (oneHoleComplexSymbol c δ n)
    (fun σ => Eventually.of_forall fun p => ?_) (oneHoleMask_coe S n c δ v) hv
  have hiff : (p.1, p.2.1, p.2.2 ∘ σ) ∈ oneHoleSupport c δ n ↔ p ∈ oneHoleSupport c δ n := by
    simp only [oneHoleSupport, Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  unfold oneHoleComplexSymbol oneHoleSymbol
  by_cases h : p ∈ oneHoleSupport c δ n
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.1 h)]

/-- **Integrals** (Bochner, over any measure) of a column-valued function that is signed
antisymmetric almost everywhere are signed antisymmetric. This covers Fourier coefficients and
mollifications in the tag variable. -/
theorem columnSpectatorAntisymm_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ColumnSpace S n} (hf : ∀ᵐ x ∂μ, ColumnSpectatorAntisymm S (f x)) :
    ColumnSpectatorAntisymm S (∫ x, f x ∂μ) := fun σ => by
  rw [colAnti_iff_comp]
  by_cases hi : Integrable f μ
  · have h1 : Lp.compMeasurePreserving _ (Ground.Transport.colTrace_perm_mp S σ) (∫ x, f x ∂μ) =
        ∫ x, Lp.compMeasurePreserving _ (Ground.Transport.colTrace_perm_mp S σ) (f x) ∂μ :=
      ((Lp.compMeasurePreservingₗᵢ ℂ _
        (Ground.Transport.colTrace_perm_mp S σ)).toContinuousLinearMap.integral_comp_comm hi).symm
    rw [h1, integral_congr_ae (hf.mono fun x hx => (colAnti_iff_comp (f x) σ).1 (hx σ)),
      integral_smul]
  · rw [integral_undef hi, map_zero, smul_zero]

/-- **Limits** of signed antisymmetric columns are signed antisymmetric. -/
theorem columnSpectatorAntisymm_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {F : ι → ColumnSpace S n} {v : ColumnSpace S n} (hF : Tendsto F L (𝓝 v))
    (h : ∀ᶠ i in L, ColumnSpectatorAntisymm S (F i)) : ColumnSpectatorAntisymm S v :=
  (isClosed_columnAntisymmSubspace S n).mem_of_tendsto hF h

end Column

/-! ## Derivatives in the tag variable -/

section Deriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable [NormedSpace ℝ E] {S : Lattice} {n : ℕ}

end Deriv

end Transport

end ThermalCrystals.Ground

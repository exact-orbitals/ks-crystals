import ThermalCrystals.SharedCountCalibratedGradientTransport

/-!
# The count field of the gradient transport of the physical block coordinates

`CalibratedWindow.UnprojectedGradientTransport` (`SharedCountCalibratedGradientTransport`)
has a field `count`: the squared block images of the gradients of a gated ket in the inside
labels of the representative blocks are at most the gradient mass of the ket in the core.
This file proves it for the physical block coordinates `w.regionAPI Jn hJ`, with inside
counts `cnt n = n` and the inside labels `lab n = (Jn n).orderEmbOfFin (hJ n)`.

* `fermionPerm_sectorGradient`: relabelling an antisymmetric `H¹` vector by `σ` carries its
  gradient in the label `l` to the sign of `σ` times its gradient in the label `σ l`.
* `setIntegral_block_sectorGradient_perm`: the gradient mass in the label `σ l` on the block
  `σ J` is the gradient mass in the label `l` on the block `J`.
* `blockGradientMass_eq_of_card_eq`: the gradient mass of the inside labels of a block
  depends only on the number of inside labels.
* `sum_blockGradientMass`: summed over all blocks, the gradient masses of the inside labels
  give the gradient mass in the region.
* `CalibratedWindow.region_gradient_count`: the field `count`.
-/

noncomputable section
open MeasureTheory

namespace ThermalCrystals.PhysicalBoundary
open RegionBlocks

open private disjoint_block from ThermalCrystals.RegionBlockBasis

/-! ### Relabelling and the gradient -/

section Relabel
variable {N : ℕ} (S : Lattice)

/-- A translate evaluates at the displaced configuration. -/
theorem sectorTranslate_apply_ae (h : Fin N → Phys) (f : SpaceSpinL2 S N) :
    ⇑(sectorTranslate S h f) =ᵐ[fermionConfigMeasure S N] fun x => f (sectorDisplace S h x) :=
  Lp.coeFn_compMeasurePreserving f (sectorDisplace_preserving S h)

/-- Displacing the label `l` of a relabelled configuration is relabelling the configuration
displaced in the label `σ l`. -/
theorem sectorDisplace_axis_comp_perm (σ : Equiv.Perm (Fin N)) (l : Fin N) (j : Fin 3) (t : ℝ)
    (x : SectorConfig N) :
    sectorDisplace S (sectorAxis l j t) (x ∘ σ) =
      sectorDisplace S (sectorAxis (σ l) j t) x ∘ σ := by
  funext i
  have h : sectorAxis (σ l) j t (σ i) = sectorAxis l j t i := by
    simp [sectorAxis, Pi.single_apply]
  simp only [sectorDisplace, Function.comp_apply, h]

/-- Relabelling intertwines the translation of the label `l` with that of the label `σ l`. -/
theorem fermionPerm_sectorTranslate_axis (σ : Equiv.Perm (Fin N)) (l : Fin N) (j : Fin 3)
    (t : ℝ) (f : SpaceSpinL2 S N) :
    fermionPerm S σ (sectorTranslate S (sectorAxis l j t) f) =
      sectorTranslate S (sectorAxis (σ l) j t) (fermionPerm S σ f) := by
  apply Lp.ext
  have hσ := perm_preserving S σ
  filter_upwards [fermionPerm_apply_ae σ (sectorTranslate S (sectorAxis l j t) f),
    hσ.quasiMeasurePreserving.ae_eq_comp (sectorTranslate_apply_ae S (sectorAxis l j t) f),
    sectorTranslate_apply_ae S (sectorAxis (σ l) j t) (fermionPerm S σ f),
    (sectorDisplace_preserving S (sectorAxis (σ l) j t)).quasiMeasurePreserving.ae_eq_comp
      (fermionPerm_apply_ae σ f)] with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂ h₄
  rw [h₁, h₂, h₃, h₄, sectorDisplace_axis_comp_perm]

/-- **Relabelling of the gradient.** For an antisymmetric `H¹` vector, relabelling by `σ`
carries the gradient in the label `l` to the sign of `σ` times the gradient in the label
`σ l`. -/
theorem fermionPerm_sectorGradient {f : SpaceSpinL2 S N} (hf : f ∈ FermionSpace S N)
    (hH : sectorMemH1 S f) (σ : Equiv.Perm (Fin N)) (l : Fin N) (j : Fin 3) :
    fermionPerm S σ (sectorGradient S f l j) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • sectorGradient S f (σ l) j := by
  have grad (i : Fin N) :
      HasDerivAt (fun t => sectorTranslate S (sectorAxis i j t) f) (sectorGradient S f i j) 0 :=
    (hasDerivAt_sectorTranslate S f hH i j).differentiableAt.hasDerivAt
  have h₁ : HasDerivAt (fun t => fermionPerm S σ (sectorTranslate S (sectorAxis l j t) f))
      (fermionPerm S σ (sectorGradient S f l j)) 0 := by
    have h := (((fermionPerm S σ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
      ℝ).hasFDerivAt (x := sectorTranslate S (sectorAxis l j 0) f)).comp_hasDerivAt 0 (grad l)
    exact h
  have h₂ : HasDerivAt
      (fun t => ((Equiv.Perm.sign σ : ℤ) : ℂ) • sectorTranslate S (sectorAxis (σ l) j t) f)
      (((Equiv.Perm.sign σ : ℤ) : ℂ) • sectorGradient S f (σ l) j) 0 := by
    have h := (grad (σ l)).const_smul ((Equiv.Perm.sign σ : ℤ) : ℂ)
    exact h
  have he : (fun t => fermionPerm S σ (sectorTranslate S (sectorAxis l j t) f)) =
      fun t => ((Equiv.Perm.sign σ : ℤ) : ℂ) • sectorTranslate S (sectorAxis (σ l) j t) f := by
    funext t
    rw [fermionPerm_sectorTranslate_axis, (mem_fermionSpace f).mp hf σ, map_smul]
  rw [he] at h₁
  exact h₁.unique h₂

/-- The gradient in the label `l` at a relabelled configuration has the norm of the gradient
in the label `σ l`. -/
theorem norm_sectorGradient_comp_perm {f : SpaceSpinL2 S N} (hf : f ∈ FermionSpace S N)
    (hH : sectorMemH1 S f) (σ : Equiv.Perm (Fin N)) (l : Fin N) (j : Fin 3) :
    ∀ᵐ x ∂fermionConfigMeasure S N,
      ‖sectorGradient S f l j (x ∘ σ)‖ = ‖sectorGradient S f (σ l) j x‖ := by
  have he : ⇑(fermionPerm S σ (sectorGradient S f l j)) =ᵐ[fermionConfigMeasure S N]
      ⇑(((Equiv.Perm.sign σ : ℤ) : ℂ) • sectorGradient S f (σ l) j) := by
    rw [fermionPerm_sectorGradient S hf hH]
  filter_upwards [fermionPerm_apply_ae σ (sectorGradient S f l j), he,
    Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (sectorGradient S f (σ l) j)] with x h₁ h₂ h₃
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [← h₁, h₂, h₃, Pi.smul_apply, norm_smul, hs, one_mul]

end Relabel

/-! ### Blocks under relabelling -/

section Blocks

section Labels
variable {ι α : Type*}

/-- A configuration relabelled by `σ` lies in the block `J` exactly when the configuration
lies in the block `σ J`. -/
theorem preimage_comp_perm_block (O : Set α) (σ : Equiv.Perm ι) (J : Finset ι) :
    (fun x : ι → α => x ∘ σ) ⁻¹' block O J = block O (J.map σ.toEmbedding) := by
  ext x
  constructor
  · intro (h : ∀ i, (x ∘ σ) i ∈ O ↔ i ∈ J) k
    rw [Finset.mem_map_equiv, ← h (σ.symm k)]
    simp
  · intro (h : ∀ k, x k ∈ O ↔ k ∈ J.map σ.toEmbedding) i
    have hi := h (σ i)
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hi
    exact hi

/-- Two blocks with the same number of inside labels differ by a relabelling. -/
private theorem exists_perm_map_eq [Fintype ι] [DecidableEq ι] {J K : Finset ι}
    (h : J.card = K.card) : ∃ σ : Equiv.Perm ι, J.map σ.toEmbedding = K := by
  let e₀ : {i // i ∈ J} ≃ {i // i ∈ K} := Finset.equivOfCardEq h
  refine ⟨e₀.extendSubtype, ?_⟩
  ext k
  rw [Finset.mem_map_equiv]
  constructor
  · intro hk
    have hm := Equiv.extendSubtype_mem e₀ _ hk
    rwa [Equiv.apply_symm_apply] at hm
  · intro hk
    by_contra hn
    have hm := Equiv.extendSubtype_not_mem e₀ _ hn
    rw [Equiv.apply_symm_apply] at hm
    exact hm hk

end Labels

variable {N : ℕ} (S : Lattice) {O : Set (Cell × Fin 2)}

/-- **Block integral identity.** For an antisymmetric `H¹` vector, the gradient mass in the
label `σ l` on the block `σ J` is the gradient mass in the label `l` on the block `J`. -/
theorem setIntegral_block_sectorGradient_perm {f : SpaceSpinL2 S N}
    (hf : f ∈ FermionSpace S N) (hH : sectorMemH1 S f) (σ : Equiv.Perm (Fin N))
    (J : Finset (Fin N)) (l : Fin N) (j : Fin 3) :
    ∫ x in block O (J.map σ.toEmbedding), ‖sectorGradient S f (σ l) j x‖ ^ 2
        ∂fermionConfigMeasure S N =
      ∫ x in block O J, ‖sectorGradient S f l j x‖ ^ 2 ∂fermionConfigMeasure S N := by
  have hσ := perm_preserving S σ
  have hemb : MeasurableEmbedding (fun x : SectorConfig N => x ∘ σ) :=
    (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl (Cell × Fin 2))).measurableEmbedding
  rw [← hσ.setIntegral_preimage_emb hemb (fun y => ‖sectorGradient S f l j y‖ ^ 2) (block O J),
    preimage_comp_perm_block]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [norm_sectorGradient_comp_perm S hf hH σ l j] with x hx
  rw [hx]

/-- The gradient mass, in the Cartesian direction `j`, of the inside labels of the block `K`
of the region `O`. -/
def blockGradientMass (O : Set (Cell × Fin 2)) (f : SpaceSpinL2 S N) (j : Fin 3)
    (K : Finset (Fin N)) : ℝ :=
  ∑ l ∈ K, ∫ x in block O K, ‖sectorGradient S f l j x‖ ^ 2 ∂fermionConfigMeasure S N

/-- Relabelling the block does not change the gradient mass of its inside labels. -/
theorem blockGradientMass_map {f : SpaceSpinL2 S N} (hf : f ∈ FermionSpace S N)
    (hH : sectorMemH1 S f) (j : Fin 3) (σ : Equiv.Perm (Fin N)) (J : Finset (Fin N)) :
    blockGradientMass S O f j (J.map σ.toEmbedding) = blockGradientMass S O f j J := by
  unfold blockGradientMass
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun l _ => setIntegral_block_sectorGradient_perm S hf hH σ J l j

/-- The gradient mass of the inside labels of a block depends only on their number. -/
theorem blockGradientMass_eq_of_card_eq {f : SpaceSpinL2 S N} (hf : f ∈ FermionSpace S N)
    (hH : sectorMemH1 S f) (j : Fin 3) {J K : Finset (Fin N)} (h : J.card = K.card) :
    blockGradientMass S O f j K = blockGradientMass S O f j J := by
  obtain ⟨σ, rfl⟩ := exists_perm_map_eq h
  exact blockGradientMass_map S hf hH j σ J

/-- Summed over the blocks with the label `l` inside, the block integrals give the integral
over the configurations with the label `l` in the region. -/
theorem sum_setIntegral_block_of_mem (hO : MeasurableSet O) (l : Fin N)
    {g : SectorConfig N → ℝ} (hg : Integrable g (fermionConfigMeasure S N)) :
    ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin N) => l ∈ K),
        ∫ x in block O K, g x ∂fermionConfigMeasure S N =
      ∫ x in {x : SectorConfig N | x l ∈ O}, g x ∂fermionConfigMeasure S N := by
  classical
  have hU : (⋃ K ∈ Finset.univ.filter (fun K : Finset (Fin N) => l ∈ K), block O K) =
      {x : SectorConfig N | x l ∈ O} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨K, hl, hx⟩
      exact (hx l).mpr hl
    · intro (hx : x l ∈ O)
      exact ⟨Finset.univ.filter fun i => x i ∈ O, by simp [hx], fun i => by simp⟩
  rw [← hU]
  refine (integral_biUnion_finset _ (fun K _ => measurableSet_block_pi hO K) ?_
    (fun K _ => hg.integrableOn)).symm
  intro J _ K _ hJK
  exact disjoint_block hJK

/-- **The blocks exhaust the region.** Summed over all blocks, the gradient masses of the
inside labels give the gradient mass of the labels in the region. -/
theorem sum_blockGradientMass (hO : MeasurableSet O) (f : SpaceSpinL2 S N) (j : Fin 3) :
    ∑ K : Finset (Fin N), blockGradientMass S O f j K =
      ∑ l, ∫ x in {x : SectorConfig N | x l ∈ O}, ‖sectorGradient S f l j x‖ ^ 2
        ∂fermionConfigMeasure S N := by
  classical
  unfold blockGradientMass
  rw [Finset.sum_comm' (s' := fun l => Finset.univ.filter fun K : Finset (Fin N) => l ∈ K)
    (t' := Finset.univ) (by simp)]
  exact Finset.sum_congr rfl fun l _ =>
    sum_setIntegral_block_of_mem S hO l
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))

/-- **Counting blocks.** The gradient masses of representative blocks, weighted by the number
of blocks with the same count of inside labels, sum to the gradient masses of all blocks. -/
theorem sum_choose_mul_blockGradientMass {f : SpaceSpinL2 S N} (hf : f ∈ FermionSpace S N)
    (hH : sectorMemH1 S f) (j : Fin 3) (Jn : Fin (N + 1) → Finset (Fin N))
    (hJ : ∀ n, (Jn n).card = n) :
    ∑ n : Fin (N + 1), (N.choose n : ℝ) * blockGradientMass S O f j (Jn n) =
      ∑ K : Finset (Fin N), blockGradientMass S O f j K := by
  classical
  have hlt (K : Finset (Fin N)) : K.card < N + 1 :=
    Nat.lt_succ_of_le (by simpa using K.card_le_univ)
  rw [← Finset.sum_fiberwise (s := Finset.univ)
    (g := fun K : Finset (Fin N) => (⟨K.card, hlt K⟩ : Fin (N + 1)))]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hfilter : (Finset.univ.filter fun K : Finset (Fin N) =>
      (⟨K.card, hlt K⟩ : Fin (N + 1)) = n) = Finset.univ.powersetCard n := by
    rw [← Finset.univ_filter_card_eq]
    exact Finset.filter_congr fun K _ => Fin.ext_iff
  rw [hfilter, Finset.sum_congr rfl fun K hK => blockGradientMass_eq_of_card_eq S hf hH j
    ((hJ n).trans (Finset.mem_powersetCard.mp hK).2.symm), Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Blocks

/-! ### The count field -/

/-- The sum over the increasing enumeration of a finite set is the sum over the set. -/
private theorem sum_orderEmbOfFin {α M : Type*} [LinearOrder α] [AddCommMonoid M] (s : Finset α)
    {k : ℕ} (h : s.card = k) (F : α → M) :
    ∑ i : Fin k, F (s.orderEmbOfFin h i) = ∑ l ∈ s, F l :=
  calc ∑ i : Fin k, F (s.orderEmbOfFin h i)
      = ∑ l ∈ Finset.univ.map (s.orderEmbOfFin h).toEmbedding, F l :=
        (Finset.sum_map _ _ _).symm
    _ = ∑ l ∈ s, F l := by rw [Finset.map_orderEmbOfFin_univ]

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

section Region
variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

local instance gradientCountFintypeIns (J : Finset (Fin w.D.N)) : Fintype (Ins J) :=
  Subtype.fintype (fun i => i ∈ J)
local instance gradientCountFintypeOut (J : Finset (Fin w.D.N)) : Fintype (Out J) :=
  Subtype.fintype (fun i => ¬i ∈ J)

/-- The squared block image of a vector is the number of blocks with the same count times
the mass of the vector on the representative block. -/
theorem norm_regionAPI_R_sq (n : Fin (w.D.N + 1)) (g : SpaceSpinL2 w.D.S w.D.N) :
    ‖(w.regionAPI Jn hJ).R n g‖ ^ 2 = (w.D.N.choose n : ℝ) *
      ∫ x in block (spinRegion w.core) (Jn n), ‖g x‖ ^ 2 ∂fermionConfigMeasure w.D.S w.D.N := by
  change ‖blockR w.D.S w.measurableSet_core Jn n g‖ ^ 2 = _
  rw [blockR_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (blockChoose_pos Jn n).le, norm_blockRestrict_sq, Fintype.card_fin, hJ]

/-- **The `count` field of the gradient transport of the physical block coordinates.** The
squared block images of the gradients of a gated ket in the inside labels of the
representative blocks sum to at most the gradient mass of the ket in the core. Equality
holds. -/
theorem region_gradient_count (m : ℕ) :
    ∑ n : Fin (w.D.N + 1), ∑ i : Fin (n : ℕ), ∑ j : Fin 3,
      ‖(w.regionAPI Jn hJ).R n (sectorGradient w.D.S (w.gatedKet m)
        ((Jn n).orderEmbOfFin (hJ n) i) j)‖^2 ≤
    ∑ i : Fin w.D.N, ∑ j : Fin 3,
      ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
        ‖(sectorGradient w.D.S (w.gatedKet m) i j : SectorConfig w.D.N → ℂ) x‖^2
          ∂fermionConfigMeasure w.D.S w.D.N := by
  classical
  have hO : MeasurableSet (spinRegion w.core) := measurableSet_spinRegion w.measurableSet_core
  have hf := w.gatedKet_mem_fermion m
  have hH := w.gatedKet_memH1 m
  have lhs (n : Fin (w.D.N + 1)) : ∑ i : Fin (n : ℕ), ∑ j : Fin 3,
      ‖(w.regionAPI Jn hJ).R n (sectorGradient w.D.S (w.gatedKet m)
        ((Jn n).orderEmbOfFin (hJ n) i) j)‖^2 =
      ∑ j : Fin 3, (w.D.N.choose n : ℝ) *
        blockGradientMass w.D.S (spinRegion w.core) (w.gatedKet m) j (Jn n) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [norm_regionAPI_R_sq]
    rw [← Finset.mul_sum, blockGradientMass]
    congr 1
    exact sum_orderEmbOfFin (Jn n) (hJ n) fun l =>
      ∫ x in block (spinRegion w.core) (Jn n), ‖sectorGradient w.D.S (w.gatedKet m) l j x‖ ^ 2
        ∂fermionConfigMeasure w.D.S w.D.N
  refine le_of_eq ?_
  simp_rw [lhs]
  rw [Finset.sum_comm]
  simp_rw [sum_choose_mul_blockGradientMass w.D.S hf hH _ Jn hJ, sum_blockGradientMass w.D.S hO]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hset : MeasurableSet {x : SectorConfig w.D.N | x i ∈ spinRegion w.core} :=
    (measurable_pi_apply i) hO
  rw [← integral_indicator hset]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Set.indicator _ _ x = Set.indicator w.core (fun _ => (1 : ℝ)) (x i).1 * _
  by_cases hx : (x i).1 ∈ w.core
  · rw [Set.indicator_of_mem (show x ∈ {x : SectorConfig w.D.N | x i ∈ spinRegion w.core} from hx),
      Set.indicator_of_mem hx, one_mul]
  · rw [Set.indicator_of_notMem
      (show x ∉ {x : SectorConfig w.D.N | x i ∈ spinRegion w.core} from hx),
      Set.indicator_of_notMem hx, zero_mul]

end Region

end CalibratedWindow

end ThermalCrystals.PhysicalBoundary

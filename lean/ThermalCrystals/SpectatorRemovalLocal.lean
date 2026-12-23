module

public import ThermalCrystals.GibbsLocalKinetic
public import ThermalCrystals.SpectatorCommutatorResidual
public import ThermalCrystals.L2Norm

/-!
# Removal of an electron does not increase local one-body energies

For a normalized orbital `u`, the inequality `a*(u) dΓ(h) a(u) ≤ dΓ(h)` holds for a function `h =
a(x) ≥ 0` of the position and for the local kinetic energy `h = Σ_k ∂_k* a ∂_k`.

Multiplication by `b(x_i)` and the gradient in `x_i` commute with the contraction of electron `0`,
after a shift of the label. The vectors `b(x_c) ψ` and `b(x_c) ∂_{c,k} ψ` are antisymmetric in all
electrons except `c`, and Pauli's bound holds for them with the factor `n`
(`card_mul_contraction_le`). By symmetry all electrons contribute equally. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace ThermalCrystals.Spectator
open Interacting

/-- The two notations for the weak gradient agree. -/
theorem modeGradient_eq_hardySectorGradient (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (i : Fin N) (j : Fin 3) : WeightedDerivatives.first S u i j = hardySectorGradient S u i j := rfl

/-! ## Multiplication by a function of one position -/

section TagMult
variable (S : Lattice) {N : ℕ}

theorem tagWeight_memLp (i : Fin N) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ}
    (hK : ∀ θ, |b θ| ≤ K) :
    MemLp (fun x : SectorConfig N => (b (x i).1 : ℂ)) ∞ (fermionConfigMeasure S N) :=
  MemLp.of_bound ((Complex.measurable_ofReal.comp
    (hb.comp (measurable_fst.comp (measurable_pi_apply i)))).aestronglyMeasurable) K
    (ae_of_all _ fun x => by simpa [Complex.norm_real] using hK (x i).1)

/-- Multiplication by `b(x_i)`, for a bounded measurable `b`. -/
def tagMult (i : Fin N) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ} (hK : ∀ θ, |b θ| ≤ K) :
    SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (fermionConfigMeasure S N) ∞ 2 2
    ((tagWeight_memLp S i hb hK).toLp _)

variable {S}

theorem tagMult_ae (i : Fin N) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ} (hK : ∀ θ, |b θ| ≤ K)
    (f : SpaceSpinL2 S N) :
    ⇑(tagMult S i hb hK f) =ᵐ[fermionConfigMeasure S N] fun x => (b (x i).1 : ℂ) * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
      ((tagWeight_memLp S i hb hK).toLp _) f, (tagWeight_memLp S i hb hK).coeFn_toLp] with x h₁ h₂
  exact h₁.trans (congrArg (fun z : ℂ => z * f x) h₂)

theorem tagMult_inner (i : Fin N) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ} (hK : ∀ θ, |b θ| ≤ K)
    (f g : SpaceSpinL2 S N) :
    inner ℂ (tagMult S i hb hK f) g = inner ℂ f (tagMult S i hb hK g) := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tagMult_ae i hb hK f, tagMult_ae i hb hK g] with x hf hg
  simp only [hf, hg, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

theorem tagMult_lintegral (i : Fin N) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ}
    (hK : ∀ θ, |b θ| ≤ K) (f : SpaceSpinL2 S N) :
    (∫⁻ x, ENNReal.ofReal (b (x i).1 ^ 2) * ENNReal.ofReal (‖f x‖ ^ 2) ∂fermionConfigMeasure S N) =
      ENNReal.ofReal (‖tagMult S i hb hK f‖ ^ 2) := by
  rw [← lintegral_ofReal_norm_sq_Lp]
  apply lintegral_congr_ae
  filter_upwards [tagMult_ae i hb hK f] with x hx
  rw [hx, ← ENNReal.ofReal_mul (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

theorem tagMult_perm (σ : Equiv.Perm (Fin N)) (j : Fin N) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ}
    (hK : ∀ θ, |b θ| ≤ K) (f : SpaceSpinL2 S N) :
    fermionPerm S σ (tagMult S j hb hK f) = tagMult S (σ j) hb hK (fermionPerm S σ f) := by
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae σ (tagMult S j hb hK f),
    (perm_preserving S σ).quasiMeasurePreserving.ae (tagMult_ae j hb hK f),
    tagMult_ae (σ j) hb hK (fermionPerm S σ f), fermionPerm_apply_ae σ f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- Multiplication at electron `i` of the remaining electrons becomes multiplication at electron
`i+1` after the insertion of electron `0`. -/
theorem tagInsertion_tagMult {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) (i : Fin n)
    {b : Cell → ℝ} (hb : Measurable b) {K : ℝ} (hK : ∀ θ, |b θ| ≤ K) (g : SpaceSpinL2 S n) :
    tagInsertion S 0 u hu (tagMult S i hb hK g) = tagMult S i.succ hb hK (tagInsertion S 0 u hu g) := by
  have drop : QuasiMeasurePreserving (fun q : SectorConfig (n+1) => q ∘ Fin.succ)
      (fermionConfigMeasure S (n+1)) (fermionConfigMeasure S n) :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [tagInsertion_ae S (0 : Fin (n+1)) u hu (tagMult S i hb hK g),
    tagInsertion_ae S (0 : Fin (n+1)) u hu g, tagMult_ae i.succ hb hK (tagInsertion S 0 u hu g),
    drop.ae (tagMult_ae i hb hK g)] with q h₁ h₂ h₃ h₄
  simp only [Fin.succAbove_zero] at h₁ h₂
  rw [h₁, h₃, h₂, h₄]
  simp only [Function.comp_apply]
  ring

theorem adjoint_tagMult {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) (i : Fin n)
    {b : Cell → ℝ} (hb : Measurable b) {K : ℝ} (hK : ∀ θ, |b θ| ≤ K) (ψ : SpaceSpinL2 S (n+1)) :
    (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint (tagMult S i.succ hb hK ψ) =
      tagMult S i hb hK ((tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint ψ) := by
  let V := (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap
  apply ext_inner_left ℂ
  intro g
  rw [← tagMult_inner, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (tagInsertion S 0 u hu g) _ = inner ℂ (tagInsertion S 0 u hu (tagMult S i hb hK g)) ψ
  rw [tagInsertion_tagMult, tagMult_inner]

end TagMult

/-! ## The gradient under permutations, scalars and the removal of an electron -/

section Gradient
variable {S : Lattice} {N : ℕ}

/-- A permutation of the electrons permutes the gradients. -/
theorem hardySectorGradient_perm (σ : Equiv.Perm (Fin N)) (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f)
    (i : Fin N) (k : Fin 3) :
    hardySectorGradient S (fermionPerm S σ f) (σ i) k = fermionPerm S σ (hardySectorGradient S f i k) := by
  apply sector_ext_coeff
  intro s n
  obtain ⟨s, rfl⟩ := (sectorRelabel σ).surjective s
  obtain ⟨n, rfl⟩ := (sectorRelabel σ).surjective n
  rw [sectorCoeff_hardySectorGradient S _ (sectorMemH1_perm S σ hf), sectorCoeff_perm, sectorCoeff_perm,
    sectorCoeff_hardySectorGradient S _ hf]
  congr 1
  simp [sectorGradFactor, sectorRelabel]

theorem sectorMemH1_smul (a : ℂ) {f : SpaceSpinL2 S N} (hf : sectorMemH1 S f) : sectorMemH1 S (a • f) := by
  intro s
  refine ((hf s).mul_left (‖a‖^2)).congr fun n => ?_
  simp only [sectorCoeff, inner_smul_right, norm_mul]
  ring

theorem hardySectorGradient_smul (a : ℂ) {f : SpaceSpinL2 S N} (hf : sectorMemH1 S f) (i : Fin N) (k : Fin 3) :
    hardySectorGradient S (a • f) i k = a • hardySectorGradient S f i k := by
  apply sector_ext_coeff
  intro s n
  rw [sectorCoeff_hardySectorGradient S _ (sectorMemH1_smul a hf)]
  simp only [sectorCoeff, inner_smul_right]
  rw [← sectorCoeff, ← sectorCoeff, sectorCoeff_hardySectorGradient S _ hf]
  ring

end Gradient

section Insertion
variable {S : Lattice}

private theorem config_split (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) 0)
      (fermionConfigMeasure S (n+1)) ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) 0

/-- The inner product of two products is the product of the inner products. -/
theorem tagInsertion_inner {n : ℕ} (w u : Lp ℂ 2 (spaceSpinMeasure S)) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (a b : SpaceSpinL2 S n) :
    inner ℂ (tagInsertion S (0 : Fin (n+1)) w hw a) (tagInsertion S 0 u hu b) = inner ℂ w u * inner ℂ a b := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) 0
  let G : (Cell × Fin 2) × SectorConfig n → ℂ := fun p => (conj (w p.1) * u p.1) * (conj (a p.2) * b p.2)
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  calc
    _ = ∫ q, G (e q) ∂fermionConfigMeasure S (n+1) := by
      apply integral_congr_ae
      filter_upwards [tagInsertion_ae S (0 : Fin (n+1)) w hw a, tagInsertion_ae S (0 : Fin (n+1)) u hu b]
        with q h₁ h₂
      rw [RCLike.inner_apply', h₁, h₂, map_mul]
      change _ = (conj (w (q 0)) * u (q 0)) * (conj (a (Fin.removeNth 0 q)) * b (Fin.removeNth 0 q))
      have hr : Fin.removeNth 0 q = q ∘ Fin.succ := by funext j; simp [Fin.removeNth]
      simp only [hr, Fin.succAbove_zero]
      ring
    _ = ∫ p, G p ∂((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) :=
      (config_split (S := S) n).integral_comp' G
    _ = _ := by
      rw [integral_prod_mul (fun x => conj (w x) * u x) (fun y => conj (a y) * b y)]
      simp only [RCLike.inner_apply']

/-- A normalized plane wave of one electron. -/
def unitMode (S : Lattice) (t : Fin 2) (m : Fin 3 → ℤ) : Lp ℂ 2 (spaceSpinMeasure S) :=
  Lp.compMeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (Cell × Fin 2)).symm
    ((measurePreserving_funUnique (spaceSpinMeasure S) (Fin 1)).symm _)
    (sectorMode S (N := 1) (fun _ => t) (fun _ => m))

theorem unitMode_norm (t : Fin 2) (m : Fin 3 → ℤ) : ‖unitMode S t m‖ = 1 := by
  unfold unitMode
  erw [Lp.norm_compMeasurePreserving]
  exact (sectorMode_orthonormal S _).1 _

theorem unitMode_ae (t : Fin 2) (m : Fin 3 → ℤ) :
    ⇑(unitMode S t m) =ᵐ[spaceSpinMeasure S] fun x => sectorModeValue S (N := 1) (fun _ => t) (fun _ => m)
      ((MeasurableEquiv.funUnique (Fin 1) (Cell × Fin 2)).symm x) := by
  have h := (measurePreserving_funUnique (spaceSpinMeasure S) (Fin 1)).symm
    (MeasurableEquiv.funUnique (Fin 1) (Cell × Fin 2))
  filter_upwards [Lp.coeFn_compMeasurePreserving (sectorMode S (N := 1) (fun _ => t) (fun _ => m)) h,
    h.quasiMeasurePreserving.ae (sectorMode_apply_ae S (N := 1) (fun _ => t) (fun _ => m))] with x h₁ h₂
  exact h₁.trans h₂

/-- A plane wave of `n+1` electrons is the product of plane waves of electron `0` and of the
others. -/
theorem sectorMode_split {n : ℕ} (t : SectorSpin (n+1)) (m : SectorFreq (n+1)) :
    sectorMode S t m = tagInsertion S 0 (unitMode S (t 0) (m 0)) (unitMode_norm _ _)
      (sectorMode S (t ∘ Fin.succ) (m ∘ Fin.succ)) := by
  have first : QuasiMeasurePreserving (fun q : SectorConfig (n+1) => q 0)
      (fermionConfigMeasure S (n+1)) (spaceSpinMeasure S) :=
    Measure.quasiMeasurePreserving_fst.comp (config_split (S := S) n).quasiMeasurePreserving
  have drop : QuasiMeasurePreserving (fun q : SectorConfig (n+1) => q ∘ Fin.succ)
      (fermionConfigMeasure S (n+1)) (fermionConfigMeasure S n) :=
    Measure.quasiMeasurePreserving_snd.comp (config_split (S := S) n).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [sectorMode_apply_ae S t m, tagInsertion_ae S (0 : Fin (n+1)) _ (unitMode_norm (S := S) (t 0) (m 0))
      (sectorMode S (t ∘ Fin.succ) (m ∘ Fin.succ)), first.ae (unitMode_ae (S := S) (t 0) (m 0)),
    drop.ae (sectorMode_apply_ae S (t ∘ Fin.succ) (m ∘ Fin.succ))] with q h₁ h₂ h₃ h₄
  simp only [Fin.succAbove_zero] at h₂
  rw [h₁, h₂, h₃, h₄]
  simp [sectorModeValue, Fin.prod_univ_succ, MeasurableEquiv.funUnique]

theorem coeff_insert_mode_eq_zero {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (s : SectorSpin n) (n' : SectorFreq n) (t : SectorSpin (n+1)) (m : SectorFreq (n+1))
    (h : m ∘ Fin.succ ≠ n') :
    sectorCoeff S (tagInsertion S 0 u hu (sectorMode S s n')) t m = 0 := by
  unfold sectorCoeff
  rw [sectorMode_split, tagInsertion_inner]
  change _ * sectorCoeff S _ _ _ = 0
  rw [sectorCoeff_mode]
  simp [h]

/-- The pairing of a product with a plane wave of the other electrons and the gradient of one of
them. -/
theorem insert_mode_inner_gradient {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (ψ : SpaceSpinL2 S (n+1)) (hψ : sectorMemH1 S ψ) (i : Fin n) (k : Fin 3)
    (s : SectorSpin n) (n' : SectorFreq n) :
    inner ℂ (tagInsertion S 0 u hu (sectorMode S s n')) (hardySectorGradient S ψ i.succ k) =
      sectorGradFactor S i k n' * inner ℂ (tagInsertion S 0 u hu (sectorMode S s n')) ψ := by
  let F := tagInsertion S 0 u hu (sectorMode S s n')
  have hG := sector_parseval S F (hardySectorGradient S ψ i.succ k)
  have hP := (sector_parseval S F ψ).mul_left (sectorGradFactor S i k n')
  refine hG.unique (hP.congr_fun fun a => ?_)
  rw [sectorCoeff_hardySectorGradient S ψ hψ]
  by_cases h : a.2 ∘ Fin.succ = n'
  · have : sectorGradFactor S i.succ k a.2 = sectorGradFactor S i k n' := by
      simp only [sectorGradFactor, ← h, Function.comp_apply]
    rw [this]
    ring
  · simp [F, coeff_insert_mode_eq_zero u hu s n' a.1 a.2 h]

/-- The contraction of electron `0` with an orbital preserves H¹ and commutes with the gradients
of the other electrons. -/
theorem adjoint_insert_gradient {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (ψ : SpaceSpinL2 S (n+1)) (hψ : sectorMemH1 S ψ) :
    let V := (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap
    sectorMemH1 S (V.adjoint ψ) ∧
      ∀ i k, hardySectorGradient S (V.adjoint ψ) i k = V.adjoint (hardySectorGradient S ψ i.succ k) := by
  intro V
  have coeff (g : SpaceSpinL2 S (n+1)) (s : SectorSpin n) (n' : SectorFreq n) :
      sectorCoeff S (V.adjoint g) s n' = inner ℂ (tagInsertion S 0 u hu (sectorMode S s n')) g :=
    ContinuousLinearMap.adjoint_inner_right V _ g
  have grad (i : Fin n) (k : Fin 3) (s : SectorSpin n) (n' : SectorFreq n) :
      sectorCoeff S (V.adjoint (hardySectorGradient S ψ i.succ k)) s n' =
        sectorGradFactor S i k n' * sectorCoeff S (V.adjoint ψ) s n' := by
    rw [coeff, coeff, insert_mode_inner_gradient u hu ψ hψ]
  have h1 : sectorMemH1 S (V.adjoint ψ) := by
    intro s
    have base : Summable fun n' => ‖sectorCoeff S (V.adjoint ψ) s n'‖^2 :=
      (sectorMode_orthonormal S s).inner_products_summable (V.adjoint ψ)
    have parts : Summable fun n' =>
        ∑ i, ∑ k, ‖sectorCoeff S (V.adjoint (hardySectorGradient S ψ (Fin.succ i) k)) s n'‖^2 :=
      summable_sum fun i _ => summable_sum fun k _ =>
        (sectorMode_orthonormal S s).inner_products_summable (V.adjoint (hardySectorGradient S ψ i.succ k))
    refine (base.add parts).congr fun n' => ?_
    simp only [grad, norm_mul, mul_pow, ← Finset.sum_mul, sectorGradFactor_normSq_sum]
    ring
  refine ⟨h1, fun i k => sector_ext_coeff S fun s n' => ?_⟩
  rw [sectorCoeff_hardySectorGradient S _ h1, grad]

end Insertion

/-! ## The inequalities for bounded functions -/

section Removal
variable {S : Lattice}

/-- Pauli's bound for a family of vectors `φ c` that the permutations map into each other up to
the sign. -/
theorem family_removal_le {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (φ : Fin (n+1) → SpaceSpinL2 S (n+1))
    (hφ : ∀ σ c, fermionPerm S σ (φ c) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • φ (σ c)) :
    ∑ i : Fin n, ((n:ℝ)+1) *
      ‖(tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint (φ i.succ)‖^2 ≤
        ∑ c, ‖φ c‖^2 := by
  have anti (c : Fin (n+1)) : AntisymmetricOn S (Finset.univ.erase c) (φ c) := fun σ hσ => by
    rw [hφ, hσ c (Finset.notMem_erase c _)]
  have norms (c : Fin (n+1)) : ‖φ c‖ = ‖φ 0‖ := by
    have h := congrArg norm (hφ (Equiv.swap 0 c) 0)
    rw [Equiv.swap_apply_left, LinearIsometryEquiv.norm_map, norm_smul, norm_permSign, one_mul] at h
    exact h.symm
  have rhs : ∑ c, ‖φ c‖^2 = ((n:ℝ)+1) * ‖φ 0‖^2 := by simp [norms]
  rw [rhs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have each (i : Fin n) :
        ‖(tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint (φ i.succ)‖^2 ≤
          ‖φ 0‖^2 / n := by
      rw [le_div_iff₀ hn', mul_comm, ← norms i.succ]
      simpa [Finset.card_erase_of_mem] using card_mul_contraction_le S n u hu
        (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩) (anti i.succ)
    calc _ ≤ ∑ i : Fin n, ((n:ℝ)+1) * (‖φ 0‖^2 / n) := by gcongr with i; exact each i
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

theorem annihilate_val {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (ψ : FermionSpace S (n+1)) :
    (annihilate S n u hu ψ).val = ((Real.sqrt (n+1) : ℝ) : ℂ) •
      (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint ψ.val := rfl

private theorem sqrt_smul_norm_sq {N : ℕ} (n : ℕ) (f : SpaceSpinL2 S N) :
    ‖((Real.sqrt (n+1) : ℝ) : ℂ) • f‖^2 = ((n:ℝ)+1) * ‖f‖^2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]

/-- Removing an electron does not increase the mean of `Σ_i b(x_i)²`, for bounded `b`. -/
theorem removal_count_le {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (ψ : FermionSpace S (n+1)) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ} (hK : ∀ θ, |b θ| ≤ K) :
    ∑ i : Fin n, ‖tagMult S i hb hK (annihilate S n u hu ψ).val‖^2 ≤
      ∑ c, ‖tagMult S c hb hK ψ.val‖^2 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
    (family_removal_le u hu (fun c => tagMult S c hb hK ψ.val) fun σ c => ?_)
  · rw [annihilate_val, map_smul, ← adjoint_tagMult, sqrt_smul_norm_sq]
  · rw [tagMult_perm, (mem_fermionSpace ψ.val).mp ψ.property σ, map_smul]

/-- Removing an electron does not increase the local kinetic energy along the axis `k`, for
bounded `b`. -/
theorem removal_kinetic_le {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (ψ : FermionSpace S (n+1)) (hψ : sectorMemH1 S ψ.val)
    {b : Cell → ℝ} (hb : Measurable b) {K : ℝ} (hK : ∀ θ, |b θ| ≤ K) (k : Fin 3) :
    sectorMemH1 S (annihilate S n u hu ψ).val ∧
    ∑ i : Fin n, ‖tagMult S i hb hK (hardySectorGradient S (annihilate S n u hu ψ).val i k)‖^2 ≤
      ∑ c, ‖tagMult S c hb hK (hardySectorGradient S ψ.val c k)‖^2 := by
  obtain ⟨h1, grad⟩ := adjoint_insert_gradient u hu ψ.val hψ
  refine ⟨by rw [annihilate_val]; exact sectorMemH1_smul _ h1, ?_⟩
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
    (family_removal_le u hu (fun c => tagMult S c hb hK (hardySectorGradient S ψ.val c k)) fun σ c => ?_)
  · rw [annihilate_val, hardySectorGradient_smul _ h1, grad, map_smul, ← adjoint_tagMult,
      sqrt_smul_norm_sq]
  · rw [tagMult_perm, ← hardySectorGradient_perm σ _ hψ, (mem_fermionSpace ψ.val).mp ψ.property σ,
      hardySectorGradient_smul _ hψ, map_smul]

end Removal

/-! ## Unbounded functions, by truncation -/

section Truncation
variable {S : Lattice} {N : ℕ}

/-- The square root of the weight `a`, cut off at the value `K`. -/
private def cutWeight (a : Cell → ℝ) (K : ℕ) (θ : Cell) : ℝ := Real.sqrt (min (a θ) K)

private theorem cutWeight_meas {a : Cell → ℝ} (ha : Measurable a) (K : ℕ) : Measurable (cutWeight a K) :=
  (ha.min measurable_const).sqrt

private theorem cutWeight_bound (a : Cell → ℝ) (K : ℕ) (θ : Cell) :
    |cutWeight a K θ| ≤ Real.sqrt K := by
  rw [cutWeight, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (min_le_right _ _)

/-- Multiplication by this function of the position of electron `i`. -/
private abbrev cutMult (S : Lattice) (i : Fin N) {a : Cell → ℝ} (ha : Measurable a) (K : ℕ) :=
  tagMult S i (cutWeight_meas ha K) (cutWeight_bound a K)

private theorem cut_sq {a : Cell → ℝ} (h0 : ∀ θ, 0 ≤ a θ) (K : ℕ) (θ : Cell) :
    cutWeight a K θ ^ 2 = min (a θ) K :=
  Real.sq_sqrt (le_min (h0 θ) (Nat.cast_nonneg K))

private theorem cut_lintegral (i : Fin N) {a : Cell → ℝ} (ha : Measurable a) (h0 : ∀ θ, 0 ≤ a θ)
    (K : ℕ) (f : SpaceSpinL2 S N) :
    ENNReal.ofReal (‖cutMult S i ha K f‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (min (a (x i).1) K) * ENNReal.ofReal (‖f x‖ ^ 2) ∂fermionConfigMeasure S N := by
  rw [← tagMult_lintegral]
  simp only [cut_sq h0]

private theorem cut_mono (i : Fin N) {a : Cell → ℝ} (ha : Measurable a) (h0 : ∀ θ, 0 ≤ a θ)
    (f : SpaceSpinL2 S N) : Monotone fun K : ℕ => ENNReal.ofReal (‖cutMult S i ha K f‖ ^ 2) := by
  intro K L hKL
  simp only [cut_lintegral i ha h0]
  gcongr with x

private theorem cut_iSup (i : Fin N) {a : Cell → ℝ} (ha : Measurable a) (h0 : ∀ θ, 0 ≤ a θ)
    (f : SpaceSpinL2 S N) :
    (∫⁻ x, ENNReal.ofReal (a (x i).1) * ENNReal.ofReal (‖f x‖ ^ 2) ∂fermionConfigMeasure S N) =
      ⨆ K : ℕ, ENNReal.ofReal (‖cutMult S i ha K f‖ ^ 2) := by
  simp only [cut_lintegral i ha h0]
  have pt (x : SectorConfig N) : ENNReal.ofReal (a (x i).1) = ⨆ K : ℕ, ENNReal.ofReal (min (a (x i).1) K) := by
    apply le_antisymm
    · exact le_iSup_of_le ⌈a (x i).1⌉₊ (by rw [min_eq_left (Nat.le_ceil _)])
    · exact iSup_le fun K => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  simp_rw [pt, ENNReal.iSup_mul]
  apply lintegral_iSup'
  · intro K
    exact ((ENNReal.measurable_ofReal.comp ((ha.comp (measurable_fst.comp (measurable_pi_apply i))).min
      measurable_const)).aemeasurable).mul
      ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const 2).ennreal_ofReal
  · exact ae_of_all _ fun x K L hKL => by
      dsimp only
      gcongr

private theorem aem_weight (i : Fin N) {a : Cell → ℝ} (ha : Measurable a) (f : SpaceSpinL2 S N) :
    AEMeasurable (fun x => ENNReal.ofReal (a (x i).1) * ENNReal.ofReal (‖f x‖ ^ 2))
      (fermionConfigMeasure S N) :=
  ((ENNReal.measurable_ofReal.comp (ha.comp (measurable_fst.comp (measurable_pi_apply i)))).aemeasurable).mul
    ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const 2).ennreal_ofReal

/-- **Removing an electron from a normalized orbital does not increase the mean of `Σ_i a(x_i)`
nor the local kinetic energy**, for every measurable `a ≥ 0`. -/
theorem annihilate_local_energy_le :
    ∀ (S : Lattice) (n : ℕ) (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
      (ψ : FermionSpace S (n+1)), sectorMemH1 S ψ.val →
      ∀ (a : Cell → ℝ), Measurable a → (∀ θ, 0 ≤ a θ) →
        (∫⁻ x, (∑ i, ENNReal.ofReal (a (x i).1)) *
            ENNReal.ofReal (‖(annihilate S n u hu ψ).val x‖ ^ 2) ∂fermionConfigMeasure S n) ≤
          (∫⁻ x, (∑ i, ENNReal.ofReal (a (x i).1)) *
            ENNReal.ofReal (‖ψ.val x‖ ^ 2) ∂fermionConfigMeasure S (n+1)) ∧
        (∫⁻ x, ∑ i, ENNReal.ofReal (a (x i).1) * ∑ k,
            ENNReal.ofReal (‖hardySectorGradient S (annihilate S n u hu ψ).val i k x‖ ^ 2)
            ∂fermionConfigMeasure S n) ≤
          (∫⁻ x, ∑ i, ENNReal.ofReal (a (x i).1) * ∑ k,
            ENNReal.ofReal (‖hardySectorGradient S ψ.val i k x‖ ^ 2) ∂fermionConfigMeasure S (n+1)) := by
  intro S n u hu ψ hψ a ha h0
  constructor
  · simp only [Finset.sum_mul]
    rw [lintegral_finsetSum' _ fun i _ => aem_weight i ha _,
      lintegral_finsetSum' _ fun i _ => aem_weight i ha _]
    simp only [cut_iSup _ ha h0]
    rw [ENNReal.finsetSum_iSup_of_monotone fun i => cut_mono i ha h0 _,
      ENNReal.finsetSum_iSup_of_monotone fun i => cut_mono i ha h0 _]
    refine iSup_mono fun K => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal (removal_count_le u hu ψ (cutWeight_meas ha K) (cutWeight_bound a K))
  · simp only [Finset.mul_sum]
    rw [lintegral_finsetSum' _ fun i _ => (Finset.aemeasurable_fun_sum _ fun k _ => aem_weight i ha _),
      lintegral_finsetSum' _ fun i _ => (Finset.aemeasurable_fun_sum _ fun k _ => aem_weight i ha _)]
    rw [Finset.sum_congr rfl fun i _ => lintegral_finsetSum' (μ := fermionConfigMeasure S n) Finset.univ
        fun k _ => aem_weight i ha (hardySectorGradient S (annihilate S n u hu ψ).val i k),
      Finset.sum_congr rfl fun i _ => lintegral_finsetSum' (μ := fermionConfigMeasure S (n+1)) Finset.univ
        fun k _ => aem_weight i ha (hardySectorGradient S ψ.val i k)]
    simp only [cut_iSup _ ha h0]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    have mono (N : ℕ) (f : Fin N → Fin 3 → SpaceSpinL2 S N) (k : Fin 3) :
        Monotone fun K : ℕ => ∑ i, ENNReal.ofReal (‖cutMult S i ha K (f i k)‖ ^ 2) :=
      fun K L h => Finset.sum_le_sum fun i _ => cut_mono i ha h0 _ h
    rw [Finset.sum_congr rfl fun k _ => ENNReal.finsetSum_iSup_of_monotone fun i => cut_mono i ha h0 _,
      Finset.sum_congr rfl fun k _ => ENNReal.finsetSum_iSup_of_monotone (s := Finset.univ)
        fun i => cut_mono i ha h0 _,
      ENNReal.finsetSum_iSup_of_monotone fun k => mono n _ k,
      ENNReal.finsetSum_iSup_of_monotone fun k => mono (n+1) _ k]
    refine iSup_mono fun K => Finset.sum_le_sum fun k _ => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal
      (removal_kinetic_le u hu ψ hψ (cutWeight_meas ha K) (cutWeight_bound a K) k).2

end Truncation

end ThermalCrystals.Spectator

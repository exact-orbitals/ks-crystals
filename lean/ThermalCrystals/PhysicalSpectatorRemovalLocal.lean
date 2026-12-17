import ThermalCrystals.PhysicalSpectatorRemovalInput

/-! # The fermionic one-mode removal does not increase local one-body energies

For a normalized mode `u` and a fermionic ket `ψ` with `N = n+1` electrons,
the physical annihilator `a(u) = √N · V*` (`V` inserts `u` into tag `0`)
satisfies `a*(u) dΓ(h) a(u) ≤ dΓ(h)` for the nonnegative local count
`h = a(x)` and for the local kinetic form `h = Σ_k ∂_k* a ∂_k`.

The proof is operator-theoretic. Multiplication by `b(x_i)` on tag `i`
commutes with `V*` after a shift of the tag, and the Fourier gradient on tag
`i` commutes with `V*` after the same shift. The shifted vectors
`b(x_c) ψ` and `b(x_c) ∂_{c,k} ψ` are antisymmetric under the permutations
fixing tag `c`, and for such vectors Pauli's bound holds with the `n`
remaining antisymmetric tags (`partial_occupation_le`). Permutation symmetry
of `ψ` makes all tags contribute equally.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary

/-! ## Pauli's bound for vectors antisymmetric in all tags but one -/

private def sgnPerm {n : ℕ} (S : Lattice) (σ : Equiv.Perm (Fin n)) (w : SpaceSpinL2 S n) :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ w

private theorem sgnPerm_mul {n : ℕ} (S : Lattice) (σ τ : Equiv.Perm (Fin n)) (w : SpaceSpinL2 S n) :
    sgnPerm S (σ * τ) w = sgnPerm S σ (sgnPerm S τ w) := by
  simp [sgnPerm, fermionPerm_mul, smul_smul]

private theorem sgnPerm_inner {n : ℕ} (S : Lattice) (σ : Equiv.Perm (Fin n))
    (w v : SpaceSpinL2 S n) : inner ℂ (sgnPerm S σ w) (sgnPerm S σ v) = inner ℂ w v := by
  simp only [sgnPerm, inner_smul_left, map_intCast, inner_smul_right, ← mul_assoc, PhysicalSpectator.sign_squared,
    one_mul, fermionPerm_unitary]

/-- Antisymmetry under every permutation that fixes the tag `c`. -/
def AntisymOff (S : Lattice) {N : ℕ} (c : Fin N) (ψ : SpaceSpinL2 S N) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), σ c = c → fermionPerm S σ ψ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ

private theorem sgnPerm_off {n : ℕ} {S : Lattice} {c : Fin n} {ψ : SpaceSpinL2 S n}
    (hψ : AntisymOff S c ψ) (σ : Equiv.Perm (Fin n)) (hσ : σ c = c) : sgnPerm S σ ψ = ψ := by
  rw [sgnPerm, hψ σ hσ, smul_smul, PhysicalSpectator.sign_squared, one_smul]

/-- Pauli's one-mode bound for a vector antisymmetric in the `n` tags other
than `c ≠ 0`; the mode is removed from tag `0`. -/
theorem partial_occupation_le (S : Lattice) (n : ℕ)
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) (c : Fin (n+1)) (hc : c ≠ 0)
    (ψ : SpaceSpinL2 S (n+1)) (hψ : AntisymOff S c ψ) :
    (n : ℝ) * ‖(tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint ψ‖^2 ≤ ‖ψ‖^2 := by
  classical
  let V := (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap
  let f := V.adjoint ψ
  let w := V f
  let p (i : Fin (n+1)) := Equiv.swap 0 i
  let v (i : Fin (n+1)) := sgnPerm S (p i) w
  have pc (i : Fin (n+1)) (hi : i ≠ c) : p i c = c :=
    Equiv.swap_apply_of_ne_of_ne hc (Ne.symm hi)
  have fixed (σ : Equiv.Perm (Fin (n+1))) (h : σ 0 = 0) (hσ : σ c = c) : sgnPerm S σ w = w := by
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) • (fermionPerm S σ (tagModeProjection S 0 u hu ψ)) = _
    rw [tagModeProjection_relabel S σ h, hψ σ hσ, map_smul, smul_smul, PhysicalSpectator.sign_squared, one_smul]
    rfl
  have orbit (σ : Equiv.Perm (Fin (n+1))) (hσ : σ c = c) : sgnPerm S σ w = v (σ 0) := by
    have s0 : σ 0 ≠ c := fun h => hc (σ.injective (hσ.trans h.symm))
    have h := fixed ((p (σ 0)) * σ) (by simp [p]) (by simp [hσ, pc _ s0])
    calc
      _ = sgnPerm S (p (σ 0)) (sgnPerm S ((p (σ 0)) * σ) w) := by
        rw [← sgnPerm_mul]
        simp [p, ← mul_assoc]
      _ = _ := congrArg (sgnPerm S (p (σ 0))) h
  have transport (σ : Equiv.Perm (Fin (n+1))) (hσ : σ c = c) (i : Fin (n+1)) (hi : i ≠ c) :
      sgnPerm S σ (v i) = v (σ i) := by
    change sgnPerm S σ (sgnPerm S (p i) w) = _
    rw [← sgnPerm_mul, orbit _ (by simp [hσ, pc _ hi])]
    simp [p]
  have origin : v 0 = w := by
    simp [v, p, sgnPerm]
    exact fermionPerm_one w
  have normw : ‖w‖ = ‖f‖ := (tagInsertion S (0 : Fin (n+1)) u hu).norm_map f
  have normv (i : Fin (n+1)) : (inner ℂ (v i) (v i)).re = ‖f‖^2 := by
    rw [show inner ℂ (v i) (v i) = inner ℂ w w from sgnPerm_inner S (p i) w w]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) w).trans (congrArg (·^2) normw)
  have paired (i : Fin (n+1)) (hi : i ≠ c) : (inner ℂ (v i) ψ).re = ‖f‖^2 := by
    have hp := sgnPerm_inner S (p i) w ψ
    rw [sgnPerm_off hψ _ (pc i hi)] at hp
    rw [hp]
    change (inner ℂ (V f) ψ).re = ‖f‖^2
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) f
  have cross₀ (k : Fin (n+1)) (hk : k ≠ 0) : (inner ℂ w (v k)).re ≤ 0 := by
    cases n with
    | zero => exact (hk (Fin.ext (by omega))).elim
    | succ n =>
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hk
        change (inner ℂ w (((Equiv.Perm.sign (Equiv.swap 0 j.succ) : ℤ) : ℂ) •
          fermionPerm S (Equiv.swap 0 j.succ) w)).re ≤ 0
        rw [Equiv.Perm.sign_swap (Fin.succ_ne_zero j).symm]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
          inner_neg_right, Complex.neg_re, neg_nonpos]
        change 0 ≤ (inner ℂ (tagInsertion S 0 u hu f) (fermionPerm S (Equiv.swap 0 j.succ) (tagInsertion S 0 u hu f))).re
        rw [tagInsertion_swap_inner S n j u hu f, Complex.ofReal_re]
        exact integral_nonneg (fun _ => sq_nonneg _)
  have cross (i j : Fin (n+1)) (hi : i ≠ c) (hj : j ≠ c) (hij : i ≠ j) : (inner ℂ (v i) (v j)).re ≤ 0 := by
    have h := sgnPerm_inner S (p i) (v i) (v j)
    rw [transport _ (pc i hi) _ hi, transport _ (pc i hi) _ hj,
      show p i i = 0 from Equiv.swap_apply_right .., origin] at h
    have ne : p i j ≠ 0 := by
      rw [← show p i i = 0 from Equiv.swap_apply_right ..]
      exact (p i).injective.ne hij.symm
    rw [← h]
    exact cross₀ _ ne
  let T : Finset (Fin (n+1)) := Finset.univ.erase c
  have card : (T.card : ℝ) = n := by simp [T, Finset.card_erase_of_mem]
  let Y := ∑ i ∈ T, v i
  have self : ‖Y‖^2 ≤ n * ‖f‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) Y]
    change (inner ℂ (∑ i ∈ T, v i) (∑ j ∈ T, v j)).re ≤ _
    simp only [sum_inner, inner_sum, Complex.re_sum]
    calc
      _ ≤ ∑ i ∈ T, ∑ j ∈ T, if i = j then ‖f‖^2 else 0 := by
        gcongr with i hi j hj
        split_ifs with h
        · subst j; exact (normv _).le
        · exact cross _ _ (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase hi) (Ne.symm h)
      _ = T.card * ‖f‖^2 := by simp
      _ = _ := by rw [card]
  have allPair : (inner ℂ Y ψ).re = n * ‖f‖^2 := by
    simp only [Y, sum_inner, Complex.re_sum]
    rw [Finset.sum_congr rfl fun i hi => paired i (Finset.ne_of_mem_erase hi)]
    simp
  have residual := sq_nonneg ‖Y - ψ‖
  rw [norm_sub_sq (𝕜 := ℂ)] at residual
  change 0 ≤ ‖Y‖^2 - 2 * (inner ℂ Y ψ).re + ‖ψ‖^2 at residual
  rw [allPair] at residual
  change (n : ℝ) * ‖f‖^2 ≤ ‖ψ‖^2
  linarith

/-! ## Multiplication by a bounded weight on one tag -/

section TagMult
variable (S : Lattice) {N : ℕ}

private theorem tagWeight_memLp (i : Fin N) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ}
    (hK : ∀ θ, |b θ| ≤ K) :
    MemLp (fun x : SectorConfig N => (b (x i).1 : ℂ)) ∞ (fermionConfigMeasure S N) :=
  MemLp.of_bound ((Complex.measurable_ofReal.comp
    (hb.comp (measurable_fst.comp (measurable_pi_apply i)))).aestronglyMeasurable) K
    (ae_of_all _ fun x => by simpa [Complex.norm_real] using hK (x i).1)

/-- Multiplication by `b(x_i)` on tag `i`, for a bounded measurable weight. -/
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

theorem lintegral_norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : (∫⁻ q, ENNReal.ofReal (‖f q‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
    (ae_of_all _ fun _ => by positivity)]
  congr 1
  let : InnerProductSpace ℝ ℂ := InnerProductSpace.complexToReal
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem tagMult_lintegral (i : Fin N) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ}
    (hK : ∀ θ, |b θ| ≤ K) (f : SpaceSpinL2 S N) :
    (∫⁻ x, ENNReal.ofReal (b (x i).1 ^ 2) * ENNReal.ofReal (‖f x‖ ^ 2) ∂fermionConfigMeasure S N) =
      ENNReal.ofReal (‖tagMult S i hb hK f‖ ^ 2) := by
  rw [← lintegral_norm_sq_eq]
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

/-- The weight on tag `i` of the remaining configuration is the weight on tag
`i+1` after insertion into tag `0`. -/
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

/-! ## The Fourier gradient under permutations, scalars and the removal -/

section Gradient
variable {S : Lattice} {N : ℕ}

theorem sectorCoeff_perm (σ : Equiv.Perm (Fin N)) (f : SpaceSpinL2 S N)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (fermionPerm S σ f) (sectorRelabel σ s) (sectorRelabel σ n) = sectorCoeff S f s n := by
  unfold sectorCoeff
  rw [← sectorMode_perm, fermionPerm_unitary]

/-- Relabelling the tags moves the Fourier gradient to the relabelled tag. -/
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

/-- Inner products of two insertions into tag `0` factor. -/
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

/-- A normalized one-electron plane wave in the single space-spin factor. -/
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

/-- A plane wave splits into the wave of tag `0` inserted into the plane wave
of the remaining tags. -/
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

/-- Pairing an inserted plane wave with a gradient on a non-inserted tag. -/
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

/-- Removing the mode from tag `0` preserves H¹, and the gradient on a
remaining tag is the removal of the gradient on the shifted tag. -/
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

/-! ## The removal inequalities for bounded weights -/

section Removal
variable {S : Lattice}

private theorem norm_sign {N : ℕ} (σ : Equiv.Perm (Fin N)) : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- A family of vectors carried into each other, with the sign, by every
relabelling loses nothing under the removal summed over the remaining tags. -/
theorem family_removal_le {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (φ : Fin (n+1) → SpaceSpinL2 S (n+1))
    (hφ : ∀ σ c, fermionPerm S σ (φ c) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • φ (σ c)) :
    ∑ i : Fin n, ((n:ℝ)+1) *
      ‖(tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint (φ i.succ)‖^2 ≤
        ∑ c, ‖φ c‖^2 := by
  have anti (c : Fin (n+1)) : AntisymOff S c (φ c) := fun σ hσ => by rw [hφ, hσ]
  have norms (c : Fin (n+1)) : ‖φ c‖ = ‖φ 0‖ := by
    have h := congrArg norm (hφ (Equiv.swap 0 c) 0)
    rw [Equiv.swap_apply_left, LinearIsometryEquiv.norm_map, norm_smul, norm_sign, one_mul] at h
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
      exact partial_occupation_le S n u hu i.succ (Fin.succ_ne_zero i) _ (anti _)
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

/-- The local count of the removed ket, for a bounded weight. -/
theorem removal_count_le {n : ℕ} (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (ψ : FermionSpace S (n+1)) {b : Cell → ℝ} (hb : Measurable b) {K : ℝ} (hK : ∀ θ, |b θ| ≤ K) :
    ∑ i : Fin n, ‖tagMult S i hb hK (annihilate S n u hu ψ).val‖^2 ≤
      ∑ c, ‖tagMult S c hb hK ψ.val‖^2 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
    (family_removal_le u hu (fun c => tagMult S c hb hK ψ.val) fun σ c => ?_)
  · rw [annihilate_val, map_smul, ← adjoint_tagMult, sqrt_smul_norm_sq]
  · rw [tagMult_perm, (mem_fermionSpace ψ.val).mp ψ.property σ, map_smul]

/-- The local kinetic energy of the removed ket along one axis, for a bounded weight. -/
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

/-! ## Unbounded weights by truncation -/

section Truncation
variable {S : Lattice} {N : ℕ}

private def cutWeight (a : Cell → ℝ) (K : ℕ) (θ : Cell) : ℝ := Real.sqrt (min (a θ) K)

private theorem cutWeight_meas {a : Cell → ℝ} (ha : Measurable a) (K : ℕ) : Measurable (cutWeight a K) :=
  (ha.min measurable_const).sqrt

private theorem cutWeight_bound (a : Cell → ℝ) (K : ℕ) (θ : Cell) :
    |cutWeight a K θ| ≤ Real.sqrt K := by
  rw [cutWeight, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (min_le_right _ _)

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

/-- **`a*(u) dΓ(h) a(u) ≤ dΓ(h)` for the local count and the local kinetic
form.** This proves the narrowed input `OneModeRemovalLocal`. -/
theorem oneModeRemovalLocal : OneModeRemovalLocal := by
  intro S n u hu ψ hψ
  refine ⟨(removal_kinetic_le u hu ψ hψ measurable_const (b := fun _ => (0:ℝ)) (K := 0)
    (fun _ => by simp) 0).1, fun a ha h0 => ⟨?_, ?_⟩⟩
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

end ThermalCrystals.PhysicalSpectator

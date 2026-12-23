module

public import ThermalCrystals.TaggedHessianRemoval
public import ThermalCrystals.SpectatorCreationSum
public import ThermalCrystals.SpectatorGibbsTransfer
public import ThermalCrystals.SpectatorRemovalLocal
public import ThermalCrystals.L2Norm
public import ThermalCrystals.TaggedHessianPotential

/-!
# The kernel of the commutator with the Coulomb energy

Let `V` be a real function of the configuration that is invariant under permutations of the
electrons. The commutator of multiplication by `V` with `a†(f) J a(u)` is an alternating sum over
the electrons of one kernel `H`. In it the inserted electron, with label `0`, sees `V` at its new
position, and the removed electron is integrated against `u`:

`H(q) = √N · w(q̂) · ∫ ⟨u t, (f(q₀)(V(q) − V(q[0 ↦ t])) − g(q₀)) ψ(q[0 ↦ t])⟩ dt`.

Here `w` is the damping weight, `q̂ = q ∘ Fin.succ` are the other electrons, and `g` is a second
function, later `g = v_K f`. The alternating sum is bounded pointwise by `‖Σ_i ± H(q ∘ (0 i))‖² ≤
N Σ_i (1 + N_K(q̂)) ‖H(q ∘ (0 i))‖²`, and the kernel by the Cauchy–Schwarz inequality in the
removed position. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter NormedSpace
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace ThermalCrystals.Spectator
open Interacting


theorem kernelPerm_measurable {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Measurable (fun x : SectorConfig N => x ∘ σ) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (σ i))

theorem kernelPerm_embedding {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurableEmbedding (fun x : SectorConfig N => x ∘ σ) := by
  refine ⟨fun x y h => ?_, kernelPerm_measurable σ, fun s hs => ?_⟩
  · funext i
    have := congrFun h (σ.symm i)
    simpa using this
  · have eq : (fun x : SectorConfig N => x ∘ σ) '' s = (fun x : SectorConfig N => x ∘ σ.symm) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change (y ∘ σ) ∘ σ.symm ∈ s
        simpa [Function.comp_def] using hy
      · intro hx
        refine ⟨x ∘ σ.symm, hx, ?_⟩
        funext i
        simp
    rw [eq]
    exact kernelPerm_measurable σ.symm hs

/-- Splitting a configuration into electron `0` and the other electrons preserves the measure. -/
theorem kernelSplit_preserving (S : Lattice) (n : ℕ) :
    MeasurePreserving (fun q : SectorConfig (n+1) => (q 0, q ∘ Fin.succ))
      (fermionConfigMeasure S (n+1)) ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))

theorem kernelHead_qmp (S : Lattice) (n : ℕ) :
    QuasiMeasurePreserving (fun q : SectorConfig (n+1) => q 0)
      (fermionConfigMeasure S (n+1)) (spaceSpinMeasure S) :=
  Measure.quasiMeasurePreserving_fst.comp (kernelSplit_preserving S n).quasiMeasurePreserving

theorem kernelTail_qmp (S : Lattice) (n : ℕ) :
    QuasiMeasurePreserving (fun q : SectorConfig (n+1) => q ∘ Fin.succ)
      (fermionConfigMeasure S (n+1)) (fermionConfigMeasure S n) :=
  Measure.quasiMeasurePreserving_snd.comp (kernelSplit_preserving S n).quasiMeasurePreserving

theorem placeTag_zero_eq {n : ℕ} (y : SectorConfig n) (t : SpaceSpin) :
    placeTag 0 y t = Fin.cons t y := by
  simp [placeTag, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- The creation operator is an alternating sum over the label of the inserted electron. -/
theorem createMode_ae (S : Lattice) {n : ℕ} (f : SpinOrbital S) (Φ : FermionSpace S n) :
    ⇑(createMode f Φ).val =ᵐ[fermionConfigMeasure S (n+1)] fun q =>
      (((Real.sqrt (n+1))⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n+1), permSign (Equiv.swap 0 i) *
        (f ((q ∘ Equiv.swap 0 i) 0) * Φ.val ((q ∘ Equiv.swap 0 i) ∘ Fin.succ)) := by
  classical
  have hpos : 0 < Real.sqrt (n+1) := Real.sqrt_pos.mpr (by positivity)
  have coef : ((Real.sqrt (n+1) : ℝ) : ℂ) * ((n:ℂ)+1)⁻¹ = (((Real.sqrt (n+1))⁻¹ : ℝ) : ℂ) := by
    have hs : ((n:ℂ)+1) = ((Real.sqrt (n+1) : ℝ) : ℂ)^2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    have hne : ((Real.sqrt (n+1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [hs, Complex.ofReal_inv]
    field_simp
  have e1 : (createMode f Φ).val = (((Real.sqrt (n+1))⁻¹ : ℝ) : ℂ) •
      ∑ i : Fin (n+1), signedRelabel S (Equiv.swap 0 i) (insertMode S n f Φ.val) := by
    change ((Real.sqrt (n+1) : ℝ) : ℂ) • ((FermionSpace S (n+1)).orthogonalProjectionOnto
      (insertMode S n f Φ.val)).val = _
    rw [insertion_projection_sum, smul_smul, coef]
  rw [e1]
  have each (i : Fin (n+1)) : ⇑(signedRelabel S (Equiv.swap 0 i) (insertMode S n f Φ.val))
      =ᵐ[fermionConfigMeasure S (n+1)] fun q => permSign (Equiv.swap 0 i) *
        (f ((q ∘ Equiv.swap 0 i) 0) * Φ.val ((q ∘ Equiv.swap 0 i) ∘ Fin.succ)) := by
    filter_upwards [Lp.coeFn_smul (permSign (Equiv.swap (0 : Fin (n+1)) i))
        (fermionPerm S (Equiv.swap 0 i) (insertMode S n f Φ.val)),
      fermionPerm_apply_ae (Equiv.swap 0 i) (insertMode S n f Φ.val),
      (perm_preserving S (Equiv.swap (0 : Fin (n+1)) i)).quasiMeasurePreserving.ae_eq_comp
        (insertMode_ae S f Φ.val)] with q h1 h2 h3
    change (permSign (Equiv.swap 0 i) • fermionPerm S (Equiv.swap 0 i) (insertMode S n f Φ.val)) q = _
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    exact congrArg _ h3
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (n+1))⁻¹ : ℝ) : ℂ)
      (∑ i : Fin (n+1), signedRelabel S (Equiv.swap 0 i) (insertMode S n f Φ.val)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin (n+1) => signedRelabel S (Equiv.swap 0 i)
      (insertMode S n f Φ.val)),
    ae_all_iff.2 each] with q h1 h2 h3
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => h3 i)

/-- The kernel of the commutator for the inserted electron with label `0`. `Φ` and `Φ'` are the
states of the other electrons. -/
def commutatorKernel {n : ℕ} (V : SectorConfig (n+1) → ℝ) (f g : SpaceSpin → ℂ) (Φ Φ' : SectorConfig n → ℂ)
    (q : SectorConfig (n+1)) : ℂ :=
  (f (q 0) * (V q : ℂ) - g (q 0)) * Φ (q ∘ Fin.succ) - f (q 0) * Φ' (q ∘ Fin.succ)

/-- For a permutation-invariant `V`, the vector `V · a†(f)Φ − a†(f)Φ' − a†(g)Φ` is the alternating
sum of `commutatorKernel`. -/
theorem commutator_ae (S : Lattice) {n : ℕ} (V : SectorConfig (n+1) → ℝ)
    (sym : ∀ (σ : Equiv.Perm (Fin (n+1))) q, V (q ∘ σ) = V q)
    (f g : SpinOrbital S) (Φ Φ' : FermionSpace S n) :
    ∀ᵐ q ∂fermionConfigMeasure S (n+1),
      (V q : ℂ) * (createMode f Φ).val q - (createMode f Φ').val q - (createMode g Φ).val q =
        (((Real.sqrt (n+1))⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n+1), permSign (Equiv.swap 0 i) *
          commutatorKernel V f g Φ.val Φ'.val (q ∘ Equiv.swap 0 i) := by
  filter_upwards [createMode_ae S f Φ, createMode_ae S f Φ',
    createMode_ae S g Φ] with q h1 h2 h3
  rw [h1, h2, h3]
  simp only [commutatorKernel, sym, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- The number of electrons with position in `K`. -/
def electronCountNat (K : Set Cell) {n : ℕ} (y : SectorConfig n) : ℕ := by
  classical
  exact (Finset.univ.filter fun k => (y k).1 ∈ K).card

theorem electronCountNat_eq_sum (K : Set Cell) {n : ℕ} (y : SectorConfig n) :
    (electronCountNat K y : ℝ) = ∑ k, K.indicator (fun _ => (1:ℝ)) (y k).1 := by
  classical
  unfold electronCountNat
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h : (y k).1 ∈ K <;> simp [h]

theorem electronCountNat_measurable (K : Set Cell) (hK : MeasurableSet K) (n : ℕ) :
    Measurable (fun y : SectorConfig n => (electronCountNat K y : ℝ)) := by
  simp_rw [electronCountNat_eq_sum]
  exact Finset.measurable_sum _ (fun k _ => (measurable_const.indicator hK).comp
    (measurable_fst.comp (measurable_pi_apply k)))

theorem electronCountNat_perm (K : Set Cell) {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : SectorConfig n) :
    (electronCountNat K (y ∘ σ) : ℝ) = electronCountNat K y := by
  rw [electronCountNat_eq_sum, electronCountNat_eq_sum]
  exact Equiv.sum_comp σ (fun k => K.indicator (fun _ => (1:ℝ)) (y k).1)

theorem electronCountNat_split (K : Set Cell) {n : ℕ} (q : SectorConfig (n+1)) :
    (electronCountNat K q : ℝ) = K.indicator (fun _ => (1:ℝ)) (q 0).1 + electronCountNat K (q ∘ Fin.succ) := by
  rw [electronCountNat_eq_sum, electronCountNat_eq_sum, Fin.sum_univ_succ]
  rfl

/-- If the kernel vanishes unless electron `0` lies in `K`, then the square of its alternating sum
costs a factor of one plus the number of the other electrons in `K`, and no factor of the total
number of electrons. -/
theorem tag_count_sq {n : ℕ} (K : Set Cell) (H : SectorConfig (n+1) → ℂ)
    (hK : ∀ q, (q 0).1 ∉ K → H q = 0) (q : SectorConfig (n+1)) :
    ‖(((Real.sqrt (n+1))⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n+1), permSign (Equiv.swap 0 i) * H (q ∘ Equiv.swap 0 i)‖^2 ≤
      ((n:ℝ)+1)⁻¹ * ∑ i : Fin (n+1),
        (1 + (electronCountNat K ((q ∘ Equiv.swap 0 i) ∘ Fin.succ) : ℝ)) * ‖H (q ∘ Equiv.swap 0 i)‖^2 := by
  classical
  let T := Finset.univ.filter fun i : Fin (n+1) => (q i).1 ∈ K
  let a (i : Fin (n+1)) := ‖H (q ∘ Equiv.swap 0 i)‖
  have head (i : Fin (n+1)) : (q ∘ Equiv.swap 0 i) 0 = q i := by simp
  have off (i : Fin (n+1)) (hi : i ∉ T) : a i = 0 := by
    have : (q i).1 ∉ K := by simpa [T] using hi
    have hq := hK (q ∘ Equiv.swap 0 i) (by rw [head]; exact this)
    simp [a, hq]
  have count (i : Fin (n+1)) (hi : i ∈ T) :
      1 + (electronCountNat K ((q ∘ Equiv.swap 0 i) ∘ Fin.succ) : ℝ) = (T.card : ℝ) := by
    have hiK : (q i).1 ∈ K := by simpa [T] using hi
    have split := electronCountNat_split K (q ∘ Equiv.swap 0 i)
    rw [electronCountNat_perm, head, indicator_of_mem hiK] at split
    have card : (electronCountNat K q : ℝ) = (T.card : ℝ) := rfl
    linarith
  have sn : 0 ≤ Real.sqrt (n+1) := Real.sqrt_nonneg _
  have hN : (0:ℝ) < (n:ℝ)+1 := by positivity
  have norm_sum : ‖∑ i : Fin (n+1), permSign (Equiv.swap 0 i) * H (q ∘ Equiv.swap 0 i)‖ ≤ ∑ i ∈ T, a i := by
    calc _ ≤ ∑ i : Fin (n+1), ‖permSign (Equiv.swap 0 i) * H (q ∘ Equiv.swap 0 i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin (n+1), a i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [norm_mul]
          rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (0 : Fin (n+1)) i)) with e | e <;>
            simp [permSign, e, a]
      _ = ∑ i ∈ T, a i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n+1) => (q i).1 ∈ K)]
          rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i : Fin (n+1) => ¬ (q i).1 ∈ K)
            (fun i hi => off i (by simp [T] at hi ⊢; exact hi)), add_zero]
  have cs : (∑ i ∈ T, a i)^2 ≤ (T.card : ℝ) * ∑ i ∈ T, a i^2 := sq_sum_le_card_mul_sum_sq
  have rhs : ∑ i : Fin (n+1), (1 + (electronCountNat K ((q ∘ Equiv.swap 0 i) ∘ Fin.succ) : ℝ)) * a i^2 =
      (T.card : ℝ) * ∑ i ∈ T, a i^2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n+1) => (q i).1 ∈ K)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i : Fin (n+1) => ¬ (q i).1 ∈ K)
      (fun i hi => by rw [off i (by simp [T] at hi ⊢; exact hi)]; ring), add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [count i hi])
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr sn), mul_pow, inv_pow,
    Real.sq_sqrt hN.le]
  change _ ≤ ((n:ℝ)+1)⁻¹ * ∑ i : Fin (n+1), (1 + (electronCountNat K ((q ∘ Equiv.swap 0 i) ∘ Fin.succ) : ℝ)) * a i^2
  rw [rhs]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
  exact (pow_le_pow_left₀ (norm_nonneg _) norm_sum 2).trans cs

/-! ## The removal as an integral, and Cauchy–Schwarz in the removed position -/

theorem kernel_slice_integrable (S : Lattice) {n : ℕ} (f : SpinOrbital S) (u : SpaceSpinL2 S (n+1)) :
    ∀ᵐ y ∂fermionConfigMeasure S n,
      Integrable (fun t => inner ℂ (f t) (u (placeTag 0 y t))) (spaceSpinMeasure S) := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SpaceSpin) 0).symm
  have he : MeasurePreserving e (μ.prod ν) (fermionConfigMeasure S (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have m := (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving he.quasiMeasurePreserving
  have sq := he.integrable_comp_of_integrable (Lp.memLp u).norm.integrable_sq
  filter_upwards [m.prodMk_right, sq.prod_left_ae] with y hm hsq
  let U t := u (placeTag 0 y t)
  have mU : MemLp U 2 μ := (memLp_two_iff_integrable_sq_norm hm).mpr hsq
  exact (L2.integrable_inner (𝕜:=ℂ) f (mU.toLp U)).congr
    (mU.coeFn_toLp.mono fun t ht => congrArg (inner ℂ (f t)) ht)

theorem placeTag_measurable {n : ℕ} :
    Measurable (fun p : SpaceSpin × SectorConfig n => placeTag 0 p.2 p.1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SpaceSpin) 0).symm.measurable

/-- The annihilation operator as an integral over the removed position. -/
theorem annihilate_ae (S : Lattice) {n : ℕ} (u : SpinOrbital S) (hu : ‖u‖ = 1)
    (ψ : FermionSpace S (n+1)) :
    ⇑(annihilate S n u hu ψ).val =ᵐ[fermionConfigMeasure S n] fun y =>
      ((Real.sqrt (n+1) : ℝ) : ℂ) * ∫ t, inner ℂ (u t) (ψ.val (placeTag 0 y t)) ∂spaceSpinMeasure S := by
  have ne : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have id : insertMode S n u = (tagInsertion S 0 u hu).toContinuousLinearMap := by
    simp [insertMode, ne, hu, normalize_eq_self_of_norm_eq_one hu]
  have r := removeMode_ae S u ψ.val
  rw [id] at r
  rw [annihilate_val]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt (n+1) : ℝ) : ℂ))
    ((tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint ψ.val), r] with y h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

/-- The damping weight of the electrons. -/
def dampWeight (ε : ℝ) (h : Phys → ℝ) (pos : Cell → Phys) {n : ℕ} (y : SectorConfig n) : ℝ :=
  spectatorWeight ε h (fun i => pos (y i).1)

theorem dampWeight_measurable (ε : ℝ) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys}
    (hp : Measurable pos) (n : ℕ) : Measurable (fun y : SectorConfig n => dampWeight ε h pos y) := by
  change Measurable fun y : SectorConfig n => Real.exp (-ε * ∑ i, h (pos (y i).1)^4)
  exact Measurable.exp (Measurable.const_mul (Finset.measurable_fun_sum _
    (fun i _ => ((hh.comp hp).comp (measurable_fst.comp (measurable_pi_apply i))).pow_const 4)) _)

/-- The Cauchy–Schwarz bound of the kernel, for an orbital `u` of norm one that is supported in
`E`. -/
theorem commutatorKernel_cauchySchwarz (S : Lattice) {n : ℕ} (V : SectorConfig (n+1) → ℝ)
    (hVm : Measurable V) (f g u : SpinOrbital S) (hu : ‖u‖ = 1) (E : Set Cell) (hE : MeasurableSet E)
    (hsupp : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ E → u t = 0)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (ψ Vψ : FermionSpace S (n+1))
    (hV : Vψ.val =ᵐ[fermionConfigMeasure S (n+1)] fun q => (V q : ℂ) * ψ.val q) :
    ∀ᵐ q ∂fermionConfigMeasure S (n+1),
      ‖commutatorKernel V f g (sectorDamping S n hε hh hp (annihilate S n u hu ψ)).val
        (sectorDamping S n hε hh hp (annihilate S n u hu Vψ)).val q‖ₑ^2 ≤
      ENNReal.ofReal (((n:ℝ)+1) * dampWeight ε h pos (q ∘ Fin.succ)^2) *
        ∫⁻ t, E.indicator (fun _ => (1:ℝ≥0∞)) t.1 *
          ‖(f (q 0) * ((V q - V (placeTag 0 (q ∘ Fin.succ) t) : ℝ) : ℂ) - g (q 0)) *
            ψ.val (placeTag 0 (q ∘ Fin.succ) t)‖ₑ^2 ∂spaceSpinMeasure S := by
  let J := sectorDamping S n hε hh hp
  let c : ℂ := ((Real.sqrt (n+1) : ℝ) : ℂ)
  let A (y : SectorConfig n) := ∫ t, inner ℂ (u t) (ψ.val (placeTag 0 y t)) ∂spaceSpinMeasure S
  let AV (y : SectorConfig n) := ∫ t, inner ℂ (u t) (Vψ.val (placeTag 0 y t)) ∂spaceSpinMeasure S
  have hΦ : ∀ᵐ y ∂fermionConfigMeasure S n, (J (annihilate S n u hu ψ)).val y =
      (dampWeight ε h pos y : ℂ) * (c * A y) := by
    filter_upwards [sectorDamping_ae S hε hh hp (annihilate S n u hu ψ),
      annihilate_ae S u hu ψ] with y h1 h2
    rw [h1, h2]; rfl
  have hΦ' : ∀ᵐ y ∂fermionConfigMeasure S n, (J (annihilate S n u hu Vψ)).val y =
      (dampWeight ε h pos y : ℂ) * (c * AV y) := by
    filter_upwards [sectorDamping_ae S hε hh hp (annihilate S n u hu Vψ),
      annihilate_ae S u hu Vψ] with y h1 h2
    rw [h1, h2]; rfl
  have slice : ∀ᵐ y ∂fermionConfigMeasure S n,
      (J (annihilate S n u hu ψ)).val y = (dampWeight ε h pos y : ℂ) * (c * A y) ∧
      (J (annihilate S n u hu Vψ)).val y = (dampWeight ε h pos y : ℂ) * (c * AV y) ∧
      Integrable (fun t => inner ℂ (u t) (ψ.val (placeTag 0 y t))) (spaceSpinMeasure S) ∧
      Integrable (fun t => inner ℂ (u t) (Vψ.val (placeTag 0 y t))) (spaceSpinMeasure S) ∧
      (∀ᵐ t ∂spaceSpinMeasure S, Vψ.val (placeTag 0 y t) =
        (V (placeTag 0 y t) : ℂ) * ψ.val (placeTag 0 y t)) := by
    filter_upwards [hΦ, hΦ', kernel_slice_integrable S u ψ.val, kernel_slice_integrable S u Vψ.val,
      fibre_ae hV] with y a b c d e
    exact ⟨a, b, c, d, e⟩
  have uE : ∫⁻ t, ‖u t‖ₑ^2 ∂spaceSpinMeasure S = 1 := by
    have := lintegral_ofReal_norm_sq_Lp u
    simp only [hu, one_pow, ENNReal.ofReal_one] at this
    rw [← this]
    refine lintegral_congr (fun t => ?_)
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  filter_upwards [(kernelTail_qmp S n).ae slice] with q hq
  obtain ⟨ha, hb, ic, id, ie⟩ := hq
  set y := q ∘ Fin.succ
  let X (t : SpaceSpin) : ℂ := (f (q 0) * ((V q - V (placeTag 0 y t) : ℝ) : ℂ) - g (q 0)) *
    ψ.val (placeTag 0 y t)
  have integral : (f (q 0) * (V q : ℂ) - g (q 0)) * A y - f (q 0) * AV y =
      ∫ t, inner ℂ (u t) (X t) ∂spaceSpinMeasure S := by
    have e1 : (fun t => inner ℂ (u t) (X t)) =ᵐ[spaceSpinMeasure S] fun t =>
        (f (q 0) * (V q : ℂ) - g (q 0)) * inner ℂ (u t) (ψ.val (placeTag 0 y t)) -
          f (q 0) * inner ℂ (u t) (Vψ.val (placeTag 0 y t)) := by
      filter_upwards [ie] with t ht
      simp only [X, ht, RCLike.inner_apply, Complex.ofReal_sub]
      ring
    rw [integral_congr_ae e1, integral_sub (ic.const_mul _) (id.const_mul _), integral_const_mul,
      integral_const_mul]
  have kernel : commutatorKernel V f g (J (annihilate S n u hu ψ)).val (J (annihilate S n u hu Vψ)).val q =
      (dampWeight ε h pos y : ℂ) * c * ∫ t, inner ℂ (u t) (X t) ∂spaceSpinMeasure S := by
    rw [← integral]
    simp only [commutatorKernel]
    rw [ha, hb]
    ring
  have mX : Measurable X := by
    have m1 : Measurable (fun t : SpaceSpin => placeTag 0 y t) :=
      placeTag_measurable.comp (measurable_id.prodMk measurable_const)
    exact (((Complex.measurable_ofReal.comp (measurable_const.sub (hVm.comp m1))).const_mul
      (f (q 0))).sub measurable_const).mul ((Lp.stronglyMeasurable ψ.val).measurable.comp m1)
  -- Cauchy–Schwarz in the removed position
  have cs : ‖∫ t, inner ℂ (u t) (X t) ∂spaceSpinMeasure S‖ₑ^2 ≤
      ∫⁻ t, E.indicator (fun _ => (1:ℝ≥0∞)) t.1 * ‖X t‖ₑ^2 ∂spaceSpinMeasure S := by
    have step : ‖∫ t, inner ℂ (u t) (X t) ∂spaceSpinMeasure S‖ₑ ≤
        ∫⁻ t, ‖u t‖ₑ * (E.indicator (fun _ => (1:ℝ≥0∞)) t.1 * ‖X t‖ₑ) ∂spaceSpinMeasure S := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [hsupp] with t ht
      by_cases hE : t.1 ∈ E
      · rw [indicator_of_mem hE, one_mul]
        exact eNorm_inner_le_eNorm _ _
      · rw [ht hE]; simp
    have mI : Measurable (fun t : SpaceSpin => E.indicator (fun _ => (1:ℝ≥0∞)) t.1) :=
      (measurable_const.indicator hE).comp measurable_fst
    calc _ ≤ (∫⁻ t, ‖u t‖ₑ * (E.indicator (fun _ => (1:ℝ≥0∞)) t.1 * ‖X t‖ₑ) ∂spaceSpinMeasure S)^2 := by
          gcongr
      _ ≤ (∫⁻ t, ‖u t‖ₑ^2 ∂spaceSpinMeasure S) *
            ∫⁻ t, (E.indicator (fun _ => (1:ℝ≥0∞)) t.1 * ‖X t‖ₑ)^2 ∂spaceSpinMeasure S :=
          lintegral_mul_sq_le (Lp.stronglyMeasurable u).measurable.eNorm.aemeasurable
            (mI.mul mX.eNorm).aemeasurable
      _ = _ := by
          rw [uE, one_mul]
          refine lintegral_congr (fun t => ?_)
          by_cases hE : t.1 ∈ E <;> simp [hE]
  rw [kernel, eNorm_mul, eNorm_mul, mul_pow, mul_pow]
  have cn : ‖c‖ₑ^2 = ENNReal.ofReal ((n:ℝ)+1) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (by positivity)
  have wn : ‖(dampWeight ε h pos y : ℂ)‖ₑ^2 = ENNReal.ofReal (dampWeight ε h pos y^2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [cn, wn, ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (dampWeight ε h pos y ^ 2))]
  gcongr

/-! ## The integrated bound of the alternating sum -/

theorem tag_count_lintegral (S : Lattice) {n : ℕ} (K : Set Cell) (hKm : MeasurableSet K)
    (H : SectorConfig (n+1) → ℂ) (hH : Measurable H) (hK : ∀ q, (q 0).1 ∉ K → H q = 0) :
    (∫⁻ q, ‖(((Real.sqrt (n+1))⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n+1), permSign (Equiv.swap 0 i) *
        H (q ∘ Equiv.swap 0 i)‖ₑ^2 ∂fermionConfigMeasure S (n+1)) ≤
      ∫⁻ q, ENNReal.ofReal (1 + (electronCountNat K (q ∘ Fin.succ) : ℝ)) * ‖H q‖ₑ^2
        ∂fermionConfigMeasure S (n+1) := by
  let W (q : SectorConfig (n+1)) : ℝ≥0∞ :=
    ENNReal.ofReal (1 + (electronCountNat K (q ∘ Fin.succ) : ℝ)) * ‖H q‖ₑ^2
  have mW : Measurable W :=
    (((measurable_const.add ((electronCountNat_measurable K hKm n).comp
      (measurable_pi_iff.mpr fun k => measurable_pi_apply _)))).ennreal_ofReal).mul (hH.eNorm.pow_const 2)
  have point (q : SectorConfig (n+1)) :
      ‖(((Real.sqrt (n+1))⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n+1), permSign (Equiv.swap 0 i) *
        H (q ∘ Equiv.swap 0 i)‖ₑ^2 ≤
      ENNReal.ofReal (((n:ℝ)+1)⁻¹) * ∑ i : Fin (n+1), W (q ∘ Equiv.swap 0 i) := by
    have h := ENNReal.ofReal_le_ofReal (tag_count_sq K H hK q)
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine (lintegral_mono point).trans (le_of_eq ?_)
  have hm : Measurable (fun q : SectorConfig (n+1) => ∑ i : Fin (n+1), W (q ∘ Equiv.swap 0 i)) :=
    Finset.measurable_sum _ (fun i _ => mW.comp (kernelPerm_measurable _))
  rw [lintegral_const_mul _ hm]
  rw [lintegral_finsetSum (μ := fermionConfigMeasure S (n+1)) Finset.univ
    (f := fun i q => W (q ∘ Equiv.swap 0 i)) (fun i _ => mW.comp (kernelPerm_measurable _))]
  have each (i : Fin (n+1)) : ∫⁻ q, W (q ∘ Equiv.swap 0 i) ∂fermionConfigMeasure S (n+1) =
      ∫⁻ q, W q ∂fermionConfigMeasure S (n+1) :=
    (perm_preserving S _).lintegral_comp_emb (kernelPerm_embedding _) W
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-! ## The cost of moving an electron -/

/-- The cost of moving electron `0` to `x₀`: its old position lies in `E`, the other electrons
enter through their number in `K` and the squared damping, and the energy difference is the change
of `V` minus the potential `v` at `x₀`. -/
def electronRelocTerm {n : ℕ} (V : SectorConfig (n+1) → ℝ) (v : SpaceSpin → ℝ) (E K : Set Cell)
    (w : SectorConfig n → ℝ) (x₀ : SpaceSpin) (q : SectorConfig (n+1)) : ℝ≥0∞ :=
  E.indicator (fun _ => (1:ℝ≥0∞)) (q 0).1 *
    ENNReal.ofReal ((1 + (electronCountNat K (q ∘ Fin.succ) : ℝ)) * w (q ∘ Fin.succ)^2 *
      (V (placeTag 0 (q ∘ Fin.succ) x₀) - V q - v x₀)^2)

/-- The cost of moving an electron to `x₀`, summed over the electrons. -/
def electronRelocCost {n : ℕ} (V : SectorConfig (n+1) → ℝ) (v : SpaceSpin → ℝ) (E K : Set Cell)
    (w : SectorConfig n → ℝ) (x₀ : SpaceSpin) (q : SectorConfig (n+1)) : ℝ≥0∞ :=
  ∑ i : Fin (n+1), electronRelocTerm V v E K w x₀ (q ∘ Equiv.swap 0 i)

theorem electronRelocTerm_measurable {n : ℕ} {V : SectorConfig (n+1) → ℝ} (hV : Measurable V)
    (v : SpaceSpin → ℝ) {E K : Set Cell} (hE : MeasurableSet E) (hK : MeasurableSet K)
    {w : SectorConfig n → ℝ} (hw : Measurable w) (x₀ : SpaceSpin) :
    Measurable (electronRelocTerm V v E K w x₀) := by
  have tail : Measurable (fun q : SectorConfig (n+1) => q ∘ Fin.succ) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply _
  have ins : Measurable (fun q : SectorConfig (n+1) => placeTag 0 (q ∘ Fin.succ) x₀) :=
    placeTag_measurable.comp (measurable_const.prodMk tail)
  exact ((measurable_const.indicator hE).comp (measurable_fst.comp (measurable_pi_apply 0))).mul
    (((((measurable_const.add ((electronCountNat_measurable K hK n).comp tail)).mul
      ((hw.comp tail).pow_const 2)).mul
      ((((hV.comp ins).sub hV).sub measurable_const).pow_const 2))).ennreal_ofReal)

/-- The absolute value of an antisymmetric state is invariant under permutations. -/
theorem fermion_norm_perm_ae (S : Lattice) {N : ℕ} (ψ : FermionSpace S N) (σ : Equiv.Perm (Fin N)) :
    ∀ᵐ q ∂fermionConfigMeasure S N, ‖ψ.val (q ∘ σ)‖ₑ = ‖ψ.val q‖ₑ := by
  have p := fermionPerm_apply_ae σ ψ.val
  rw [(mem_fermionSpace _).mp ψ.property σ] at p
  filter_upwards [p, Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) ψ.val] with q h1 h2
  rw [← h1, h2, Pi.smul_apply, smul_eq_mul, eNorm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

/-- For an antisymmetric state, `N` times the mean of `F` is the mean of the sum of `F` over the
exchanges of electron `0` with each electron. -/
theorem electronRelocTerm_symmetrize (S : Lattice) {n : ℕ} (F : SectorConfig (n+1) → ℝ≥0∞) (hF : Measurable F)
    (ψ : FermionSpace S (n+1)) :
    ((n:ℝ≥0∞)+1) * ∫⁻ q, F q * ‖ψ.val q‖ₑ^2 ∂fermionConfigMeasure S (n+1) =
      ∫⁻ q, (∑ i : Fin (n+1), F (q ∘ Equiv.swap 0 i)) * ‖ψ.val q‖ₑ^2 ∂fermionConfigMeasure S (n+1) := by
  have mψ : Measurable (fun q => ‖ψ.val q‖ₑ^2) := (Lp.stronglyMeasurable ψ.val).measurable.eNorm.pow_const 2
  have each (i : Fin (n+1)) : ∫⁻ q, F (q ∘ Equiv.swap 0 i) * ‖ψ.val q‖ₑ^2 ∂fermionConfigMeasure S (n+1) =
      ∫⁻ q, F q * ‖ψ.val q‖ₑ^2 ∂fermionConfigMeasure S (n+1) := by
    rw [← (perm_preserving S (Equiv.swap (0 : Fin (n+1)) i)).lintegral_comp_emb
      (kernelPerm_embedding _) (fun q => F q * ‖ψ.val q‖ₑ^2)]
    apply lintegral_congr_ae
    filter_upwards [fermion_norm_perm_ae S ψ (Equiv.swap 0 i)] with q hq
    rw [hq]
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum (μ := fermionConfigMeasure S (n+1)) Finset.univ
    (f := fun i q => F (q ∘ Equiv.swap 0 i) * ‖ψ.val q‖ₑ^2)
    (fun i _ => (hF.comp (kernelPerm_measurable _)).mul mψ)]
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem kernelSplit_embedding (n : ℕ) :
    MeasurableEmbedding (fun q : SectorConfig (n+1) => (q 0, q ∘ Fin.succ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SpaceSpin) 0).measurableEmbedding

theorem placeTag_preserving (S : Lattice) (n : ℕ) :
    MeasurePreserving (fun p : SpaceSpin × SectorConfig n => placeTag 0 p.2 p.1)
      ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) (fermionConfigMeasure S (n+1)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) 0).symm

theorem placeTag_embedding (n : ℕ) :
    MeasurableEmbedding (fun p : SpaceSpin × SectorConfig n => placeTag 0 p.2 p.1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SpaceSpin) 0).symm.measurableEmbedding

theorem placeTag_head {n : ℕ} (y : SectorConfig n) (t : SpaceSpin) : placeTag 0 y t 0 = t := by
  rw [placeTag_zero_eq]; rfl

theorem placeTag_tail {n : ℕ} (y : SectorConfig n) (t : SpaceSpin) : placeTag 0 y t ∘ Fin.succ = y := by
  rw [placeTag_zero_eq]; rfl

theorem placeTag_self {n : ℕ} (q : SectorConfig (n+1)) : placeTag 0 (q ∘ Fin.succ) (q 0) = q := by
  rw [placeTag_zero_eq]; exact Fin.cons_self_tail q

/-- **The bound of the commutator on one state.** For a permutation-invariant measurable `V`,
functions `f` supported in `K` and `g = v f`, and `u` supported in `E`, the squared norm of `V
a†(f)J a(u)ψ − a†(f)J a(u)(Vψ) − a†(g) J a(u) ψ` is at most the integral over the new position,
with weight `|f|²`, of the cost of moving an electron in the state `ψ`. -/
theorem damped_commutator_ket_bound (S : Lattice) {n : ℕ} (V : SectorConfig (n+1) → ℝ)
    (hVm : Measurable V) (sym : ∀ (σ : Equiv.Perm (Fin (n+1))) q, V (q ∘ σ) = V q)
    (f g u : SpinOrbital S) (hu : ‖u‖ = 1) (E K : Set Cell) (hE : MeasurableSet E) (hK : MeasurableSet K)
    (hsupp : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ E → u t = 0)
    (hfK : ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ K → f x = 0)
    (v : SpaceSpin → ℝ) (hg : ∀ᵐ x ∂spaceSpinMeasure S, g x = (v x : ℂ) * f x)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (ψ Vψ : FermionSpace S (n+1))
    (hV : Vψ.val =ᵐ[fermionConfigMeasure S (n+1)] fun q => (V q : ℂ) * ψ.val q) :
    (∫⁻ q, ‖(V q : ℂ) * (createMode f (sectorDamping S n hε hh hp (annihilate S n u hu ψ))).val q -
        (createMode f (sectorDamping S n hε hh hp (annihilate S n u hu Vψ))).val q -
        (createMode g (sectorDamping S n hε hh hp (annihilate S n u hu ψ))).val q‖ₑ^2
        ∂fermionConfigMeasure S (n+1)) ≤
      ∫⁻ x₀, ‖f x₀‖ₑ^2 * ∫⁻ q, electronRelocCost V v E K (dampWeight ε h pos) x₀ q * ‖ψ.val q‖ₑ^2
        ∂fermionConfigMeasure S (n+1) ∂spaceSpinMeasure S := by
  classical
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let J := sectorDamping S n hε hh hp
  let Φ := J (annihilate S n u hu ψ)
  let Φ' := J (annihilate S n u hu Vψ)
  let w := dampWeight ε h pos (n := n)
  have hw : Measurable w := dampWeight_measurable ε hh hp n
  have tail : Measurable (fun q : SectorConfig (n+1) => q ∘ Fin.succ) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply _
  let H := commutatorKernel V f g Φ.val Φ'.val
  have mH : Measurable H := by
    have h0 : Measurable (fun q : SectorConfig (n+1) => q 0) := measurable_pi_apply 0
    have mf := (Lp.stronglyMeasurable f).measurable.comp h0
    have mg := (Lp.stronglyMeasurable g).measurable.comp h0
    have mΦ := (Lp.stronglyMeasurable Φ.val).measurable.comp tail
    have mΦ' := (Lp.stronglyMeasurable Φ'.val).measurable.comp tail
    exact (((mf.mul (Complex.measurable_ofReal.comp hVm)).sub mg).mul mΦ).sub (mf.mul mΦ')
  let H' := {q : SectorConfig (n+1) | (q 0).1 ∈ K}.indicator H
  have mH' : Measurable H' := mH.indicator (hK.preimage (measurable_fst.comp (measurable_pi_apply 0)))
  have hH'K (q : SectorConfig (n+1)) (hq : (q 0).1 ∉ K) : H' q = 0 :=
    indicator_of_notMem (s := {q : SectorConfig (n+1) | (q 0).1 ∈ K}) hq _
  have HH' : ∀ᵐ q ∂fermionConfigMeasure S (n+1), H q = H' q := by
    filter_upwards [(kernelHead_qmp S n).ae hfK, (kernelHead_qmp S n).ae hg] with q h1 h2
    by_cases hq : (q 0).1 ∈ K
    · exact (indicator_of_mem (s := {q : SectorConfig (n+1) | (q 0).1 ∈ K}) hq H).symm
    · rw [hH'K q hq]
      simp only [H, commutatorKernel, h2, h1 hq]
      ring
  have slots : ∀ᵐ q ∂fermionConfigMeasure S (n+1),
      (V q : ℂ) * (createMode f Φ).val q - (createMode f Φ').val q - (createMode g Φ).val q =
        (((Real.sqrt (n+1))⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n+1), permSign (Equiv.swap 0 i) *
          H' (q ∘ Equiv.swap 0 i) := by
    have each : ∀ i : Fin (n+1), ∀ᵐ q ∂fermionConfigMeasure S (n+1),
        H (q ∘ Equiv.swap 0 i) = H' (q ∘ Equiv.swap 0 i) := fun i =>
      (perm_preserving S (Equiv.swap 0 i)).quasiMeasurePreserving.ae HH'
    filter_upwards [commutator_ae S V sym f g Φ Φ', ae_all_iff.2 each] with q h1 h2
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => congrArg _ (h2 i))
  let cnt (y : SectorConfig n) : ℝ≥0∞ := ENNReal.ofReal (1 + (electronCountNat K y : ℝ))
  have cs := commutatorKernel_cauchySchwarz S V hVm f g u hu E hE hsupp hε hh hp ψ Vψ hV
  -- the integrand after Cauchy–Schwarz, in head–spectator coordinates
  let T (x₀ : SpaceSpin) (p : SpaceSpin × SectorConfig n) : ℝ≥0∞ :=
    electronRelocTerm V v E K w x₀ (placeTag 0 p.2 p.1) * ‖ψ.val (placeTag 0 p.2 p.1)‖ₑ^2
  let I (x₀ : SpaceSpin) (y : SectorConfig n) : ℝ≥0∞ :=
    ENNReal.ofReal ((n:ℝ)+1) * (‖f x₀‖ₑ^2 * ∫⁻ t, T x₀ (t, y) ∂μ)
  have step1 : (∫⁻ q, ‖(V q : ℂ) * (createMode f Φ).val q - (createMode f Φ').val q -
      (createMode g Φ).val q‖ₑ^2 ∂fermionConfigMeasure S (n+1)) ≤
      ∫⁻ q, I (q 0) (q ∘ Fin.succ) ∂fermionConfigMeasure S (n+1) := by
    rw [lintegral_congr_ae (slots.mono fun q hq => by rw [hq])]
    refine (tag_count_lintegral S K hK H' mH' hH'K).trans (lintegral_mono_ae ?_)
    filter_upwards [cs, (kernelHead_qmp S n).ae hg] with q hq hgq
    have h'le : ‖H' q‖ₑ ≤ ‖H q‖ₑ := by
      by_cases hk : (q 0).1 ∈ K
      · exact le_of_eq (by simp [H', indicator_of_mem (s := {q : SectorConfig (n+1) | (q 0).1 ∈ K}) hk])
      · rw [hH'K q hk]; simp
    calc ENNReal.ofReal (1 + (electronCountNat K (q ∘ Fin.succ) : ℝ)) * ‖H' q‖ₑ^2
        ≤ cnt (q ∘ Fin.succ) * (ENNReal.ofReal (((n:ℝ)+1) * w (q ∘ Fin.succ)^2) *
          ∫⁻ t, E.indicator (fun _ => (1:ℝ≥0∞)) t.1 *
            ‖(f (q 0) * ((V q - V (placeTag 0 (q ∘ Fin.succ) t) : ℝ) : ℂ) - g (q 0)) *
              ψ.val (placeTag 0 (q ∘ Fin.succ) t)‖ₑ^2 ∂μ) := by
          gcongr
          exact (pow_le_pow_left₀ zero_le h'le 2).trans hq
      _ = I (q 0) (q ∘ Fin.succ) := by
          simp only [I, T, cnt]
          rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
            ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp)]
          refine lintegral_congr (fun t => ?_)
          have hcomb : f (q 0) * ((V q - V (placeTag 0 (q ∘ Fin.succ) t) : ℝ) : ℂ) - g (q 0) =
              f (q 0) * ((V (placeTag 0 (q ∘ Fin.succ) (q 0)) - V (placeTag 0 (q ∘ Fin.succ) t) -
                v (q 0) : ℝ) : ℂ) := by
            rw [hgq, placeTag_self]; push_cast; ring
          rw [hcomb, electronRelocTerm, placeTag_head, placeTag_tail, eNorm_mul, eNorm_mul, mul_pow, mul_pow]
          have hD (D : ℝ) : ‖(D : ℂ)‖ₑ^2 = ENNReal.ofReal (D^2) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
              Real.norm_eq_abs, sq_abs]
          rw [hD, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
          ring
  have mT (x₀ : SpaceSpin) : Measurable (T x₀) :=
    ((electronRelocTerm_measurable hVm v hE hK hw x₀).mul
      ((Lp.stronglyMeasurable ψ.val).measurable.eNorm.pow_const 2)).comp placeTag_measurable
  have step2 : (∫⁻ q, I (q 0) (q ∘ Fin.succ) ∂fermionConfigMeasure S (n+1)) ≤
      ∫⁻ x₀, ∫⁻ y, I x₀ y ∂ν ∂μ := by
    exact le_of_eq_of_le ((kernelSplit_preserving S n).lintegral_comp_emb (kernelSplit_embedding n)
      (fun p => I p.1 p.2)) (lintegral_prod_le _)
  refine step1.trans (step2.trans (lintegral_mono (fun x₀ => le_of_eq ?_)))
  simp only [I]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
    ← lintegral_prod_symm (T x₀) (mT x₀).aemeasurable,
    (placeTag_preserving S n).lintegral_comp_emb (placeTag_embedding n)
      (fun q => electronRelocTerm V v E K w x₀ q * ‖ψ.val q‖ₑ^2)]
  rw [← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
  congr 1
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    electronRelocTerm_symmetrize S _ (electronRelocTerm_measurable hVm v hE hK hw x₀) ψ]
  rfl

end ThermalCrystals.Spectator

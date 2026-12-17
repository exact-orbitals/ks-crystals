import ThermalCrystals.GibbsNonvacuity.FreeResolvent
import ThermalCrystals.GibbsCompactSpectralBasis

/-! # Compact interacting resolvent and sector eigenbasis

Let `V` be a real permutation-invariant configuration potential with a Kato–Rellich
bound `‖V u‖ ≤ ‖T u‖ / 4 + b ‖u‖` on the physical H² domain. At the shift `s = 4b + 1`
the operator `A = V (T + s)⁻¹` has norm at most `1/2` on every fermionic spin sector,
so `R = (T + s)⁻¹ (1 + A)⁻¹` is a compact, symmetric and injective inverse of
`T + V + s` there. Its Hilbert eigenbasis gives a complete orthonormal family of strong
H² eigenfunctions of `T + V` in the sector. Each energy is bounded below by three
quarters of its kinetic form, minus `2b`.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace ThermalCrystals.GibbsNonvacuity

open PhysicalBoundary

variable {N : ℕ}

/-- A configuration potential on ordered space–spin configurations. -/
abbrev ConfigPot (N : ℕ) := (Fin N → Cell × Fin 2) → ℝ

/-- Kato–Rellich bound, relative constant one quarter, on the physical H² domain. -/
structure KatoQuarter (S : Lattice) (N : ℕ) (V : ConfigPot N) where
  b : ℝ
  b_nonneg : 0 ≤ b
  memLp : ∀ u : SpaceSpinL2 S N, sectorMemH2 S u →
    MemLp (fun x => (V x : ℂ) * u x) 2 (fermionConfigMeasure S N)
  bound : ∀ u (hu : sectorMemH2 S u),
    ‖(memLp u hu).toLp (fun x => (V x : ℂ) * u x)‖ ≤ (1/4) * ‖sectorKinOp S u hu‖ + b * ‖u‖

variable {S : Lattice} {V : ConfigPot N}

/-- Physical potential multiplication on an L² vector whose product is L². -/
abbrev potMul (V : ConfigPot N) (u : SpaceSpinL2 S N)
    (h : MemLp (fun x => (V x : ℂ) * u x) 2 (fermionConfigMeasure S N)) : SpaceSpinL2 S N :=
  h.toLp (fun x => (V x : ℂ) * u x)

theorem potMul_ae (u : SpaceSpinL2 S N)
    (h : MemLp (fun x => (V x : ℂ) * u x) 2 (fermionConfigMeasure S N)) :
    ⇑(potMul V u h) =ᵐ[fermionConfigMeasure S N] fun x => (V x : ℂ) * u x :=
  h.coeFn_toLp

theorem potMul_congr {u v : SpaceSpinL2 S N} (huv : u = v)
    (hu : MemLp (fun x => (V x : ℂ) * u x) 2 (fermionConfigMeasure S N))
    (hv : MemLp (fun x => (V x : ℂ) * v x) 2 (fermionConfigMeasure S N)) :
    potMul V u hu = potMul V v hv := by subst huv; rfl

/-- The potential is symmetric on the H² pairing. -/
theorem inner_potMul (u v : SpaceSpinL2 S N)
    (hu : MemLp (fun x => (V x : ℂ) * u x) 2 (fermionConfigMeasure S N))
    (hv : MemLp (fun x => (V x : ℂ) * v x) 2 (fermionConfigMeasure S N)) :
    inner ℂ u (potMul V v hv) = inner ℂ (potMul V u hu) v := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potMul_ae u hu, potMul_ae v hv] with x h₁ h₂
  rw [h₁, h₂]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem kin_symm (u v : SpaceSpinL2 S N) (hu : sectorMemH2 S u) (hv : sectorMemH2 S v) :
    inner ℂ u (sectorKinOp S v hv) = inner ℂ (sectorKinOp S u hu) v := by
  rw [← sectorKin_eq_inner_kinOp S u v hu.memH1 hv, ← inner_conj_symm,
    ← sectorKin_eq_inner_kinOp S v u hv.memH1 hu, sectorKin_conj]

/-- Permutation-invariant potentials preserve every spin trace sector. -/
theorem potMul_mem_trace (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, V (x ∘ σ) = V x)
    (t : SpinTrace N) {u : SpaceSpinL2 S N} (hu : u ∈ t.space S)
    (h : MemLp (fun x => (V x : ℂ) * u x) 2 (fermionConfigMeasure S N)) :
    potMul V u h ∈ t.space S := by
  have hferm (hf : u ∈ FermionSpace S N) : potMul V u h ∈ FermionSpace S N := by
    apply (mem_fermionSpace _).mpr
    intro σ
    have mp : MeasurePreserving (fun x : Fin N → Cell × Fin 2 => x ∘ σ)
        (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
      measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
        σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
    apply Lp.ext
    filter_upwards [fermionPerm_apply_ae σ (potMul V u h),
      mp.quasiMeasurePreserving.ae (potMul_ae u h), potMul_ae u h,
      Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)) (potMul V u h),
      fermionPerm_apply_ae σ u, Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)) u]
      with x h₁ h₂ h₃ h₄ h₅ h₆
    have hs := (mem_fermionSpace _).mp hf σ
    have h₇ : u (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * u x := by
      rw [← h₅, hs, h₆]; rfl
    rw [h₁, h₂, h₄, Pi.smul_apply, h₃, hperm, h₇, smul_eq_mul]
    ring
  cases t with
  | full => exact hferm hu
  | fixed k =>
    refine (mem_spinSector _ _).mpr ⟨hferm ((mem_spinSector _ _).mp hu).1, ?_⟩
    filter_upwards [((mem_spinSector _ _).mp hu).2, potMul_ae u h] with x h₁ h₂ hk
    rw [h₂, h₁ hk, mul_zero]

/-! ## The bounded perturbation `A = V (T + s)⁻¹` -/

section Perturbation

variable (K : KatoQuarter S N V)

/-- The shift `s = 4b + 1`. -/
def KatoQuarter.shift : ℝ := 4 * K.b + 1

theorem KatoQuarter.shift_pos : 0 < K.shift := by
  unfold KatoQuarter.shift; linarith [K.b_nonneg]

/-- `(T + s)⁻¹` at the Kato shift. -/
abbrev KatoQuarter.R0 : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N := freeRes S K.shift_pos

/-- The linear map `f ↦ V (T + s)⁻¹ f`. -/
def KatoQuarter.pertLin : SpaceSpinL2 S N →ₗ[ℂ] SpaceSpinL2 S N where
  toFun f := potMul V (K.R0 f) (K.memLp _ (freeRes_memH2 S K.shift_pos f))
  map_add' f g := by
    apply Lp.ext
    have e := map_add K.R0 f g
    filter_upwards [potMul_ae _ (K.memLp _ (freeRes_memH2 S K.shift_pos (f + g))),
      potMul_ae _ (K.memLp _ (freeRes_memH2 S K.shift_pos f)),
      potMul_ae _ (K.memLp _ (freeRes_memH2 S K.shift_pos g)),
      Lp.coeFn_add (potMul V (K.R0 f) (K.memLp _ (freeRes_memH2 S K.shift_pos f)))
        (potMul V (K.R0 g) (K.memLp _ (freeRes_memH2 S K.shift_pos g))),
      Lp.coeFn_add (K.R0 f) (K.R0 g)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, e, h₅, Pi.add_apply]
    ring
  map_smul' c f := by
    apply Lp.ext
    have e := map_smul K.R0 c f
    filter_upwards [potMul_ae _ (K.memLp _ (freeRes_memH2 S K.shift_pos (c • f))),
      potMul_ae _ (K.memLp _ (freeRes_memH2 S K.shift_pos f)),
      Lp.coeFn_smul c (potMul V (K.R0 f) (K.memLp _ (freeRes_memH2 S K.shift_pos f))),
      Lp.coeFn_smul c (K.R0 f)] with x h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂, e, h₄, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring

theorem KatoQuarter.pertLin_bound (f : SpaceSpinL2 S N) : ‖K.pertLin f‖ ≤ (1/2) * ‖f‖ := by
  have hb := K.bound _ (freeRes_memH2 S K.shift_pos f)
  have h1 := norm_kinOp_freeRes_le S K.shift_pos f
  have h2 := norm_freeRes_le S K.shift_pos f
  have hs : K.b * K.shift⁻¹ ≤ 1/4 := by
    unfold KatoQuarter.shift
    rw [mul_inv_le_iff₀ (by linarith [K.b_nonneg])]
    linarith [K.b_nonneg]
  change ‖potMul V (K.R0 f) (K.memLp _ (freeRes_memH2 S K.shift_pos f))‖ ≤ _
  have hn := norm_nonneg f
  calc _ ≤ (1/4) * ‖sectorKinOp S (K.R0 f) (freeRes_memH2 S K.shift_pos f)‖ + K.b * ‖K.R0 f‖ := hb
    _ ≤ (1/4) * ‖f‖ + K.b * (K.shift⁻¹ * ‖f‖) := by
      gcongr
      · exact K.b_nonneg
    _ ≤ (1/2) * ‖f‖ := by nlinarith

/-- The bounded perturbation `A = V (T + s)⁻¹`. -/
def KatoQuarter.pert : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  K.pertLin.mkContinuous (1/2) K.pertLin_bound

theorem KatoQuarter.pert_apply (f : SpaceSpinL2 S N) :
    K.pert f = potMul V (K.R0 f) (K.memLp _ (freeRes_memH2 S K.shift_pos f)) := rfl

end Perturbation

/-! ## Restriction to a closed invariant subspace -/

/-- Restriction of an operator to a closed invariant submodule. -/
def restrictOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : Submodule ℂ E) (T : E →L[ℂ] E) (h : ∀ x ∈ W, T x ∈ W) : W →L[ℂ] W :=
  (T ∘L W.subtypeL).codRestrict W (fun x => h x x.2)

@[simp] theorem restrictOp_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : Submodule ℂ E) (T : E →L[ℂ] E) (h : ∀ x ∈ W, T x ∈ W) (x : W) :
    ((restrictOp W T h x : W) : E) = T x := rfl

theorem restrictOp_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : Submodule ℂ E) (hW : IsClosed (W : Set E)) (T : E →L[ℂ] E)
    (h : ∀ x ∈ W, T x ∈ W) (hT : IsCompactOperator T) :
    IsCompactOperator (restrictOp W T h) :=
  (hT.comp_clm W.subtypeL).codRestrict (fun x => h x x.2) hW

/-! ## The interacting resolvent on one sector -/

section Sector

variable (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, V (x ∘ σ) = V x)
  (K : KatoQuarter S N V) (t : SpinTrace N)

include hperm in
theorem KatoQuarter.pert_mem (x : SpaceSpinL2 S N) (hx : x ∈ t.space S) :
    K.pert x ∈ t.space S :=
  potMul_mem_trace hperm t (freeRes_mem_trace S K.shift_pos t hx)
    (K.memLp _ (freeRes_memH2 S K.shift_pos x))

theorem KatoQuarter.R0_mem (x : SpaceSpinL2 S N) (hx : x ∈ t.space S) :
    K.R0 x ∈ t.space S :=
  freeRes_mem_trace S K.shift_pos t hx

local notation "Ksp" => (t.space S : Submodule ℂ (SpaceSpinL2 S N))

instance sector_complete : CompleteSpace (t.space S) :=
  (spinTrace_isClosed S t).completeSpace_coe

/-- `A` restricted to the sector. -/
def sectorPert : (t.space S) →L[ℂ] (t.space S) :=
  restrictOp _ K.pert (K.pert_mem hperm t)

theorem sectorPert_norm : ‖sectorPert hperm K t‖ < 1 := by
  have h : ‖sectorPert hperm K t‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖K.pert x‖ ≤ _
    exact K.pert.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by norm_num) _) x
  linarith

/-- `1 + A` on the sector, as a unit of the operator algebra. -/
def sectorUnit : ((t.space S) →L[ℂ] (t.space S))ˣ :=
  Units.oneSub (-sectorPert hperm K t) (lt_of_eq_of_lt (ContinuousLinearMap.opNorm_neg _) (sectorPert_norm hperm K t))

/-- The interacting resolvent `(T + V + s)⁻¹ = (T + s)⁻¹ (1 + A)⁻¹` on the sector. -/
def sectorRes : (t.space S) →L[ℂ] (t.space S) :=
  restrictOp _ K.R0 (K.R0_mem t) ∘L ↑(sectorUnit hperm K t)⁻¹

theorem sectorRes_compact : IsCompactOperator (sectorRes hperm K t) := by
  have h := (restrictOp_compact _ (spinTrace_isClosed S t) _ (K.R0_mem t)
    (freeRes_compact S K.shift_pos)).comp_clm
      (↑(sectorUnit hperm K t)⁻¹ : (t.space S) →L[ℂ] (t.space S))
  unfold sectorRes
  rw [ContinuousLinearMap.coe_comp]
  exact h

theorem sectorRes_coe (x : t.space S) :
    ((sectorRes hperm K t x : t.space S) : SpaceSpinL2 S N) =
      K.R0 (((↑(sectorUnit hperm K t)⁻¹ : (t.space S) →L[ℂ] (t.space S)) x : t.space S) :
        SpaceSpinL2 S N) := rfl

theorem sectorUnit_inv_eqn (x : t.space S) :
    (((↑(sectorUnit hperm K t)⁻¹ : (t.space S) →L[ℂ] (t.space S)) x : t.space S) :
        SpaceSpinL2 S N) +
      K.pert (((↑(sectorUnit hperm K t)⁻¹ : (t.space S) →L[ℂ] (t.space S)) x : t.space S) :
        SpaceSpinL2 S N) = x := by
  generalize hy : (↑(sectorUnit hperm K t)⁻¹ : (t.space S) →L[ℂ] (t.space S)) x = y
  have h : (sectorUnit hperm K t : (t.space S) →L[ℂ] (t.space S)) y = x := by
    rw [← hy]
    change ((sectorUnit hperm K t : (t.space S) →L[ℂ] (t.space S)) *
      ↑(sectorUnit hperm K t)⁻¹) x = x
    rw [Units.mul_inv]; rfl
  have hval : (sectorUnit hperm K t : (t.space S) →L[ℂ] (t.space S)) =
      1 - (-sectorPert hperm K t) := rfl
  rw [hval] at h
  have h' := congrArg Subtype.val h
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.one_apply, sub_neg_eq_add, Submodule.coe_add] at h'
  exact h'

/-- The resolvent equation: `(T + V + s) R x = x`, with `R x` in H² and `V R x` in L². -/
theorem sectorRes_eqn (x : t.space S) (u : SpaceSpinL2 S N)
    (hu : ((sectorRes hperm K t x : t.space S) : SpaceSpinL2 S N) = u) :
    ∃ h2 : sectorMemH2 S u, ∃ hm : MemLp (fun x => (V x : ℂ) * u x) 2 (fermionConfigMeasure S N),
      sectorKinOp S u h2 + potMul V u hm + (K.shift : ℂ) • u = x := by
  have hy := sectorUnit_inv_eqn hperm K t x
  rw [sectorRes_coe] at hu
  generalize (((↑(sectorUnit hperm K t)⁻¹ : (t.space S) →L[ℂ] (t.space S)) x : t.space S) :
    SpaceSpinL2 S N) = y at hy hu
  subst hu
  refine ⟨freeRes_memH2 S K.shift_pos y, K.memLp _ (freeRes_memH2 S K.shift_pos y), ?_⟩
  rw [← hy, ← K.pert_apply, add_right_comm, kinOp_freeRes]

theorem kinOp_zero (h : sectorMemH2 S (0 : SpaceSpinL2 S N)) : sectorKinOp S 0 h = 0 :=
  eq_of_sectorCoeff S fun s n => by
    rw [sectorCoeff_kinOp]
    simp [sectorCoeff]

theorem sectorRes_injective (x : t.space S) (h0 : sectorRes hperm K t x = 0) : x = 0 := by
  obtain ⟨h2, hm, he⟩ := sectorRes_eqn hperm K t x 0 (by rw [h0]; rfl)
  have hV : potMul V 0 hm = 0 := by
    apply Lp.ext
    filter_upwards [potMul_ae _ hm, Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N)] with y h₁ h₂
    rw [h₁, h₂]; simp
  rw [kinOp_zero, hV, smul_zero, add_zero, add_zero] at he
  exact Subtype.ext he.symm

theorem sectorRes_symmetric : (sectorRes hperm K t).IsSymmetric := by
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner]
  obtain ⟨hu2, hum, hue⟩ := sectorRes_eqn hperm K t x _ rfl
  obtain ⟨hv2, hvm, hve⟩ := sectorRes_eqn hperm K t y _ rfl
  generalize ((sectorRes hperm K t x : t.space S) : SpaceSpinL2 S N) = u at *
  generalize ((sectorRes hperm K t y : t.space S) : SpaceSpinL2 S N) = v at *
  rw [← hue, ← hve, inner_add_right, inner_add_right, inner_add_left, inner_add_left,
    inner_smul_right, inner_smul_left, kin_symm u v hu2 hv2, inner_potMul u v hum hvm,
    Complex.conj_ofReal]

end Sector

/-! ## Energies -/

/-- Scalar part of the level estimate. -/
theorem level_lower_scalar {E Kin a v b : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ Kin)
    (hv : v ≤ (1/4) * a + b) (ha : a ≤ |E| + v) (hE : Kin - v ≤ E) :
    (3/4) * Kin - 2 * b ≤ E := by
  rcases abs_cases E with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at ha <;> nlinarith

/-- A unit H² solution of `T ψ + V ψ = E ψ` has `E ≥ (3/4) ⟪ψ, T ψ⟫ - 2b`. -/
theorem KatoQuarter.level_lower (K : KatoQuarter S N V) (ψ : SpaceSpinL2 S N)
    (h2 : sectorMemH2 S ψ) (hm : MemLp (fun x => (V x : ℂ) * ψ x) 2 (fermionConfigMeasure S N))
    (hn : ‖ψ‖ = 1) (E : ℝ) (he : sectorKinOp S ψ h2 + potMul V ψ hm = (E : ℂ) • ψ) :
    (3/4) * (sectorKin S ψ ψ).re - 2 * K.b ≤ E := by
  set T := sectorKinOp S ψ h2
  set W := potMul V ψ hm
  have hW : ‖W‖ ≤ (1/4) * ‖T‖ + K.b := by
    have := K.bound ψ h2
    rw [hn, mul_one] at this
    exact this
  have hT : ‖T‖ ≤ |E| + ‖W‖ := by
    have : T = (E : ℂ) • ψ - W := by rw [← he]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hkin : (sectorKin S ψ ψ).re = (inner ℂ ψ T).re := by
    rw [sectorKin_eq_inner_kinOp S ψ ψ h2.memH1 h2]
  have hEeq : E = (inner ℂ ψ T).re + (inner ℂ ψ W).re := by
    have := congrArg (fun z => (inner ℂ ψ z).re) he
    simp only [inner_add_right, Complex.add_re, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hn] at this
    simpa using this.symm
  have hWre : -(‖W‖) ≤ (inner ℂ ψ W).re := by
    have h1 := (Complex.abs_re_le_norm (inner ℂ ψ W))
    have h2 := norm_inner_le_norm (𝕜 := ℂ) ψ W
    rw [hn, one_mul] at h2
    linarith [neg_abs_le (inner ℂ ψ W).re]
  have hK0 := (sectorKin_self_nonneg S ψ h2.memH1).2
  exact level_lower_scalar K.b_nonneg hK0 hW hT (by rw [hkin]; linarith)

end ThermalCrystals.GibbsNonvacuity

module

public import ThermalCrystals.PrescribedDensityOrbitalZone
public import ThermalCrystals.Uniqueness.FormSpace

/-!
# Finite families of orbitals and the thermal state

A finite family of scaled eigenfunctions of `h_v`, in any Bloch fibres, has a density, an energy
density, a kinetic density and a moment `∑ (1 + |ε|)³ ∫ |φ|²`. These data form a convex cone, and
its closure contains the data of the thermal state: each fibre is a limit of partial band sums,
and the zone integral of points of a closed convex set stays in the set.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open PrescribedDensity ThermalCrystals.Quotient
local notation "R" => C(Cell, ℝ)
local notation "V" => Lp ℝ 2 μcell
attribute [local instance] Measure.Subtype.measureSpace

/-- The fields and the moment bound of a finite family of scaled eigenfunctions of `h_v`. -/
def OrbitalFamily (L : Lattice) (v : V) : Set ((R × R × V) × ℝ) :=
  {p | ∃ (ι : Type) (_ : Fintype ι) (κ : ι → Fin 3 → ℝ) (ε : ι → ℝ) (φ : ι → Cell → ℂ),
    (∀ c, IsWeakEigen L v (κ c) (φ c) (ε c)) ∧ (∀ c, MemLp (φ c) ∞ μcell) ∧
    (∀ᵐ x ∂μcell, ∑ c, ‖φ c x‖ ^ 2 = p.1.1 x) ∧
    IsLaplacian L p.1.1 (orbitalLaplacianCLM v p.1) ∧
    ∑ c, (1 + |ε c|) ^ 3 * ∫ x, ‖φ c x‖ ^ 2 ∂μcell ≤ p.2}

theorem isLaplacian_congr_ae {L : Lattice} {ρ ρ' g g' : Cell → ℝ} (hρ : ρ =ᵐ[μcell] ρ')
    (hg : g =ᵐ[μcell] g') (h : IsLaplacian L ρ g) : IsLaplacian L ρ' g' := by
  refine ⟨h.1.congr hρ, h.2.1.congr hg, fun n => ?_⟩
  rw [← coeff_congr_ae (hg.mono fun x hx => congrArg _ hx),
    ← coeff_congr_ae (hρ.mono fun x hx => congrArg _ hx), h.2.2]

/-- The integral of points of a closed convex cone, componentwise. -/
private theorem cone_integral_mem {X₁ X₂ X₃ Ω : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [CompleteSpace X₃] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Set ((X₁ × X₂ × X₃) × ℝ)} (hT : Convex ℝ T)
    (hs : ∀ p ∈ T, ∀ a : ℝ, 0 ≤ a → a • p ∈ T) {f₁ : Ω → X₁} {f₂ : Ω → X₂} {f₃ : Ω → X₃}
    {G : Ω → ℝ} (i₁ : Integrable f₁ P) (i₂ : Integrable f₂ P) (i₃ : Integrable f₃ P)
    (iG : Integrable G P) (h : ∀ k, ((f₁ k, f₂ k, f₃ k), G k) ∈ closure T) {a : ℝ} (ha : 0 ≤ a) :
    ((a • ∫ k, f₁ k ∂P, a • ∫ k, f₂ k ∂P, a • ∫ k, f₃ k ∂P), a * ∫ k, G k ∂P) ∈ closure T := by
  have h := hT.closure.integral_mem isClosed_closure (.of_forall h)
    ((i₁.prodMk (i₂.prodMk i₃)).prodMk iG)
  rw [integral_pair (i₁.prodMk (i₂.prodMk i₃)) iG, integral_pair i₁ (i₂.prodMk i₃),
    integral_pair i₂ i₃] at h
  exact map_mem_closure (f := fun p : (X₁ × X₂ × X₃) × ℝ => a • p) (continuous_const_smul a) h
    fun p hp => hs p hp a ha

/-- Scalar multiples of an eigenfunction. -/
theorem isWeakEigen_smul {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ} {ε : ℝ}
    (h : IsWeakEigen L v κ φ ε) (c : ℂ) : IsWeakEigen L v κ (c • φ) ε :=
  ⟨Uniqueness.formDom_smul h.1 c, fun ψ hψ => by
    rw [Uniqueness.form_smul_left L v κ h.1.1 hψ.1, h.2 ψ hψ, Uniqueness.inner2_smul_left]
    ring⟩

namespace OrbitalFamily
variable {L : Lattice} {v : V}

theorem add {p q : (R × R × V) × ℝ} (hp : p ∈ OrbitalFamily L v) (hq : q ∈ OrbitalFamily L v) :
    p + q ∈ OrbitalFamily L v := by
  obtain ⟨ι, _, κ, ε, φ, h1, h2, h3, h4, h5⟩ := hp
  obtain ⟨ι', _, κ', ε', φ', h1', h2', h3', h4', h5'⟩ := hq
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim κ κ', Sum.elim ε ε', Sum.elim φ φ', ?_, ?_, ?_, ?_, ?_⟩
  · rintro (c | c)
    exacts [h1 c, h1' c]
  · rintro (c | c)
    exacts [h2 c, h2' c]
  · filter_upwards [h3, h3'] with x hx hx'
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) hx hx'
  · refine isLaplacian_congr_ae .rfl ?_ (isLaplacian_add h4 h4')
    rw [Prod.fst_add, map_add]
    exact (Lp.coeFn_add _ _).symm
  · rw [Fintype.sum_sum_type]
    exact add_le_add h5 h5'

theorem smul {p : (R × R × V) × ℝ} (hp : p ∈ OrbitalFamily L v) {a : ℝ} (ha : 0 ≤ a) :
    a • p ∈ OrbitalFamily L v := by
  obtain ⟨ι, _, κ, ε, φ, h1, h2, h3, h4, h5⟩ := hp
  have hs (c x) : ‖(((√a : ℝ) : ℂ) • φ c) x‖ ^ 2 = a * ‖φ c x‖ ^ 2 := by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt ha]
  have hb (c) : MemLp (((√a : ℝ) : ℂ) • φ c) ∞ μcell := (h2 c).const_mul _
  refine ⟨ι, inferInstance, κ, ε, fun c => ((√a : ℝ) : ℂ) • φ c, fun c => isWeakEigen_smul (h1 c) _,
    hb, ?_, ?_, ?_⟩
  · filter_upwards [h3] with x hx
    simp only [hs, ← Finset.mul_sum, hx]
    rfl
  · refine isLaplacian_congr_ae .rfl ?_ (isLaplacian_smul a h4)
    rw [Prod.smul_fst, map_smul]
    exact (Lp.coeFn_smul a (orbitalLaplacianCLM v p.1)).symm
  · simp only [hs, integral_const_mul, mul_left_comm _ a, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h5 ha

theorem moment {t : ℝ} (ht : 0 ≤ t) : ((0, t) : (R × R × V) × ℝ) ∈ OrbitalFamily L v := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun c => c.elim, fun c => c.elim,
    .of_forall fun x => ?_, ?_, ?_⟩
  · simp
  · refine isLaplacian_congr_ae .rfl ?_ (isLaplacian_const L 0)
    rw [map_zero]
    exact (Lp.coeFn_zero _ _ _).symm
  · simpa using ht

theorem convex : Convex ℝ (OrbitalFamily L v) :=
  fun _ hp _ hq _ _ ha hb _ => add (smul hp ha) (smul hq hb)

/-- The kinetic density of one band. -/
def bandKinetic {k : BZ} (E : Eigenbasis L v k.val) (i : ℕ) : V :=
  (1 / 2 : ℝ) • ∑ a, gradientPair (fibreGradient E i a) (fibreGradient E i a)

theorem bandKinetic_ae {k : BZ} (E : Eigenbasis L v k.val) (i : ℕ) :
    (bandKinetic E i : Cell → ℝ) =ᵐ[μcell] fun x =>
      1 / 2 * ∑ a, ‖covGrad L k.val (E.eigen i).1.1 a x‖ ^ 2 := by
  let A a := gradientPair (fibreGradient E i a) (fibreGradient E i a)
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (∑ a, A a), Lp.coeFn_fun_finsetSum Finset.univ A,
    ae_all_iff.mpr fun a => gradientPair_square_ae (fibreGradient E i a),
    ae_all_iff.mpr fun a => fibreGradient_ae E i a] with x sc su hs hf
  change ((1 / 2 : ℝ) • ∑ a, A a : V) x = _
  rw [sc]
  change (1 / 2 : ℝ) * (∑ a, A a : V) x = _
  rw [su]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun a _ => (hs a).trans (by rw [hf a]))

theorem band {k : BZ} (E : Eigenbasis L v k.val) (i : ℕ) :
    ((orbitalSquare (continuousOrbital E i), E.ε i • orbitalSquare (continuousOrbital E i),
      bandKinetic E i), (1 + |E.ε i|) ^ 3) ∈ OrbitalFamily L v := by
  let F := continuousOrbital E i
  have rep := continuousOrbital_ae (Lp.memLp v) E i
  have hr : ∀ᵐ x ∂μcell, ‖E.φ i x‖ ^ 2 = orbitalSquare F x :=
    rep.mono fun x hx => (congrArg (fun z : ℂ => ‖z‖ ^ 2) hx).symm
  have hB : MemLp (E.φ i) ∞ μcell := memLp_top_of_bound (E.memL2 i).aestronglyMeasurable ‖F‖
    (rep.mono fun x hx => hx ▸ F.norm_coe_le_norm x)
  refine ⟨Unit, inferInstance, fun _ => k.val, fun _ => E.ε i, fun _ => E.φ i, fun _ => E.eigen i,
    fun _ => hB, ?_, ?_, ?_⟩
  · simpa using hr
  · refine isLaplacian_congr_ae hr ?_
      (orbital_density_isLaplacian L (Lp.memLp v).aestronglyMeasurable (E.eigen i) hB)
    filter_upwards [orbitalLaplacianCLM_ae v (orbitalSquare F) (E.ε i • orbitalSquare F)
      (bandKinetic E i), hr, bandKinetic_ae E i] with x h hx ht
    refine Eq.trans ?_ h.symm
    change _ = 4 * (v x * orbitalSquare F x + bandKinetic E i x - E.ε i * orbitalSquare F x)
    rw [ht, ← hx]
    ring
  · have h := Uniqueness.inner2_self_re (E.memL2 i)
    rw [E.orthonormal, ite_eq_left rfl, Complex.one_re] at h
    simp [← h]

/-- The data of a thermal fibre, with any larger moment, are limits of finite families. -/
theorem fibre {k : BZ} {β μ : ℝ} (hβ : 0 < β) (E : Eigenbasis L v k.val) {G : ℝ}
    (hs : Summable fun n => fd β μ (E.ε n) * (1 + |E.ε n|) ^ 3)
    (hG : ∑' n, fd β μ (E.ε n) * (1 + |E.ε n|) ^ 3 ≤ G) :
    ((densityFibre E β μ, energyFibre E β μ, kineticFibre E β μ), G) ∈
      closure (OrbitalFamily L v) := by
  let f i := fd β μ (E.ε i)
  let r i := orbitalSquare (continuousOrbital E i)
  have sums := fibreOrbital_sums (μ := μ) hβ (Lp.memLp v) k E
  have kin := (hasSum_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    gradientDiagonal_hasSum (μ := μ) hβ E a).const_smul (1 / 2 : ℝ)
  have ht : HasSum (fun i => f i • bandKinetic E i) (kineticFibre E β μ) := by
    refine kin.congr_fun fun i => ?_
    simp only [bandKinetic, Finset.smul_sum, smul_comm (f i)]
    rfl
  have h := (sums.1.prodMk (sums.2.prodMk ht)).prodMk hs.hasSum
  have h' := Tendsto.add_const (((0, 0, 0), G - ∑' n, fd β μ (E.ε n) * (1 + |E.ε n|) ^ 3) :
    (R × R × V) × ℝ) h
  rw [Prod.mk_add_mk, add_sub_cancel, show ((0, 0, 0) : R × R × V) = 0 from rfl, add_zero] at h'
  refine mem_closure_of_tendsto h' (.of_forall fun s => add ?_ (moment (sub_nonneg.mpr hG)))
  induction s using Finset.induction_on with
  | empty => exact moment le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine add ?_ ih
    convert smul (band E i) (fd_pos β μ (E.ε i)).le using 1
    simp only [Prod.smul_mk, smul_smul, smul_eq_mul, mul_comm (E.ε i), f]

/-- The data of the thermal zone integral are limits of finite families. -/
theorem zone {β μ : ℝ} (hβ : 0 < β) (E : ∀ k : BZ, Eigenbasis L v k.val) {G : BZ → ℝ}
    (iG : Integrable G) (hG : ∀ k, (Summable fun n => fd β μ ((E k).ε n) * (1 + |(E k).ε n|) ^ 3) ∧
      ∑' n, fd β μ ((E k).ε n) * (1 + |(E k).ε n|) ^ 3 ≤ G k) :
    ((cartesianZoneField L fun k => densityFibre (E k) β μ,
      cartesianZoneField L fun k => energyFibre (E k) β μ,
      cartesianZoneField L fun k => kineticFibre (E k) β μ), L.vol⁻¹ * ∫ k, G k) ∈
      closure (OrbitalFamily L v) := by
  obtain ⟨i1, i2⟩ := integrable_fibre_fields (μ := μ) hβ (Lp.memLp v) E
  exact cone_integral_mem convex (fun _ hp _ ha => smul hp ha) i1 i2
    (integrable_kinetic_fibre (μ := μ) hβ v E) iG (fun k => fibre hβ (E k) (hG k).1 (hG k).2)
    (inv_nonneg.mpr (vol_pos L).le)

end OrbitalFamily
end ThermalCrystals.Ground

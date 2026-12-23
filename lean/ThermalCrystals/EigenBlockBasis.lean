module

public import ThermalCrystals.FiniteDiagonal
public import ThermalCrystals.GibbsPrimitiveTranslation
public import ThermalCrystals.SmoothMultiplierKinetic

/-!
# Change of the eigenbasis inside one energy level

The eigenvectors of the supercell Hamiltonian with a given energy span a finite-dimensional space.
Any orthonormal basis of this space can replace the given one. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Interacting

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- The space spanned by the eigenvectors with energy `e`. -/
def GibbsCell.blockSpace (B : GibbsCell M β l hl) (e : ℝ) : Submodule ℂ (SpaceSpinL2 S N) :=
  open Classical in Submodule.span ℂ ((B.energyBlock e).image B.ψ : Set (SpaceSpinL2 S N))

/-- The eigenvectors with energy `e` as an orthonormal basis of the space they span. -/
def GibbsCell.blockBasis (B : GibbsCell M β l hl) (e : ℝ) :
    OrthonormalBasis (B.energyBlock e) ℂ (B.blockSpace e) :=
  open Classical in OrthonormalBasis.span B.ortho (B.energyBlock e)

theorem GibbsCell.blockBasis_apply (B : GibbsCell M β l hl) (e : ℝ) (j : B.energyBlock e) :
    (B.blockBasis e j : SpaceSpinL2 S N) = B.ψ j :=
  open Classical in OrthonormalBasis.span_apply B.ortho _ j

theorem GibbsCell.mem_blockSpace (B : GibbsCell M β l hl) (e : ℝ) {j : ℕ}
    (hj : j ∈ B.energyBlock e) : B.ψ j ∈ B.blockSpace e :=
  B.blockBasis_apply e ⟨j, hj⟩ ▸ (B.blockBasis e ⟨j, hj⟩).2

/-- A vector of the space is the sum of its components along the eigenvectors. -/
theorem GibbsCell.blockSpace_expansion (B : GibbsCell M β l hl) (e : ℝ) {u : SpaceSpinL2 S N}
    (hu : u ∈ B.blockSpace e) :
    u = ∑ j ∈ B.energyBlock e, ⟪B.ψ j, u⟫_ℂ • B.ψ j := by
  classical
  refine Submodule.span_induction (p := fun u _ => u = ∑ j ∈ B.energyBlock e, ⟪B.ψ j, u⟫_ℂ • B.ψ j)
    ?_ ?_ ?_ ?_ hu
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => by rw [B.ortho.2 hj, zero_smul],
      inner_self_eq_norm_sq_to_K, B.ortho.1 i]
    simp
  · simp
  · intro v w _ _ hv hw
    conv_lhs => rw [hv, hw]
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  · intro c v _ hv
    conv_lhs => rw [hv]
    simp only [inner_smul_right, mul_smul, Finset.smul_sum]

/-- The space contains the primitive translates of its eigenvectors. -/
theorem GibbsCell.translate_mem_blockSpace (B : GibbsCell M β l hl) (e : ℝ) {t : Cell}
    (ht : l • t = 0) {j : ℕ} (hj : j ∈ B.energyBlock e) :
    spatialTranslate S t (B.ψ j) ∈ B.blockSpace e := by
  have h := B.translated_block t ht j
  rw [(B.mem_energyBlock e j).1 hj] at h
  rw [h]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (B.mem_blockSpace e hi)

/-- The eigenvectors with energy `e` form a linear space. -/
def eigenSubmodule (B : GibbsCell M β l hl) (e : ℝ) : Submodule ℂ (SpaceSpinL2 S N) where
  carrier := {u | u ∈ B.trace.space S ∧ ∃ h : sectorMemH2 S u,
    ∀ᵐ x ∂fermionConfigMeasure S N,
      sectorKinOp S u h x + (coulomb M l hl B.green x : ℂ) * u x = (e : ℂ) * u x}
  zero_mem' := by
    obtain ⟨h, eq⟩ := SmoothMultiplier.graph_of_coeff S (0 : SpaceSpinL2 S N) 0
      fun s k => by simp [sectorCoeff]
    refine ⟨Submodule.zero_mem _, h, ?_⟩
    rw [eq]
    filter_upwards [Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N)] with x hx
    rw [hx]
    simp
  add_mem' {u v} := fun ⟨mu, hu, eu⟩ ⟨mv, hv, ev⟩ => by
    obtain ⟨h, eq⟩ := SmoothMultiplier.graph_of_coeff S (u + v) (sectorKinOp S u hu + sectorKinOp S v hv)
      fun s k => by
        have add (a b : SpaceSpinL2 S N) :
            sectorCoeff S (a + b) s k = sectorCoeff S a s k + sectorCoeff S b s k :=
          inner_add_right ..
        rw [add, add, sectorCoeff_kinOp, sectorCoeff_kinOp, mul_add]
    refine ⟨Submodule.add_mem _ mu mv, h, ?_⟩
    rw [eq]
    filter_upwards [Lp.coeFn_add u v, Lp.coeFn_add (sectorKinOp S u hu) (sectorKinOp S v hv), eu, ev]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, Pi.add_apply]
    linear_combination h₃ + h₄
  smul_mem' c u := fun ⟨mu, hu, eu⟩ => by
    obtain ⟨h, eq⟩ := SmoothMultiplier.graph_of_coeff S (c • u) (c • sectorKinOp S u hu) fun s k => by
      have smul (a : SpaceSpinL2 S N) : sectorCoeff S (c • a) s k = c * sectorCoeff S a s k :=
        inner_smul_right ..
      rw [smul, smul, sectorCoeff_kinOp]
      ring
    refine ⟨Submodule.smul_mem _ c mu, h, ?_⟩
    rw [eq]
    filter_upwards [Lp.coeFn_smul c u, Lp.coeFn_smul c (sectorKinOp S u hu), eu] with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination c * h₃

private theorem blockSpace_le (B : GibbsCell M β l hl) (e : ℝ) :
    B.blockSpace e ≤ eigenSubmodule B e := by
  classical
  refine Submodule.span_le.2 fun u hu => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  refine ⟨B.member j, B.graph j, ?_⟩
  rw [← (B.mem_energyBlock e j).1 hj]
  exact B.eigen j

/-- The Gibbs state with another orthonormal basis of the space of eigenvectors with energy `e`. The
energies, the Boltzmann weights and the other eigenvectors stay the same. -/
def GibbsCell.changeBlock (B : GibbsCell M β l hl) (e : ℝ)
    (u : OrthonormalBasis (B.energyBlock e) ℂ (B.blockSpace e)) : GibbsCell M β l hl :=
  let φ (j : ℕ) : SpaceSpinL2 S N := if h : j ∈ B.energyBlock e then u ⟨j, h⟩ else B.ψ j
  have old {j : ℕ} (h : j ∉ B.energyBlock e) : φ j = B.ψ j := dite_eq_right h
  have new {j : ℕ} (h : j ∈ B.energyBlock e) : φ j = u ⟨j, h⟩ := dite_eq_left h
  have cross {i j : ℕ} (hi : i ∈ B.energyBlock e) (hj : j ∉ B.energyBlock e) :
      ⟪φ i, φ j⟫_ℂ = 0 := by
    rw [new hi, old hj, B.blockSpace_expansion e (u ⟨i, hi⟩).2, sum_inner]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [inner_smul_left, B.ortho.2 (fun h : k = j => hj (h ▸ hk)), mul_zero]
  have eigen (j : ℕ) : φ j ∈ eigenSubmodule B (B.levels.energy j) := by
    by_cases hj : j ∈ B.energyBlock e
    · rw [new hj, (B.mem_energyBlock e j).1 hj]
      exact blockSpace_le B e (u ⟨j, hj⟩).2
    · rw [old hj]
      exact ⟨B.member j, B.graph j, B.eigen j⟩
  { B with
    ψ := φ
    ortho := by
      classical
      refine orthonormal_iff_ite.2 fun i j => ?_
      by_cases hi : i ∈ B.energyBlock e <;> by_cases hj : j ∈ B.energyBlock e
      · rw [new hi, new hj, ← Submodule.coe_inner, u.inner_eq_ite]
        simp only [Subtype.mk.injEq]
      · rw [cross hi hj, ite_eq_right fun h : i = j => hj (h ▸ hi)]
      · rw [← inner_conj_symm, cross hj hi, map_zero, ite_eq_right fun h : i = j => hi (h ▸ hj)]
      · rw [old hi, old hj]
        exact orthonormal_iff_ite.1 B.ortho i j
    member := fun j => (eigen j).1
    complete := fun f hf zero => B.complete f hf fun j => by
      by_cases hj : j ∈ B.energyBlock e
      · have h := congrArg Subtype.val (u.sum_repr ⟨B.ψ j, B.mem_blockSpace e hj⟩)
        rw [Submodule.coe_sum] at h
        change _ = B.ψ j at h
        rw [← h, sum_inner]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk := zero k
        rw [new k.2] at hk
        rw [Submodule.coe_smul, inner_smul_left, hk, mul_zero]
      · exact old hj ▸ zero j
    graph := fun j => (eigen j).2.1
    eigen := fun j => (eigen j).2.2 }

theorem GibbsCell.changeBlock_of_mem (B : GibbsCell M β l hl) (e : ℝ)
    (u : OrthonormalBasis (B.energyBlock e) ℂ (B.blockSpace e)) (j : B.energyBlock e) :
    (B.changeBlock e u).ψ j = u j := dite_eq_left j.2

end ThermalCrystals.Interacting

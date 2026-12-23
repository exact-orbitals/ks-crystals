module

public import ThermalCrystals.GibbsTrialPartition
public import ThermalCrystals.Uniqueness.Inversion

/-! The eigenspaces of the supercell Hamiltonian. Each is finite-dimensional, and the sum of the
densities of an orthonormal family in it is at most that of an orthonormal basis. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Each energy level has finitely many eigenvectors in the basis. -/
theorem GibbsCell.finite_level (B : GibbsCell M β l hl) (e : ℝ) :
    Set.Finite {j | B.levels.energy j = e} := by
  apply (Uniqueness.finite_positive_level B.levels.summable (Real.exp_pos (-B.levels.β*e))).subset
  intro j hj
  change Real.exp (-B.levels.β*B.levels.energy j) = _
  rw [show B.levels.energy j=e from hj]

/-- The labels of the basis eigenvectors with energy `e`. -/
def GibbsCell.energyBlock (B : GibbsCell M β l hl) (e : ℝ) : Finset ℕ := (B.finite_level e).toFinset

@[simp] theorem GibbsCell.mem_energyBlock (B : GibbsCell M β l hl) (e : ℝ) (j : ℕ) :
    j ∈ B.energyBlock e ↔ B.levels.energy j=e := Set.Finite.mem_toFinset _

/-- An eigenvector with energy `e` is a combination of the basis eigenvectors with energy `e`. -/
theorem GibbsCell.block_expansion (B : GibbsCell M β l hl) (e : ℝ)
    (u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) (hu : u ∈ B.trace.space _)
    (hg : sectorMemH2 _ u)
    (eig : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      sectorKinOp _ u hg x + (coulomb M l hl B.green x : ℂ)*u x = (e:ℂ)*u x) :
    u = ∑ j ∈ B.energyBlock e, inner ℂ (B.ψ j) u • B.ψ j := by
  let H := (e:ℂ) • u
  have graph : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      H x = sectorKinOp _ u hg x + (coulomb M l hl B.green x:ℂ)*u x := by
    filter_upwards [Lp.coeFn_smul (e:ℂ) u,eig] with x hx he
    exact hx.trans he.symm
  have off (j) (hj : j ∉ B.energyBlock e) : inner ℂ (B.ψ j) u = 0 := by
    have h := B.trial_graph_overlap u H hg graph j
    change inner ℂ (B.ψ j) ((e:ℂ) • u) = _ at h
    rw [inner_smul_right] at h
    have hne : B.levels.energy j ≠ e := fun h => hj ((B.mem_energyBlock e j).2 h)
    have ne : (e:ℂ) ≠ (B.levels.energy j:ℂ) := by exact_mod_cast hne.symm
    by_contra hz
    exact ne (mul_right_cancel₀ hz h)
  exact (B.hasSum_sector_expansion u hu).tsum_eq.symm.trans (tsum_eq_sum fun j hj => by rw [off j hj,zero_smul])

/-- The value at `x` of a combination of the basis eigenvectors with energy `e` is its inner product
with one vector that depends only on `x`, for almost every `x`. -/
theorem GibbsCell.block_eval (B : GibbsCell M β l hl) (e : ℝ)
    (u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))
    (hu : u = ∑ j ∈ B.energyBlock e, inner ℂ (B.ψ j) u • B.ψ j) :
    ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      u x = inner ℂ (∑ j ∈ B.energyBlock e, (starRingEnd ℂ) (B.ψ j x) • B.ψ j) u := by
  let J := B.energyBlock e
  let a (j : ℕ) := inner ℂ (B.ψ j) u
  have sum := Lp.coeFn_fun_finsetSum (μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3))
    (p := 2) J (fun j => a j • B.ψ j)
  have smul : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      ∀ j : ℕ, (a j • B.ψ j) x = a j*B.ψ j x :=
    ae_all_iff.mpr fun j => Lp.coeFn_smul (a j) (B.ψ j)
  filter_upwards [sum,smul] with x hs hx
  calc
    _ = ((∑ j ∈ J, a j • B.ψ j) : SpaceSpinL2 _ _) x := congrArg (fun y : SpaceSpinL2 _ _ => y x) hu
    _ = ∑ j ∈ J, a j * B.ψ j x := by simpa only [hx] using hs
    _ = _ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun j _ => by simp [a, inner_smul_left, mul_comm]

/-- For an orthonormal family in one eigenspace, `Σᵢ |vᵢ(x)|²` is at most the same sum over the
basis eigenvectors, for almost every `x`. This is Bessel's inequality for the evaluation at `x`.
-/
theorem GibbsCell.block_density_le (B : GibbsCell M β l hl) (e : ℝ)
    (v : ℕ → SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) (hv : Orthonormal ℂ v)
    (hblock : ∀ i ∈ B.energyBlock e, v i =
      ∑ j ∈ B.energyBlock e, inner ℂ (B.ψ j) (v i) • B.ψ j) :
    ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      (∑ i ∈ B.energyBlock e, ‖v i x‖^2) ≤ ∑ j ∈ B.energyBlock e, ‖B.ψ j x‖^2 := by
  filter_upwards [(Finset.eventually_all (B.energyBlock e)).2
    fun i hi => B.block_eval e (v i) (hblock i hi)] with x value
  let J := B.energyBlock e
  let c (j) := (starRingEnd ℂ) (B.ψ j x)
  let z := ∑ j ∈ J, c j • B.ψ j
  have norm : ‖z‖^2 = ∑ j ∈ J, ‖B.ψ j x‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),B.ortho.inner_sum c c J]
    simp [c,Complex.mul_conj',← Complex.ofReal_pow]
  have le := hv.sum_inner_products_le (s:=J) z
  rw [norm] at le
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))) le
  rw [value i hi,norm_inner_symm]

end ThermalCrystals.Interacting

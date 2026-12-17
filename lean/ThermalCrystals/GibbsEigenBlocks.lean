import ThermalCrystals.GibbsTrialPartition
import ThermalCrystals.Uniqueness.Inversion

/-! # Finite energy blocks in the actual Gibbs trace -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Each degenerate energy in the physical trace has finitely many labels.
No ordering or eigenvalue-counting hypothesis is needed. -/
theorem GibbsCell.finite_level (B : GibbsCell M β l hl) (e : ℝ) :
    Set.Finite {j | B.levels.energy j = e} := by
  apply (Uniqueness.finite_positive_level B.levels.summable (Real.exp_pos (-B.levels.β*e))).subset
  intro j hj
  change Real.exp (-B.levels.β*B.levels.energy j) = _
  rw [show B.levels.energy j=e from hj]

def GibbsCell.energyBlock (B : GibbsCell M β l hl) (e : ℝ) : Finset ℕ := (B.finite_level e).toFinset

@[simp] theorem GibbsCell.mem_energyBlock (B : GibbsCell M β l hl) (e : ℝ) (j : ℕ) :
    j ∈ B.energyBlock e ↔ B.levels.energy j=e := Set.Finite.mem_toFinset _

/-- Expand any eigenvector of the physical graph in its exact degenerate
block, even when the input spectral enumeration is unordered. -/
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

/-- An orthonormal change of physical eigenvectors within a degenerate
block cannot increase its pointwise summed density. This uses a finite
evaluation vector and Bessel's inequality, so evaluations of arbitrary
ambient L² records are needed only on a common conull set. -/
theorem GibbsCell.block_density_le (B : GibbsCell M β l hl) (e : ℝ)
    (v : ℕ → SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) (hv : Orthonormal ℂ v)
    (hblock : ∀ i ∈ B.energyBlock e, v i =
      ∑ j ∈ B.energyBlock e, inner ℂ (B.ψ j) (v i) • B.ψ j) :
    ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      (∑ i ∈ B.energyBlock e, ‖v i x‖^2) ≤ ∑ j ∈ B.energyBlock e, ‖B.ψ j x‖^2 := by
  classical
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  let J := B.energyBlock e
  let a (i j : ℕ) := inner ℂ (B.ψ j) (v i)
  have rep (i : ℕ) (hi : i ∈ J) : ∀ᵐ x ∂μ, v i x = ∑ j ∈ J, a i j * B.ψ j x := by
    have sum := Lp.coeFn_fun_finsetSum J (fun j => a i j • B.ψ j)
    have smul : ∀ᵐ x ∂μ, ∀ j : ℕ, (a i j • B.ψ j) x = a i j*B.ψ j x :=
      ae_all_iff.mpr fun j => Lp.coeFn_smul (a i j) (B.ψ j)
    filter_upwards [sum,smul] with x hs hx
    calc
      _ = ((∑ j ∈ J, a i j • B.ψ j) : SpaceSpinL2 _ _) x := congrArg (fun y : SpaceSpinL2 _ _ => y x) (hblock i hi)
      _ = _ := by simpa only [hx] using hs
  have allrows : ∀ᵐ x ∂μ, ∀ i ∈ J, v i x = ∑ j ∈ J, a i j*B.ψ j x :=
    (Finset.eventually_all J).2 (fun i hi => rep i hi)
  filter_upwards [allrows] with x hx
  let c (j) := (starRingEnd ℂ) (B.ψ j x)
  let z := ∑ j ∈ J, c j • B.ψ j
  have value (i) (hi : i ∈ J) : inner ℂ z (v i) = v i x := by
    conv_lhs => rw [hblock i hi,inner_sum]
    rw [hx i hi]
    apply Finset.sum_congr rfl
    intro j hj
    rw [inner_smul_right,B.ortho.inner_left_sum c hj]
    simp [c,a]
  have norm : ‖z‖^2 = ∑ j ∈ J, ‖B.ψ j x‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),B.ortho.inner_sum c c J]
    simp [c,Complex.mul_conj',← Complex.ofReal_pow]
  have le := hv.sum_inner_products_le (s:=J) z
  rw [norm] at le
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))) le
  rw [← value i hi,← inner_conj_symm (𝕜:=ℂ) (v i) z, RCLike.norm_conj]

end ThermalCrystals.PhysicalBoundary

import ThermalCrystals.PhysicalBoundary
import ThermalCrystals.Uniqueness.Heat

/-! # A trial bound for the actual canonical partition function -/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Expand a state in the chosen closed spin sector, with convergence in
the full physical configuration Hilbert space. -/
theorem GibbsCell.hasSum_sector_expansion (B : GibbsCell M β l hl)
    (u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) (hu : u ∈ B.trace.space _) :
    HasSum (fun j => inner ℂ (B.ψ j) u • B.ψ j) u := by
  let S := Λ.supercell l hl
  let U := B.trace.space S
  have closed : IsClosed (U : Set (SpaceSpinL2 S (M.q*l^3))) := by
    dsimp only [U]
    cases B.trace with
    | full => exact fermionSpace_isClosed S _
    | fixed k => exact spinSector_isClosed S _ _
  let : CompleteSpace U := closed.completeSpace_coe
  let v (j : ℕ) : U := ⟨B.ψ j,B.member j⟩
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp B.ortho
  have span : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    apply Subtype.ext
    apply B.complete y.val y.property
    intro j
    exact (Submodule.mem_orthogonal (Submodule.span ℂ (range v)) y).mp hy (v j)
      (Submodule.subset_span (mem_range_self j))
  let e := HilbertBasis.mkOfOrthogonalEqBot orth span
  have he (j) : e j = v j := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orth span) j
  have hs := U.subtypeL.hasSum (e.hasSum_repr (⟨u,hu⟩ : U))
  simpa only [HilbertBasis.repr_apply_apply, he, map_smul, Submodule.subtypeL_apply,
    Submodule.coe_inner, v, S] using hs

private theorem kinetic_symm (S : Lattice) {N : ℕ} (u v : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) (hv : sectorMemH2 S v) :
    inner ℂ u (sectorKinOp S v hv) = inner ℂ (sectorKinOp S u hu) v := by
  rw [← sectorKin_eq_inner_kinOp S u v hu.memH1 hv, ← inner_conj_symm (𝕜 := ℂ) (sectorKinOp S u hu) v,
    ← sectorKin_eq_inner_kinOp S v u hv.memH1 hu, sectorKin_conj]

/-- Test the graph Hamiltonian against every canonical eigenvector.
Self-adjointness of the kinetic multiplier and reality of the pointwise
Coulomb potential suffice on this pair of graph-domain states. -/
theorem GibbsCell.trial_graph_overlap (B : GibbsCell M β l hl)
    (u H : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) (hu : sectorMemH2 _ u)
    (hH : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      H x = sectorKinOp _ u hu x + (coulomb M l hl B.green x : ℂ)*u x) (j : ℕ) :
    inner ℂ (B.ψ j) H = (B.levels.energy j : ℂ) * inner ℂ (B.ψ j) u := by
  let S := Λ.supercell l hl
  let μ := fermionConfigMeasure S (M.q*l^3)
  let v := B.ψ j
  let Tu := sectorKinOp S u hu
  let Tv := sectorKinOp S v (B.graph j)
  let E : ℂ := B.levels.energy j
  have hi (f g : SpaceSpinL2 S (M.q*l^3)) : Integrable (fun x => inner ℂ (f x) (g x)) μ :=
    L2.integrable_inner f g
  have dif : inner ℂ v H - inner ℂ v Tu = E * inner ℂ v u - inner ℂ Tv u := by
    simp only [L2.inner_def]
    rw [← integral_const_mul, ← integral_sub (hi v H) (hi v Tu),
      ← integral_sub ((hi v u).const_mul E) (hi Tv u)]
    apply integral_congr_ae
    filter_upwards [hH, B.eigen j] with x hx hj
    let V := coulomb M l hl B.green x
    change H x = Tu x + (V:ℂ)*u x at hx
    change Tv x + (V:ℂ)*v x = E*v x at hj
    rw [hx, show Tv x = E*v x - (V:ℂ)*v x by linear_combination hj]
    change inner ℂ (v x) (Tu x + (V:ℂ) • u x) - _ =
      E * _ - inner ℂ (E • v x - (V:ℂ) • v x) (u x)
    simp only [inner_add_right, inner_sub_left, inner_smul_right, inner_smul_left,
      E, Complex.conj_ofReal]
    ring
  rw [kinetic_symm S v u (B.graph j) hu] at dif
  exact sub_left_inj.mp dif

/-- A normalized graph trial in the actual spin sector bounds the
shifted physical partition function by its Rayleigh energy. -/
theorem GibbsCell.partition_lower_of_graph_trial (B : GibbsCell M β l hl)
    (u H : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) (hu : sectorMemH2 _ u)
    (hsector : u ∈ B.trace.space _) (hnorm : ‖u‖ = 1)
    (hH : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      H x = sectorKinOp _ u hu x + (coulomb M l hl B.green x : ℂ)*u x)
    (c : ℝ) : Real.exp (-β*(c+(inner ℂ u H).re)) ≤ canonicalPartition (B.levels.shift c) := by
  let p (j : ℕ) := ‖inner ℂ (B.ψ j) u‖^2
  let E := B.levels.energy
  have expansion := B.hasSum_sector_expansion u hsector
  have pairing (y : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) :
      HasSum (fun j => (inner ℂ (B.ψ j) u * inner ℂ y (B.ψ j)).re) (inner ℂ y u).re := by
    simpa only [innerSL_apply_apply, inner_smul_right, Complex.reCLM_apply] using
      Complex.reCLM.hasSum ((innerSL ℂ y).hasSum expansion)
  have hmass : HasSum p 1 := by
    convert pairing u using 1
    · funext j
      rw [← inner_conj_symm (𝕜 := ℂ) u (B.ψ j), mul_comm, Complex.conj_mul']
      simp [p, ← Complex.ofReal_pow]
    · rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
  have energy : HasSum (fun j => p j * E j) (inner ℂ u H).re := by
    convert pairing H using 1
    · funext j
      rw [← inner_conj_symm (𝕜 := ℂ) H (B.ψ j), B.trial_graph_overlap u H hu hH,
        map_mul, Complex.conj_ofReal, mul_left_comm, mul_comm _ (starRingEnd ℂ _), Complex.conj_mul']
      simp [E,p, ← Complex.ofReal_pow, mul_comm]
    · simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) H u)
  have hp (j) : 0 ≤ p j := sq_nonneg _
  have hle (j) : p j ≤ 1 := by
    simpa only [hmass.tsum_eq] using hmass.summable.le_tsum j (fun i _ => hp i)
  have Z : Summable (fun j => Real.exp (-β*E j)) := by simpa only [B.temperature] using B.levels.summable
  have hb (j) : p j * Real.exp (-β*E j) ≤ Real.exp (-β*E j) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (hle j)
  have hZ := Summable.of_nonneg_of_le (fun j => mul_nonneg (hp j) (Real.exp_pos _).le) hb Z
  have hmean := energy.mul_left (-β)
  have hsum : HasSum (fun j => p j*(-β*E j)) (-β*(inner ℂ u H).re) := by
    apply hmean.congr_fun
    intro j; ring
  have hh := Uniqueness.exp_weighted_le p (fun j => -β*E j) hp hmass hsum.summable hZ
  rw [hsum.tsum_eq] at hh
  rw [canonicalPartition_shift, B.temperature, add_comm c, canonicalBoltzmann_shift]
  have hz := hh.trans (hZ.tsum_le_tsum hb Z)
  simpa only [canonicalPartition, B.temperature, E] using
    mul_le_mul_of_nonneg_left hz (Real.exp_pos (-β*c)).le

end ThermalCrystals.PhysicalBoundary

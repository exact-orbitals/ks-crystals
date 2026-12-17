import ThermalCrystals.Ground.OneHoleResidualAnnularColumn

/-! # Integrable spectator action on a tested one-hole column

The perturbation is applied to the shifted free operator on each slice.
Its lift to the whole column is bounded for each fixed cell.
-/

noncomputable section

open MeasureTheory Filter

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary Transport GibbsNonvacuity
open private oneHole_ext_slices exists_oneHoleColumn_of_slices from ThermalCrystals.Ground.OneHoleFrozenForm

variable {S : Lattice} {n : ℕ}

/-- Apply one bounded operator to every level and tag spin. -/
theorem lift_slices (T : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n) :
    ∃ P : ColumnSpace S n →L[ℂ] ColumnSpace S n,
      ∀ u a σ, columnSlice (P u) a σ = T (columnSlice u a σ) := by
  have point (u : ColumnSpace S n) : ∃ v : ColumnSpace S n,
      (∀ a σ, columnSlice v a σ = T (columnSlice u a σ)) ∧ ‖v‖ ≤ ‖T‖ * ‖u‖ := by
    let f := fun a σ => T (columnSlice u a σ)
    have bound (a : ℕ) : (∑ σ : Fin 2, ‖f a σ‖ ^ 2) ≤
        ‖T‖ ^ 2 * ∑ σ : Fin 2, ‖columnSlice u a σ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (columnSlice u a σ)) 2
    have major := (hasSum_norm_sq_columnSlice u).mul_left (‖T‖ ^ 2)
    have hs : Summable fun a => ∑ σ : Fin 2, ‖f a σ‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        bound major.summable
    obtain ⟨v, hv⟩ := exists_oneHoleColumn_of_slices f hs
    refine ⟨v, hv, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rw [mul_pow]
    refine hasSum_le (fun a => ?_) (hasSum_norm_sq_columnSlice v) major
    simp only [hv]
    exact bound a
  choose P hP using point
  have hp := fun u => (hP u).1
  have hn := fun u => (hP u).2
  let L : ColumnSpace S n →ₗ[ℂ] ColumnSpace S n :=
    { toFun := P
      map_add' := fun u v => by
        apply oneHole_ext_slices
        intro a σ
        rw [hp, oneHoleSlice_add, map_add, oneHoleSlice_add, hp, hp]
      map_smul' := fun c u => by
        change P (c • u) = c • P u
        apply oneHole_ext_slices
        intro a σ
        rw [hp, oneHoleSlice_smul, map_smul, oneHoleSlice_smul, hp] }
  exact ⟨L.mkContinuous ‖T‖ hn, hp⟩

private theorem action_formula {V : ConfigPot n} (K : KatoQuarter S n V) (e : ℝ)
    (P : ColumnSpace S n →L[ℂ] ColumnSpace S n)
    (hp : ∀ u a σ, columnSlice (P u) a σ = K.pert (columnSlice u a σ))
    (u v w : ColumnSpace S n)
    (kin : ∀ a σ, ∃ h : sectorMemH2 S (columnSlice u a σ),
      sectorKinOp S (columnSlice u a σ) h = columnSlice v a σ)
    (graph : (u,w) ∈ oneHoleSpectatorColumnGraph K e) :
    w = v + P (v + (K.shift : ℂ) • u) - (e : ℂ) • u := by
  apply oneHole_ext_slices
  intro a σ
  obtain ⟨hu, eq⟩ := (mem_oneHoleSpectatorColumnGraph_iff K e u w).mp graph a σ
  have hv : columnSlice v a σ = sectorKinOp S (columnSlice u a σ) hu := (kin a σ).choose_spec.symm
  have hy : K.R0 (sectorKinOp S (columnSlice u a σ) hu +
      (K.shift : ℂ) • columnSlice u a σ) = columnSlice u a σ :=
    freeRes_kinOp S K.shift_pos _ hu
  have sub (p q : ColumnSpace S n) :
      columnSlice (p-q) a σ = columnSlice p a σ - columnSlice q a σ :=
    (oneHoleSliceCLM S n a σ).map_sub p q
  rw [eq, sub, oneHoleSlice_add, hp, oneHoleSlice_add, oneHoleSlice_smul,
    oneHoleSlice_smul, hv, K.pert_apply, potMul_congr hy _ (K.memLp _ hu)]

/-- The kinetic action and the column itself suffice on the support of the test. -/
theorem integrable_action {V : ConfigPot n} (K : KatoQuarter S n V) (e : ℝ)
    (φ : Phys → ℝ) (u v w : Phys → ColumnSpace S n)
    (hu : Integrable (fun x => φ x • u x) volume)
    (hv : Integrable (fun x => φ x • v x) volume)
    (kin : ∀ᵐ x, ∀ a σ, ∃ h : sectorMemH2 S (columnSlice (u x) a σ),
      sectorKinOp S (columnSlice (u x) a σ) h = columnSlice (v x) a σ)
    (graph : ∀ᵐ x, φ x ≠ 0 → (u x, w x) ∈ oneHoleSpectatorColumnGraph K e) :
    Integrable (fun x => φ x • w x) volume := by
  obtain ⟨P, hp⟩ := lift_slices K.pert
  have aux : Integrable (fun x => P (φ x • v x + (K.shift : ℂ) • (φ x • u x))) volume :=
    P.integrable_comp (hv.add (hu.smul (K.shift : ℂ)))
  refine ((hv.add aux).sub (hu.smul (e : ℂ))).congr ?_
  filter_upwards [kin, graph] with x hx hG
  change φ x • v x + P (φ x • v x + (K.shift : ℂ) • (φ x • u x)) -
    (e : ℂ) • (φ x • u x) = φ x • w x
  by_cases h : φ x = 0
  · simp only [h, zero_smul, smul_zero, add_zero, map_zero, sub_zero]
  · rw [action_formula K e P hp _ _ _ hx (hG h), smul_sub, smul_add,
      ← P.map_smul_of_tower, smul_add, smul_comm (φ x) (K.shift : ℂ),
      smul_comm (φ x) (e : ℂ)]

end ThermalCrystals.Ground.AnnularResidual

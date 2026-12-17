import ThermalCrystals.Ground.Contact
import ThermalCrystals.GreenLocalRepresentative

/-!
# A uniform sup bound on the physical ground densities

`GroundUniformH2 M` bounds, for every admissible ground ensemble at every large supercell size,
the `L²` norm of the physical density `u` per primitive cell and the `L²` norm of its Laplacian.
This file derives a sup bound with one constant for all of these densities.

* `density_ceiling`: there are `B ≥ 0` and `L₀` with `|u x| ≤ B` at every point `x` of the cell,
  for every admissible ground ensemble at every size `l ≥ L₀` and its density `u`.
* `density_ceiling_bounds`: the same with `0 ≤ u x ≤ B`.
* `GroundSequence.density_ceiling`: along a physical ground sequence the densities are eventually
  bounded by one constant `B ≥ 0`.

The proof of `density_ceiling` is by compactness. If no constant works, there are admissible
densities `u_j` at sizes `l_j ≥ L₀` and points `x_j` with `j < |u_j x_j|`. The uniform `H²`
bound and `h2_uniform_subseq` give a subsequence converging uniformly to a continuous `n` on
the compact cell; `n` is bounded, so the subsequence is bounded by `sup |n| + 1` from some index
on, which contradicts `j < |u_j x_j|`. No growth of the sizes is used.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-- **Density ceiling.** Under the uniform `H²` bound there are a constant `B ≥ 0` and a size
threshold `L₀` such that the physical density `u` of every admissible ground ensemble at every
size `l ≥ L₀` satisfies `|u x| ≤ B` at every point of the cell. The constant comes before the
size threshold and does not depend on the size, the ensemble or the point. -/
theorem density_ceiling {Λ : Lattice} {M : NeutralMotif Λ} (hH : GroundUniformH2 M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (u : Cell → ℝ), E.IsDensity u → ∀ x, |u x| ≤ B := by
  obtain ⟨C, L₀, hC⟩ := hH
  suffices h : ∃ B : ℝ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (u : Cell → ℝ), E.IsDensity u → ∀ x, |u x| ≤ B by
    obtain ⟨B, hB⟩ := h
    exact ⟨max B 0, le_max_right _ _, L₀, fun l hl hL E u hu x =>
      (hB l hl hL E u hu x).trans (le_max_left _ _)⟩
  by_contra hn
  simp only [not_exists, not_forall, not_le] at hn
  have pick (j : ℕ) := hn j
  choose l hl hL E u hu x hlt using pick
  -- A uniformly convergent subsequence of the densities.
  have hcont (j : ℕ) : Continuous (u j) := (hu j).1
  have hbound : ∃ C : ℝ, ∀ j, eLpNorm (u j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian Λ (u j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C :=
    ⟨C, fun j => hC _ _ (hL j) _ _ (hu j)⟩
  obtain ⟨φ, n, hφ, hn, _, hunif⟩ := h2_uniform_subseq Λ u hcont hbound
  -- The limit is bounded on the compact cell.
  obtain ⟨Bn, hBn⟩ := (isCompact_univ : IsCompact (univ : Set Cell)).bddAbove_image
    hn.abs.continuousOn
  have hBn' (y : Cell) : |n y| ≤ Bn := hBn ⟨y, mem_univ y, rfl⟩
  -- From some index on the subsequence is within `1` of the limit.
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hunif) 1 one_pos)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) (Bn + 1))
  have hkN : N ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have hkB : Bn + 1 < k := (le_max_right _ _).trans_lt hk
  have hφk : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
  have hclose : dist (n (x (φ k))) ((u ∘ φ) k (x (φ k))) < 1 := hN k hkN (x (φ k))
  rw [Function.comp_apply, Real.dist_eq] at hclose
  have htri : |u (φ k) (x (φ k))| ≤ |n (x (φ k))| + |n (x (φ k)) - u (φ k) (x (φ k))| := by
    have h := abs_sub (n (x (φ k))) (n (x (φ k)) - u (φ k) (x (φ k)))
    rwa [sub_sub_cancel] at h
  have := hlt (φ k)
  linarith [hBn' (x (φ k))]

/-- The density ceiling with the sign: `0 ≤ u x ≤ B` for the physical density `u` of every
admissible ground ensemble at every size `l ≥ L₀`. -/
theorem density_ceiling_bounds {Λ : Lattice} {M : NeutralMotif Λ} (hH : GroundUniformH2 M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (u : Cell → ℝ), E.IsDensity u → ∀ x, 0 ≤ u x ∧ u x ≤ B := by
  obtain ⟨B, hB, L₀, h⟩ := density_ceiling hH
  exact ⟨B, hB, L₀, fun l hl hL E u hu x =>
    ⟨hu.2.1 x, (le_abs_self _).trans (h l hl hL E u hu x)⟩⟩

/-- **Density ceiling along a ground sequence.** Under the uniform `H²` bound the densities of a
physical ground sequence are eventually bounded by one constant `B ≥ 0` on the whole cell. -/
theorem GroundSequence.density_ceiling {M : NeutralMotif Λ} (G : GroundSequence M)
    (hH : GroundUniformH2 M) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ x, |G.density j x| ≤ B := by
  obtain ⟨B, hB, L₀, h⟩ := ThermalCrystals.Ground.density_ceiling hH
  exact ⟨B, hB, (G.size_tendsto.eventually_ge_atTop L₀).mono fun j hj =>
    h _ _ hj (G.ensemble j) _ (G.isDensity j)⟩

end ThermalCrystals.Ground

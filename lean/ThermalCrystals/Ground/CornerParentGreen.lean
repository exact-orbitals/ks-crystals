import ThermalCrystals.Ground.CornerParentAssembly
import ThermalCrystals.Ground.CornerParentSplit

/-!
# The corner parent: node S2d.1 from a Green identity across the axes

`cornerParent_subtraction_weakPoisson_of_green` reduces node S2d.1 (the distributional equation
of `F·D_v + S` across `X = 0` and `y = 0`) to the Green identity
`∫ Δφ · (F·D_v + S) = ∫ φ · (Δ_X + Δ_y)(F·D_v + S)` for chart tests `φ`, where the right side
uses the classical Laplacians of the two Euclidean factors (defined off the axes). The pointwise
identity off the axes is `FactorizedCorner.vector_source_remainder`; the axes are null sets.

`cornerParent_dipole_eq_zero_of_green` is the parent statement with S2d.1 replaced by that
Green identity.
-/

noncomputable section
open MeasureTheory Metric Set Filter InnerProductSpace
open scoped Topology Asymptotics Laplacian ContDiff
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

variable {k : ℕ}

/-- The pairing `w ↦ w·y` is additive in `w`. -/
theorem cornerParent_dipole_sub (α u : Fin 3 → ℂ) :
    cornerParent_dipole (α - u) = cornerParent_dipole α - cornerParent_dipole u := by
  ext y
  simp only [cornerParent_dipole_apply, sub_apply, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

private theorem dipole_half (α u : Fin 3 → ℂ) (y : Space 3) :
    cornerParent_dipole ((1/2:ℂ) • α - u) y =
      (1/2:ℝ) • cornerParent_dipole α y - cornerParent_dipole u y := by
  simp only [cornerParent_dipole_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Complex.real_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem ae_fst_ne_zero : ∀ᵐ z : Chart k ∂volume, z.1 ≠ 0 := by
  rw [ae_iff]
  have : {z : Chart k | ¬ z.1 ≠ 0} = ({0} : Set (Dim (2*k+1))) ×ˢ (univ : Set (Dim 1)) := by
    ext z; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

private theorem ae_snd_ne_zero : ∀ᵐ z : Chart k ∂volume, z.2 ≠ 0 := by
  rw [ae_iff]
  have : {z : Chart k | ¬ z.2 ≠ 0} = (univ : Set (Dim (2*k+1))) ×ˢ ({0} : Set (Dim 1)) := by
    ext z; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

/-- Off the axes, `−(Δ_X + Δ_y)(F·D_v + S)/2` is the right-hand side of node S2d.1
(`FactorizedCorner.vector_source_remainder`). -/
theorem cornerParent_splitLaplacian_subtraction (Z ζ : ℝ) (α u : Fin 3 → ℂ) {z : Chart k}
    (hx : z.1 ≠ 0) (hy : z.2 ≠ 0) :
    cornerParent_splitLaplacian (cornerParent_subtraction k Z ζ α u) z =
      (-2:ℝ) • physicalSource Z ζ (cornerParent_subtraction k Z ζ α u)
        (fun z => cornerParent_forcing k Z ζ α u z - cornerParent_source k Z ζ α u z) 0 z := by
  set A := cornerParent_dipole α
  set U := cornerParent_dipole u
  have key := vector_source_remainder (n := 2*k+1+2) (by omega) Z (Z/((k:ℝ)+2)) ζ A U
    (x := z.1) (y := z.2) hx hy
  have hsub : cornerParent_dipole (α - u) = A - U := cornerParent_dipole_sub α u
  have eΦ : cornerParent_subtraction k Z ζ α u = fun w : Chart k =>
      vectorSubtraction (n := 2*k+1+2) Z (Z/((k:ℝ)+2)) ζ (A - U) U w.1 w.2 := by
    funext w; simp only [cornerParent_subtraction, hsub]; rfl
  have hc : (2*(k:ℝ)+3)⁻¹ = leading (2*k+1+2) := by
    simp only [leading]; push_cast; ring_nf
  unfold cornerParent_splitLaplacian
  rw [eΦ]
  dsimp only at key ⊢
  unfold vectorHamiltonian at key
  simp only [physicalSource, cornerParent_forcing, cornerParent_source, hsub, dipole_half,
    pole, Pi.zero_apply, add_zero, sub_apply, hc] at key ⊢
  simp only [Complex.real_smul] at key ⊢
  push_cast at key ⊢
  linear_combination (-2:ℂ) * key

/-- **Node S2d.1 from the Green identity.** If `F·D_v + S` satisfies the Green identity against
chart tests supported in `ball 0 L`, with its classical split Laplacian on the right, then it
solves node S2d.1's equation there. -/
theorem cornerParent_subtraction_weakPoisson_of_green {Z ζ L : ℝ} {α u : Fin 3 → ℂ}
    (hG : ∀ φ : Chart k → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 L →
      (∫ z in ball 0 L, AxisBootstrap.laplacian φ z • cornerParent_subtraction k Z ζ α u z) =
        ∫ z in ball 0 L, φ z • cornerParent_splitLaplacian (cornerParent_subtraction k Z ζ α u) z) :
    WeakPoissonOn (ball (0 : Chart k) L) (cornerParent_subtraction k Z ζ α u)
      (physicalSource Z ζ (cornerParent_subtraction k Z ζ α u)
        (fun z => cornerParent_forcing k Z ζ α u z - cornerParent_source k Z ζ α u z) 0) := by
  intro φ hφ hc hs
  rw [hG φ hφ hc hs, ← integral_smul]
  refine setIntegral_congr_ae measurableSet_ball ?_
  filter_upwards [ae_fst_ne_zero (k := k), ae_snd_ne_zero (k := k)] with z hx hy _
  rw [cornerParent_splitLaplacian_subtraction Z ζ α u hx hy, smul_comm]

/-- **The parent, given the Green identity.** The hypothesis `hG` is exactly the Green
identity of `F·D_v + S` across the axes (node S2d.1, proved as
`cornerParent_green_identity`). Under Theorem J, `u = 0` and `δ₀ = 0`. -/
theorem cornerParent_dipole_eq_zero_of_green
    (hG : ∀ (k : ℕ) (Z ζ L : ℝ) (α u : Fin 3 → ℂ) (φ : Chart k → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 L →
      (∫ z in ball 0 L, AxisBootstrap.laplacian φ z • cornerParent_subtraction k Z ζ α u z) =
        ∫ z in ball 0 L, φ z • cornerParent_splitLaplacian (cornerParent_subtraction k Z ζ α u) z)
    {Z ζ L : ℝ} {a ρ : Chart k → ℂ} {α u : Fin 3 → ℂ} {i : Fin 3} {δ₀ : ℝ}
    (hJ : cornerParent_theoremJ k Z ζ L a ρ α u i δ₀) :
    u = 0 ∧ δ₀ = 0 :=
  cornerParent_dipole_eq_zero_of_subtraction
    (cornerParent_subtraction_weakPoisson_of_green (hG k Z ζ L α u)) hJ

end ThermalCrystals.Ground

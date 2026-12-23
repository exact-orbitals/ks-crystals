module

public import ThermalCrystals.Ground.ColumnWithHoleForm
public import ThermalCrystals.EuclideanCalculus

/-!
# Cartesian derivatives

The partial derivatives of a function on physical space along the Cartesian axes, and the
integrability of the Coulomb energy of the spectators against a column in the form domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier Transport

/-- The partial derivative along the `i`-th Cartesian coordinate. -/
def partialDeriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : Fin 3) (F : Phys → H) (x : Phys) : H :=
  fderiv ℝ F x (axisVec i)

/-- The iterated partial derivative `∂_x^α F = ∂_{x_0}^{α 0} ∂_{x_1}^{α 1} ∂_{x_2}^{α 2} F`. -/
def iteratedPartial {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α : Fin 3 → ℕ) (F : Phys → H) : Phys → H :=
  (partialDeriv 0)^[α 0] ((partialDeriv 1)^[α 1] ((partialDeriv 2)^[α 2] F))

private theorem eqOn_iterate_partialDeriv {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (i : Fin 3) {U : Set Phys} (hU : IsOpen U) :
    ∀ (m : ℕ) {F G : Phys → H}, EqOn F G U → EqOn ((partialDeriv i)^[m] F) ((partialDeriv i)^[m] G) U
  | 0, _, _, hFG => hFG
  | m + 1, F, G, hFG => by
      have ih := eqOn_iterate_partialDeriv i hU m hFG
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro x hx
      change fderiv ℝ ((partialDeriv i)^[m] F) x (axisVec i) =
        fderiv ℝ ((partialDeriv i)^[m] G) x (axisVec i)
      have hev : (partialDeriv i)^[m] F =ᶠ[𝓝 x] (partialDeriv i)^[m] G :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, ih⟩
      rw [hev.fderiv_eq]

/-- Two functions that agree on an open neighbourhood of `c` have the same derivatives at `c`. -/
theorem iteratedPartial_eq_of_eqOn_open {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set Phys} (hU : IsOpen U) {c : Phys} (hc : c ∈ U)
    {F G : Phys → H} (hFG : EqOn F G U) (α : Fin 3 → ℕ) :
    iteratedPartial α F c = iteratedPartial α G c := by
  have h2 := eqOn_iterate_partialDeriv 2 hU (α 2) hFG
  have h1 := eqOn_iterate_partialDeriv 1 hU (α 1) h2
  have h0 := eqOn_iterate_partialDeriv 0 hU (α 0) h1
  exact h0 hc

theorem integrable_jetHoleCoulomb_of_formDomain {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {z₀ : Cell}
    {z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hdom : SpectatorFormDomain E z₀ z) :
    Integrable (fun p : ColumnIndex (spectators M l) =>
        jetHoleCoulomb M l hl E.cell.green z₀ p.2.2 * ‖z p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let n := spectators M l
  let V_nuc : ℝ := ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
    M.charge a * E.cell.green (z₀ - nucleusCell M l hl j a)
  have hsq : Integrable (fun p : ColumnIndex n => ‖z p‖ ^ 2) (columnMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)
  have hpt : ∀ p : ColumnIndex n,
      jetHoleCoulomb M l hl E.cell.green z₀ p.2.2 * ‖z p‖ ^ 2 =
        coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z₀, p.2.1), p.2.2)) *
          ‖z p‖ ^ 2 + V_nuc * ‖z p‖ ^ 2 := by
    intro p
    have ht : coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z₀, 0), p.2.2)) =
        taggedCoulomb M l hl E.cell.green z₀ p.2.2 := rfl
    have hsplit := taggedCoulomb_split M l hl E.cell.green z₀ p.2.2
    rw [coulomb_tagJoin_spin, ht, hsplit]
    unfold jetHoleCoulomb
    dsimp only [V_nuc]
    ring
  exact (Integrable.add hdom.coulomb_integrable (hsq.const_mul V_nuc)).congr
    (ae_of_all _ fun p => (hpt p).symm)

end ThermalCrystals.Ground.FieldWeightedJets

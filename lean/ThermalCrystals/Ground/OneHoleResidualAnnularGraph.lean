import ThermalCrystals.Ground.OneHoleResidualAnnularKinetic
import ThermalCrystals.Ground.OneHoleResidualAnnularColumn

/-! # The physical spectator graph before annular integration

The input mask is fixed at the physical width. The potential increment
is identified as an L² vector before using the value of its curried column.
-/

noncomputable section

open Filter MeasureTheory Metric

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GibbsNonvacuity

private theorem increment_as_column {S : Lattice} {n : ℕ} (z : Cell) (w : ℝ)
    (u : Phys → ColumnSpace S n) (x : Phys) (P W : ColumnSpace S n)
    (I : Phys → SectorConfig n → ℝ) (V : ConfigPot n) (d : ℝ)
    (hi : ∀ᵐ p ∂columnMeasure S n, (I x p.2.2 : ℂ) * u x p =
      P p + ((d : ℂ) - (V p.2.2 : ℂ)) * u x p)
    (hw : ⇑W =ᵐ[columnMeasure S n] fun p =>
      (V p.2.2 : ℂ) * oneHoleSmoothMask S n z w (u x) p) :
    let B := oneHoleSmoothMask S n z w
    curryL2 (columnMeasure S n) (fun t p => (I t p.2.2 : ℂ) * B (u t) p) x =
      B P + (d : ℂ) • B (u x) - W := by
  intro B
  let v := B P + (d : ℂ) • B (u x) - W
  let f : Phys → ColumnIndex n → ℂ := fun t p => (I t p.2.2 : ℂ) * B (u t) p
  have repr : ⇑v =ᵐ[columnMeasure S n] f x := by
    filter_upwards [Lp.coeFn_sub (B P + (d : ℂ) • B (u x)) W,
      Lp.coeFn_add (B P) ((d : ℂ) • B (u x)), Lp.coeFn_smul (d : ℂ) (B (u x)),
      oneHoleSmoothMask_coe S n z w (u x), oneHoleSmoothMask_coe S n z w P,
      hi, hw] with p hsub hadd hmul hu hp hI hW
    change (B P + (d : ℂ) • B (u x) - W) p = (I x p.2.2 : ℂ) * B (u x) p
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hmul, Pi.smul_apply, smul_eq_mul]
    dsimp only [B]
    rw [hW, hu, hp, mul_left_comm (I x p.2.2 : ℂ), hI]
    ring
  have hm : MemLp (f x) 2 (columnMeasure S n) := MemLp.ae_eq repr (Lp.memLp v)
  exact Lp.ext ((coeFn_curryL2 (f := f) (x := x) hm).trans repr.symm)

private theorem residual_increment_scalar (i v a e d N : ℝ) (u p : ℂ)
    (hi : i = a + e + N - v) (ha : (a : ℂ) * u = p + ((d - e : ℝ) : ℂ) * u) :
    (i : ℂ) * u = p + (((d + N : ℝ) : ℂ) - (v : ℂ)) * u := by
  rw [hi]
  push_cast at ha ⊢
  linear_combination ha

section

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

private theorem residual_frozen_rep (g : GreenLocalRepresentative S E.cell.green) (z : Cell) :
    ∀ᵐ p ∂columnMeasure S n,
      holeCoulomb M l hl g.value z p.2.2 = holeCoulomb M l hl E.cell.green z p.2.2 := by
  filter_upwards [E.ae_oneHoleRegularPotential_eq_holeCoulomb g z 0] with p hp
  rw [E.oneHoleRegularPotential_eq_nuclearPart, oneHole_greenProjection_zero, add_zero] at hp
  have frozen : holeCoulomb M l hl g.value z p.2.2 -
        oneHoleNuclearPart M l hl g z 0 - E.groundEnergy =
      holeCoulomb M l hl E.cell.green z p.2.2 -
        oneHoleNuclearPart M l hl g z 0 - E.groundEnergy := hp
  linarith only [frozen]

private theorem residual_increment_regular (g : GreenLocalRepresentative S E.cell.green)
    (c x : Phys) {Z : ℝ} (hZ : Z = twoHoleSiteCharge M l hl (cellPoint S c)) :
    let z := cellPoint S c
    ∀ᵐ p ∂columnMeasure S n,
      oneHoleResidualIncrement E g c x p.2.2 =
        E.oneHoleRegularPotential g z Z x p.2.2 + E.groundEnergy +
          oneHoleNuclearPart M l hl g z 0 - holeCoulomb M l hl E.cell.green z p.2.2 := by
  intro z
  filter_upwards [residual_frozen_rep E g z] with p hp
  have hy : cellPoint S (c + x) = z + greenProjection S x := oneHole_greenProjection_add S c x
  unfold oneHoleResidualIncrement
  dsimp only [z] at hy hp ⊢
  rw [hy, hp, hZ, E.oneHoleRegularPotential_eq_nuclearPart]
  unfold holeCoulomb
  ring

private theorem ae_residual_increment_action (g : GreenLocalRepresentative S E.cell.green)
    (c : Phys) {Z : ℝ} (hZ : Z = twoHoleSiteCharge M l hl (cellPoint S c)) :
    let z := cellPoint S c
    ∀ᵐ x : Phys, x ∈ ball 0 (greenInjectivityRadius S) → x ≠ 0 →
      ∀ᵐ p ∂columnMeasure S n,
        (oneHoleResidualIncrement E g c x p.2.2 : ℂ) * E.chartColumn c x p =
          E.potentialColumn (cellPoint S (c + x)) p +
            (((Z / ‖x‖ + oneHoleNuclearPart M l hl g z 0 : ℝ) : ℂ) -
              (holeCoulomb M l hl E.cell.green z p.2.2 : ℂ)) * E.chartColumn c x p := by
  intro z
  filter_upwards [ae_chart_of_ae_cellMeasure (E.ae_oneHoleRegularPotential_column g) c,
    ae_chart_of_ae_cellMeasure E.ae_column_coe c,
    ae_chart_of_ae_cellMeasure E.ae_potentialColumn_coe c] with x phys raw pot hx nx
  filter_upwards [phys, raw, pot, residual_increment_regular E g c x hZ] with p hv hf hp hi
  change (oneHoleResidualIncrement E g c x p.2.2 : ℂ) * E.column (greenProjection S (c + x)) p =
    E.potentialColumn (greenProjection S (c + x)) p +
      (((Z / ‖x‖ + oneHoleNuclearPart M l hl g z 0 : ℝ) : ℂ) -
        (holeCoulomb M l hl E.cell.green z p.2.2 : ℂ)) * E.column (greenProjection S (c + x)) p
  rw [hf, hp]
  exact residual_increment_scalar _ _ _ _ _ _ _ _ hi
    (hv z Z x (oneHole_greenProjection_add S c x) hx nx)

/-- The pre-integration graph row on the punctured physical chart, with the exact
smooth mask, increment and commutator used in the gauged residual. -/
theorem ae_oneHoleResidual_physical_graph (g : GreenLocalRepresentative S E.cell.green)
    (c : Phys) {ρ_c Z : ℝ} (hc : OneHoleCentre M c ρ_c Z) (δ : ℝ)
    (K : KatoQuarter S n (holeCoulomb M l hl E.cell.green (cellPoint S c))) :
    let z := cellPoint S c
    let B := oneHoleSmoothMask S n z (δ / (l : ℝ))
    let N₀ := oneHoleNuclearPart M l hl g z 0
    ∀ᵐ x : Phys, x ∈ ball 0 (greenInjectivityRadius S) → x ≠ 0 →
      (B (E.chartColumn c x),
        B (E.stressColumn (cellPoint S (c + x))) +
          ((Z / ‖x‖ + N₀ : ℝ) : ℂ) • B (E.chartColumn c x) -
          oneHoleResidualIncrementColumn E g c δ x -
          oneHoleResidualCommutatorColumn E c δ x) ∈
        oneHoleSpectatorColumnGraph K E.groundEnergy := by
  intro z B N₀
  have hZ : Z = twoHoleSiteCharge M l hl (cellPoint S c) :=
    hc.charge_eq.trans (centreCharge_eq_siteCharge M l hl c)
  filter_upwards [ae_oneHoleResidual_masked_kinetic E c δ,
    ae_residual_increment_action E g c hZ] with x kin inc hx nx
  let y := cellPoint S (c + x)
  let u := B (E.chartColumn c x)
  let v := B (E.restKinColumn y) - oneHoleResidualCommutatorColumn E c δ x
  have action : ∀ a σ, ∃ h₂ : sectorMemH2 S (columnSlice u a σ),
      sectorKinOp S (columnSlice u a σ) h₂ = columnSlice v a σ := by
    intro a σ
    obtain ⟨h₂, he⟩ := kin a σ
    refine ⟨h₂, he.trans ?_⟩
    exact ((oneHoleSliceCLM S n a σ).map_sub (B (E.restKinColumn y))
      (oneHoleResidualCommutatorColumn E c δ x)).symm
  obtain ⟨W, hw, _, graph⟩ := oneHoleResidual_graph_of_kinetic K E.groundEnergy u v action
  have hi : oneHoleResidualIncrementColumn E g c δ x =
      B (E.potentialColumn y) + ((Z / ‖x‖ + N₀ : ℝ) : ℂ) • u - W :=
    increment_as_column z (δ / (l : ℝ)) (E.chartColumn c) x (E.potentialColumn y) W
      (oneHoleResidualIncrement E g c) (holeCoulomb M l hl E.cell.green z)
      (Z / ‖x‖ + N₀) (inc hx nx) hw
  have stress : E.stressColumn y = E.restKinColumn y + E.potentialColumn y -
      (E.groundEnergy : ℂ) • E.chartColumn c x := rfl
  have eq : B (E.stressColumn y) + ((Z / ‖x‖ + N₀ : ℝ) : ℂ) • u -
      oneHoleResidualIncrementColumn E g c δ x - oneHoleResidualCommutatorColumn E c δ x =
      v + W - (E.groundEnergy : ℂ) • u := by
    rw [hi, stress, map_sub, map_add, map_smul]
    dsimp only [u, v]
    abel
  change (u, B (E.stressColumn y) + ((Z / ‖x‖ + N₀ : ℝ) : ℂ) • u -
    oneHoleResidualIncrementColumn E g c δ x - oneHoleResidualCommutatorColumn E c δ x) ∈
      oneHoleSpectatorColumnGraph K E.groundEnergy
  rw [eq]
  exact graph

end

end ThermalCrystals.Ground

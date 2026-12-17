import ThermalCrystals.Ground.ShortTaylorField

/-! Joint limits of the physical pair coefficients in the degree-lowering rows. -/
noncomputable section
set_option autoImplicit false
open Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
open private select_pair_coeffs from ThermalCrystals.Ground.ShortTaylorField

/-- One further subsequence for all nonconstant coefficients through the requested degree.
One additional derivative controls the change from the value at zero. -/
theorem wide_pair_field (boundOrder : ℕ) (green : T.TestGreen) {φ : ℕ → ℕ} (mono : StrictMono φ)
    {L : ℝ} (hL : 0 < L) (cut : L < ‖R-c‖ / 2) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
    ∃ (G : (j : ℕ) → (Fin j → Fin 3) → Phys → ℂ) (C : ℝ),
      0 ≤ C ∧ (∀ j ι, Continuous (G j ι)) ∧
      (∀ j ι y, ‖G j ι y - G j ι 0‖ ≤ C * ‖y‖) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ boundOrder → ∀ (ι : Fin j → Fin 3) (y : Phys), ‖y‖ ≤ L →
        Tendsto (fun n =>
          (pairCoeff (S(φ (χ n)).lift (green (φ (χ n))).value) (R-c) y j ι : ℂ))
          atTop (𝓝 (G j ι y))) := by
  obtain ⟨C,nn,bound⟩ := T.lower_pair_bounds boundOrder green mono cut
  obtain ⟨m,large⟩ := eventually_atTop.mp bound
  let I := Σ j : ↥(Finset.Icc 1 boundOrder), (Fin j.val → Fin 3)
  let P : ℕ → Phys → I → ℝ := fun n y i =>
    pairCoeff (S(φ (n+m)).lift (green (φ (n+m))).value) (R-c) y i.1.val i.2
  have estimates (n : ℕ) (y : Phys) (hy : ‖y‖ ≤ L) (i : I) :
      |P n y i| ≤ C ∧ ∀ z : Phys, ‖z‖ ≤ L → |P n y i - P n z i| ≤ C * ‖y - z‖ := by
    obtain ⟨h1,hq⟩ := Finset.mem_Icc.mp i.1.property
    exact large (n+m) (Nat.le_add_left m n) i.1.val h1 hq i.2 y hy
  obtain ⟨ν,hν,H,cont,step,lim⟩ := select_pair_coeffs hL nn P
    (fun n y hy i => (estimates n y hy i).1)
    (fun n y z hy hz i => (estimates n y hy i).2 z hz)
  let G : (j : ℕ) → (Fin j → Fin 3) → Phys → ℂ := fun j ι =>
    if hj : j ∈ Finset.Icc 1 boundOrder then H ⟨⟨j,hj⟩,ι⟩ else fun _ => 0
  refine ⟨fun n => ν n + m,fun _ _ h => Nat.add_lt_add_right (hν h) m,G,C,nn,?_,?_,?_⟩
  · intro j ι
    unfold G
    split
    · exact cont _
    · exact continuous_const
  · intro j ι y
    unfold G
    split
    · exact step _ y
    · simpa using mul_nonneg nn (norm_nonneg y)
  · intro j h1 hq ι y hy
    have hj : j ∈ Finset.Icc 1 boundOrder := Finset.mem_Icc.mpr ⟨h1,hq⟩
    simp only [G, dite_eq_left hj]
    exact lim ⟨⟨j,hj⟩,ι⟩ y hy

end ThermalCrystals.Ground.CFinalGDRetained

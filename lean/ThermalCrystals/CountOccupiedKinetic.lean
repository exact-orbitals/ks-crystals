module

public import ThermalCrystals.CountAcceptedTrial
public import ThermalCrystals.CountInverseWidths
public import ThermalCrystals.LocalWindowKineticBound
public import ThermalCrystals.CountRotatedKinetic

/-! # Kinetic energy of the new inside orbitals -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Finset
namespace ThermalCrystals.Crowding
open Interacting CanonicalOccupations

/-- The mean over the outcomes of `∑_k ∫ |∂_j φ_k|²`, summed over the occupied orbitals, at the
inside list `b`. -/
def GibbsIntegratedWindowTrial.occupiedEnergy {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
    {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
    {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
    {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}
    (tr : GibbsIntegratedWindowTrial B G e O E u U a y C) (b : E) (j : Fin 3) : ℝ :=
  let S := Λ.supercell l hl
  let alloc := bumpModeCount (max 1 (64*U^2)) (fun i => (a b i)^(-(6/5):ℝ))
  let p := Classical.choose tr
  let F := Classical.choose (Classical.choose_spec tr)
  moment (fun I => p ⟨alloc,I⟩ b.val) (fun I => ∑ k, occupied I k *
    ∫ θ, (windowAxis S (F alloc k b.val) j θ)^2 ∂cellMeasure S)

/-- **Kinetic energy of the new inside orbitals.** For every accepted inside list with at most
`r/ℓ` electrons it is at most a constant times `ℓ⁻²` in each coordinate direction. The constant
depends only on the orbital `u`. -/
theorem integrated_chart_occupied_cost {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
    {B : GibbsCell M β l hl} {G : Cell → ℝ} {L : Cell → Phys} {z : Phys} {R W r ℓ C : ℝ}
    {n m : ℕ} (e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)) {u : Phys → ℝ} {U : ℝ}
    (hu : UnitBump u) (lh : 0<ℓ) (scale : ℓ≤r) (fit : R≤greenInjectivityRadius (Λ.supercell l hl))
    (cap : ((n+2:ℕ):ℝ) ≤ r/ℓ) :
    let S := Λ.supercell l hl
    let E := directInsideLists S L z R W r ℓ (n+2)
    let y := fun (b : E) (i : Fin (n+2)) => L (b.val i).1
    let a := fun (b : E) i => clippedRadius z R W r (y b i)
    ∀ tr : GibbsIntegratedWindowTrial B G e (closedBall z R) E u U a y C,
    ∀ (b : E) (j : Fin 3),
    let A := max 1 (64*U^2)
    let J := ∫ t, (fderiv ℝ u t (EuclideanSpace.single j 1))^2
    tr.occupiedEnergy b j ≤
      (J+(Real.pi/2)^2)*(5*(A+1)^(2/3:ℝ)*(2:ℝ)^(5/3:ℝ)*(2/ℓ)^2) := by
  intro S E y a tr b j A J
  let allocN := bumpModeCount A (fun i => (a b i)^(-(6/5):ℝ))
  have signed := (Classical.choose_spec (Classical.choose_spec tr)).2.2.2.2.1 b
  have pos i : 0<a b i := (half_pos lh).trans_le (b.property.2.1 i)
  have fit' i : a b i ≤ greenInjectivityRadius S := by
    have near : a b i ≤ (R-‖y b i-z‖)/2 := min_le_left _ _
    linarith [pos i,norm_nonneg (y b i-z)]
  have sumBudget := (RadialCountCutoff.inverse_width_costs (a b) lh scale b.property.2.1 cap b.property.2.2).1
  let w := fun i => (a b i)^(-(6/5):ℝ)
  have wp i : 0<w i := Real.rpow_pos_of_pos (pos i) _
  obtain ⟨low,_,raw⟩ := bump_mode_allocation A (show 1≤A from le_max_left _ _) w wp
  have reweight i : (w i)^(5/3:ℝ)=((a b i)^2)⁻¹ := by
    dsimp only [w]
    rw [←Real.rpow_mul (pos i).le,show (-(6/5):ℝ)*(5/3) = -2 by norm_num,
      Real.rpow_neg (pos i).le,Real.rpow_two]
  simp_rw [reweight] at raw
  have raised := Real.rpow_le_rpow (sum_nonneg fun i _ => (wp i).le) sumBudget (by norm_num : 0 ≤ (5/3:ℝ))
  rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (by positivity) _),←Real.rpow_mul (by positivity : 0≤2/ℓ),
    show (6/5:ℝ)*(5/3) = 2 by norm_num,Real.rpow_two] at raised
  have alloc : (∑ i, (1+(boxModeSide (allocN i):ℝ)^2)/(a b i)^2) ≤
      5*(A+1)^(2/3:ℝ)*(2:ℝ)^(5/3:ℝ)*(2/ℓ)^2 := by
    simp only [div_eq_mul_inv]
    exact raw.trans ((mul_le_mul_of_nonneg_left raised (by positivity)).trans_eq (by ring_nf))
  exact (signed.rotation.window_kinetic allocN S hu (a b) pos (y b) j).trans
    (window_energy_from_allocation hu S (a b) (y b) allocN pos fit' low alloc j)

end ThermalCrystals.Crowding

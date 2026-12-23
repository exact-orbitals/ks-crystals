module

public import ThermalCrystals.Ground.OneHoleEvenMomentMultiplier
public import ThermalCrystals.Ground.OneHoleOccupiedNuclearBound
public import ThermalCrystals.Ground.OneHoleOccupiedFieldEvenMoment

/-! The nuclear Hardy bound for one electron absorbs the truncated nuclear attraction in the
occupied fourth-moment localization identity. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace ThermalCrystals.Ground

open Interacting SmoothMultiplier OneHoleOccupiedField SpectatorSymbol

private theorem evenMomentMultiplier_zero_shell (pwr : ℕ) {S : Lattice} {n : ℕ}
    {χ : Cell → ℝ} {Y : (Fin n → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (i : Fin n) (σ : ℝ)
    {O : Set Phys} (hO : IsOpen O) (hzero : ∀ x ∈ O, χ (greenProjection S x) = 0)
    (q : SectorConfig n) {y : Phys} (hy : y ∈ O) (hq : greenProjection S y = (q i).1) :
    evenMomentMultiplier pwr hχ hY i σ q = 0 ∧ ∀ j, (evenMomentMultiplierFirst pwr hχ hY i σ).d i j q = 0 := by
  have hc : χ (q i).1 = 0 := by rw [← hq]; exact hzero y hy
  have hder : fderiv ℝ (fun x => χ (greenProjection S x)) y = 0 := by
    have heq : (fun x => χ (greenProjection S x)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hO.mem_nhds hy] with x hx
      exact hzero x hx
    rw [heq.fderiv_eq, fderiv_const_apply]
  refine ⟨?_, fun j => ?_⟩
  · change evenMomentSymbol pwr χ Y i σ (fun k => (q k).1) = 0
    simp only [evenMomentSymbol_eq_product, evenFieldSymbol, hc, zero_mul]
  · obtain ⟨a, ha⟩ := (projectAll_isOpenQuotientMap S n).surjective (fun k => (q k).1)
    have ha' (k : Fin n) : greenProjection S (a k) = (q k).1 := congrFun ha k
    let x := Function.update a i y
    have hx : ∀ k, greenProjection S (x k) = (q k).1 := by
      intro k
      by_cases hk : k = i
      · subst k
        simpa [x] using hq
      · simpa [x, Function.update_of_ne hk] using ha' k
    rw [evenMomentMultiplier_first_eq_index pwr hχ hY i i j σ q x hx]
    have hxi : x i = y := Function.update_self i y a
    simp only [hxi, hc, hder, zero_apply, ite_true, zero_mul, zero_div, add_zero]

/-- A cutoff in one electron supported inside the outer shell allows absorption of the nuclear Hardy
term in the occupied localization identity with the full configuration gradient on the right. -/
theorem evenMoment_occupied_ims_bounds_tagPole (pwr : ℕ) {Λ : Lattice} (M : NeutralMotif Λ)
    (R t : ℝ) (hR : 0 ≤ R) (ht : 0 < t) :
    ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl) (k : ℕ) (_hk : E.weight k ≠ 0)
      (z : Phys) (i : Fin (M.q*l^3)) (σ : ℝ)
      (χ : Cell → ℝ) (Y : (Fin (M.q*l^3) → Cell) → ℝ)
      (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection (Λ.supercell l hl) x)))
      (hY : ContDiff ℝ 1 (lift (Λ.supercell l hl) Y)) (ε : ℝ), 0 < ε →
      (∀ θ ∉ torusBall (Λ.supercell l hl) z t, χ θ = 0) →
      (∃ O : Set Phys, IsOpen O ∧
        (∀ y : Phys, t ≤ ‖y-z‖ → ‖y-z‖ ≤ t+ε → y ∈ O) ∧
        (∀ y ∈ O, χ (greenProjection (Λ.supercell l hl) y) = 0)) →
      let S := Λ.supercell l hl;
      let μ := fermionConfigMeasure S (M.q*l^3);
      let g := evenMomentMultiplier pwr hχ hY i σ;
      let D := evenMomentMultiplierFirst pwr hχ hY i σ;
      let w := mult S g (E.cell.ψ k);
      let P := fun x => nuclearTruncField M l hl R (x i).1 * ‖w x‖ ^ 2;
      let T := ∑ j, ‖hardySectorGradient S w i j‖ ^ 2;
      Integrable P μ ∧
        ((formPair S (coulomb M l hl E.cell.green) w w).re - E.groundEnergy * ‖w‖ ^ 2 -
          (1/2 : ℝ) * T) + (∫ x, P x ∂μ) + (1/4 : ℝ) * T ≤
          (1/2 : ℝ) * ∑ j, ∑ d, ‖mult S (D.d j d) (E.cell.ψ k)‖ ^ 2 + C * ‖w‖ ^ 2 := by
  obtain ⟨C, hC, H⟩ := occupied_ims_bounds_tagPole M R t hR ht
  refine ⟨C, hC, ?_⟩
  intro l hl E k hk z i σ χ Y hχ hY ε hε hout hshell
  obtain ⟨O, hO, hs, hz⟩ := hshell
  refine H l hl E k hk z i (evenMomentMultiplierFirst pwr hχ hY i σ) ε hε (fun x hx => ?_) ?_
  · change evenMomentSymbol pwr χ Y i σ (fun k => (x k).1) = 0
    simp only [evenMomentSymbol_eq_product, evenFieldSymbol, hout (x i).1 hx, zero_mul]
  · intro x y hy hyt hyε
    exact evenMomentMultiplier_zero_shell pwr hχ hY i σ hO hz x (hs y hyt hyε) hy

end ThermalCrystals.Ground

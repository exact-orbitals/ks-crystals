module

public import ThermalCrystals.Ground.TwoHoleGreenAverage

/-! # The two-orbital conducting-Ewald shift at the exterior -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open Interacting

variable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
local notation "S" => Λ.supercell l hl

/-- The charge at a reduced centre, including zero at an interstitial centre. -/
def twoHoleSiteCharge (c : Cell) : ℝ :=
  letI := M.fintypeSite
  ∑ j : Fin 3 → Fin l, ∑ s : M.Site, if nucleusCell M l hl j s = c then M.charge s else 0

theorem twoHoleSiteCharge_nonneg (c : Cell) : 0 ≤ twoHoleSiteCharge M l hl c := by
  let := M.fintypeSite
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ => by split <;> positivity [M.charge_pos s]

/-- Increment in one tag's interactions with the spectators and the nuclei after replacing
its point charge by a radial profile. The selected pair is accounted for separately. -/
def twoHoleSmearTagIncrement {n : ℕ} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (ρ : Phys → ℝ) (X : Cell) (q : Fin n → Cell × Fin 2) : ℝ :=
  letI := M.fintypeSite
  (∑ i, (smearPotential S G ρ ((q i).1-X) - g.value ((q i).1-X))) -
    ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
      (smearPotential S G ρ (X-nucleusCell M l hl j s) - g.value (X-nucleusCell M l hl j s))

theorem exterior_shift {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (g : GreenLocalRepresentative S G)
    {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) {z : Cell} (hd : TorusDistGe S r z) :
    smearPotential S G ρ z - g.value z = pointShortMass ρ / (S).vol := by
  have h := (twoHole_pointSplitRep hG g).2 _ _ hρ z (hd.ne_zero hρ.radius_pos)
  rw [greenPeriodize_pointShort_eq_zero hρ hd, add_zero] at h
  linarith

/-- One inserted orbital sees the `N−2` spectators and all `N` units of nuclear charge.
The only remaining positive term is the bare-pole compensation at its own centre. -/
theorem twoHoleSmearTagIncrement_le {n : ℕ} (hN : M.q*l^3 = n+2)
    {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (g : GreenLocalRepresentative S G)
    {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (hr : r < greenInjectivityRadius S)
    (c : Cell) {x : Phys} (hx : x ∈ ball 0 (greenInjectivityRadius S)) (q : Fin n → Cell × Fin 2)
    (he : ∀ i, TorusDistGe S r ((q i).1-(c+greenProjection S x)))
    (hclear : ∀ j s, nucleusCell M l hl j s ≠ c →
      TorusDistGe S r ((c+greenProjection S x)-nucleusCell M l hl j s)) :
    twoHoleSmearTagIncrement M l hl g ρ (c+greenProjection S x) q ≤
      twoHoleSiteCharge M l hl c * twoHolePoleCorrection g x - 2*(pointShortMass ρ/(S).vol) := by
  classical
  let := M.fintypeSite
  let X := c + greenProjection S x
  let a := pointShortMass ρ/(S).vol
  let D (j : Fin 3 → Fin l) (s : M.Site) := smearPotential S G ρ (X-nucleusCell M l hl j s) -
    g.value (X-nucleusCell M l hl j s)
  let own (j : Fin 3 → Fin l) (s : M.Site) := if nucleusCell M l hl j s = c then M.charge s else 0
  have each (j : Fin 3 → Fin l) (s : M.Site) :
      M.charge s * a - own j s * twoHolePoleCorrection g x ≤ M.charge s * D j s := by
    by_cases hs : nucleusCell M l hl j s = c
    · have h := twoHole_own_attraction_le hG g hρ hr hx (M.charge_pos s).le
      have eqx : X-nucleusCell M l hl j s = greenProjection S x := by rw [hs]; dsimp [X]; abel
      have eh : (S).lift g.value x = g.value (greenProjection S x) := rfl
      dsimp only [D, own]
      rw [eqx, twoHolePoleCorrection, eh]
      simp only [hs,ite_true]
      dsimp only [a]
      linarith
    · have h := exterior_shift l hl hG g hρ (hclear j s hs)
      change _ ≤ M.charge s * (smearPotential S G ρ (X - nucleusCell M l hl j s) -
        g.value (X - nucleusCell M l hl j s))
      rw [h]
      simp [own,hs,a]
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3 → Fin l))) (fun j _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset M.Site)) (fun s _ => each j s))
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at sum
  have hcharge := nuclear_charge_total M l
  rw [hN] at hcharge
  change (∑ j, ∑ s, M.charge s)*a - twoHoleSiteCharge M l hl c * twoHolePoleCorrection g x ≤ _ at sum
  rw [hcharge] at sum
  have elect (i : Fin n) := exterior_shift l hl hG g hρ (he i)
  simp only [twoHoleSmearTagIncrement, elect, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change (n:ℝ)*a - (∑ j, ∑ s, M.charge s * D j s) ≤ _
  change (n:ℝ)*a - (∑ j, ∑ s, M.charge s * D j s) ≤ twoHoleSiteCharge M l hl c * twoHolePoleCorrection g x - 2*a
  push_cast at sum
  linarith

/-- Full smeared held energy. Each one-tag term includes all other nuclei and spectators.
The two-orbital interaction appears once and carries the convolution of the two smear profiles. -/
def twoHoleAveragedCoulomb {n : ℕ} (hN : M.q*l^3 = n+2) {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (ρ σ : Phys → ℝ) (X Y : Cell) (q : Fin n → Cell × Fin 2) : ℝ :=
  twoHoleCoulombPotential M l hl hN g.value X Y q +
    twoHoleSmearTagIncrement M l hl g ρ X q + twoHoleSmearTagIncrement M l hl g σ Y q +
    (smearPotential S G (bumpPairProfile ρ σ) (Y-X) - g.value (Y-X))

/-- The two-insertion conducting-Ewald comparison. The one-body shifts contribute
`−2(m₁+m₂)` and the mutually interacting pair contributes `m₁+m₂` once. -/
theorem GroundCell.twoHoleAveragedCoulomb_le (E : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3 = n+2)
    (g : GreenLocalRepresentative S E.cell.green) {r s : ℝ} {ρ σ : Phys → ℝ}
    (hρ : GreenSmear r ρ) (hσ : GreenSmear s σ)
    (hr : r < greenInjectivityRadius S) (hs : s < greenInjectivityRadius S)
    (c R : Cell) {x y : Phys} (hx : x ∈ ball 0 (greenInjectivityRadius S)) (hy : y ∈ ball 0 (greenInjectivityRadius S))
    (q : Fin n → Cell × Fin 2)
    (he₁ : ∀ i, TorusDistGe S r ((q i).1-(c+greenProjection S x)))
    (he₂ : ∀ i, TorusDistGe S s ((q i).1-(R+greenProjection S y)))
    (hn₁ : ∀ j t, nucleusCell M l hl j t ≠ c → TorusDistGe S r ((c+greenProjection S x)-nucleusCell M l hl j t))
    (hn₂ : ∀ j t, nucleusCell M l hl j t ≠ R → TorusDistGe S s ((R+greenProjection S y)-nucleusCell M l hl j t))
    (hp : TorusDistGe S (r+s) ((R+greenProjection S y)-(c+greenProjection S x))) :
    twoHoleAveragedCoulomb M l hl hN g ρ σ (c+greenProjection S x) (R+greenProjection S y) q ≤
      E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y q +
      E.groundEnergy - (2*Real.pi/(3*(S).vol)) * ((∫ v, ρ v*‖v‖^2) + (∫ v, σ v*‖v‖^2)) := by
  have h₁ := twoHoleSmearTagIncrement_le M l hl hN E.cell.green_eq g hρ hr c hx q he₁ hn₁
  have h₂ := twoHoleSmearTagIncrement_le M l hl hN E.cell.green_eq g hσ hs R hy q he₂ hn₂
  have pair := exterior_shift l hl E.cell.green_eq g (greenSmear_convolution_data hρ hσ) hp
  rw [pointShortMass_pair hρ hσ] at pair
  rw [twoHoleAveragedCoulomb, pair, twoHoleRegularPotential]
  change _ ≤ twoHoleCoulombPotential M l hl hN g.value (c+greenProjection S x) (R+greenProjection S y) q +
    _ + _ - _ + _ - _
  simp only [twoHole_pointShortMass_moment hρ, twoHole_pointShortMass_moment hσ] at h₁ h₂ ⊢
  ring_nf at h₁ h₂ ⊢
  linarith

end ThermalCrystals.Ground

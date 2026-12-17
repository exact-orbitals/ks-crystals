import ThermalCrystals.Ground.NormingTaylorField

/-! # Local radial reproduction for the restored one-tag potential -/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

section
variable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1≤l)
local notation "S" => Λ.supercell l hl

/-- On the source-free collar the smeared representative equals the regular tag potential up
to the constant `(n − q l³) · pointShortMass η / vol` of the removed charges. -/
theorem normingRegularTag_eq_regular {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hρ : ρ<greenInjectivityRadius S)
    {n : ℕ} (X : Cell) (q : SectorConfig n) (x : Phys) (hx : ‖x‖<greenInjectivityRadius S)
    (he : ∀ i, TorusDistGe S ρ ((q i).1-(X+greenProjection S x)))
    (hn : ∀ j t, nucleusCell M l hl j t≠X → TorusDistGe S ρ ((X+greenProjection S x)-nucleusCell M l hl j t)) :
    normingRegularTag M l hl G η X (fun i => (q i).1) x =
      twoHoleTaggedPotential M l hl g.value q (X+greenProjection S x) +
        twoHoleSiteCharge M l hl X*twoHolePoleCorrection g x +
          ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ))*(pointShortMass η.profile/(S).vol) := by
  let := M.fintypeSite
  have e := exact_tag_increment M l hl hG g hη hρ X x (mem_ball_zero_iff.mpr hx) q he hn
  simp only [twoHoleSmearTagIncrement,Finset.sum_sub_distrib,mul_sub] at e
  dsimp only [normingRegularTag,twoHoleTaggedPotential]
  linarith only [e]

/-- Averaging the smeared representative against a compact radial profile at an interior
position reproduces it up to the constant `(n − q l³) · pointShortMass κ / vol`. Thus any
positive-order tag derivative reproduces exactly. -/
theorem normingRegularTag_radial {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hρ : ρ<greenInjectivityRadius S)
    {n : ℕ} (X : Cell) (q : SectorConfig n)
    {r : ℝ} {κ : Phys → ℝ} (hκ : GreenSmear r κ) (hs : r≤ρ) {a : ℝ} (hi : a≤greenInjectivityRadius S)
    (clearE : ∀ x : Phys, ‖x‖<a → ∀ i, TorusDistGe S ρ ((q i).1-(X+greenProjection S x)))
    (clearN : ∀ x : Phys, ‖x‖<a → ∀ j t, nucleusCell M l hl j t≠X →
      TorusDistGe S ρ ((X+greenProjection S x)-nucleusCell M l hl j t))
    (x : Phys) (hx : ‖x‖+r<a) :
    let P := normingRegularTag M l hl G η X (fun i => (q i).1)
    ∫ t, P (x+t) ∂twoHoleRadialLaw κ =
      P x+((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ))*(pointShortMass κ/(S).vol) := by
  intro P
  let W := twoHoleTaggedPotential M l hl g.value q
  let Z := twoHoleSiteCharge M l hl X
  let A := fun z => W (X+greenProjection S z)+Z*twoHolePoleCorrection g z
  let m := ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ))*(pointShortMass η.profile/(S).vol)
  have px (z) (hz : ‖z‖<a) : P z=A z+m :=
    normingRegularTag_eq_regular M l hl hG g η hη hρ X q z (hz.trans_le hi)
      (clearE z hz) (clearN z hz)
  have hxa : ‖x‖<a := by linarith only [hx,hκ.radius_pos]
  have mean := regular_tag_mean M l hl g hG hκ X x q (hs.trans_lt hρ) (hx.le.trans hi)
    (fun i z hz => hs.trans (clearE x hxa i z hz)) (fun j t neq z hz => hs.trans (clearN x hxa j t neq z hz))
  have add (t : Phys) : (X+greenProjection S x)+greenProjection S t=X+greenProjection S (x+t) := by
    rw [greenProjection_add,add_assoc]
  dsimp only at mean
  simp only [add] at mean
  change Integrable (fun t => A (x+t)) (twoHoleRadialLaw κ) ∧ _ at mean
  have eq : (fun t => P (x+t)) =ᵐ[twoHoleRadialLaw κ] fun t => A (x+t)+m := by
    apply (ae_withDensity_iff hκ.smooth.continuous.measurable.ennreal_ofReal).mpr
    filter_upwards with t nz
    have positive : κ t ≠ 0 := fun h => nz (by rw [h]; simp)
    have inb := mem_ball_zero_iff.mp (hκ.support_ball positive)
    exact px _ ((norm_add_le ..).trans_lt (by linarith only [inb,hx]))
  let := twoHoleRadialLaw_probability hκ
  rw [integral_congr_ae eq,integral_add mean.1 (integrable_const _),integral_const,probReal_univ,
    one_smul,px x hxa]
  change (∫ t, A (x+t) ∂twoHoleRadialLaw κ)+m=A x+m+_
  have mEq : (∫ t, A (x+t) ∂twoHoleRadialLaw κ) =
      A x+((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ))*(pointShortMass κ/(S).vol) := mean.2
  linarith only [mEq]

end
end ThermalCrystals.Ground

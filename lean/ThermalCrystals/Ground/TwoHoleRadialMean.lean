import ThermalCrystals.Ground.TwoHoleFormLower

/-! # Physical radial means of the two-hole regular potential -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private greenBareCoulomb_locallyIntegrable from ThermalCrystals.GreenSmearing
open private exterior_shift from ThermalCrystals.Ground.TwoHoleEwaldShift
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

/-- Physical probability measure of a radial smear. -/
def twoHoleRadialLaw (ρ : Phys → ℝ) : Measure Phys := volume.withDensity (fun t => ENNReal.ofReal (ρ t))

private theorem radial_integrable {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (F : Phys → ℝ) :
    Integrable F (twoHoleRadialLaw ρ) ↔ Integrable (fun t => ρ t*F t) volume := by
  rw [twoHoleRadialLaw, integrable_withDensity_iff hρ.smooth.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hρ.nonneg _), mul_comm]

theorem integral_twoHoleRadialLaw {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (F : Phys → ℝ) :
    (∫ t, F t ∂twoHoleRadialLaw ρ) = ∫ t, ρ t*F t := by
  rw [twoHoleRadialLaw, integral_withDensity_eq_integral_toReal_smul hρ.smooth.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hρ.nonneg _), smul_eq_mul]

theorem twoHoleRadialLaw_probability {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) :
    IsProbabilityMeasure (twoHoleRadialLaw ρ) := by
  constructor
  rw [twoHoleRadialLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ.integrable (ae_of_all _ hρ.nonneg), hρ.mass_one, ENNReal.ofReal_one]

private theorem radial_reflect {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (F : Phys → ℝ)
    (hi : Integrable F (twoHoleRadialLaw ρ)) :
    Integrable (fun t => F (-t)) (twoHoleRadialLaw ρ) ∧
    (∫ t, F (-t) ∂twoHoleRadialLaw ρ) = ∫ t, F t ∂twoHoleRadialLaw ρ := by
  have he (t : Phys) : ρ (-t) = ρ t := hρ.radial _ _ (norm_neg _)
  let K (t : Phys) := ρ t*F t
  have ik : Integrable K volume := (radial_integrable hρ F).1 hi
  have neg (t : Phys) : K (-t) = ρ t*F (-t) := by simp only [K,he]
  refine ⟨(radial_integrable hρ _).2 (ik.comp_neg.congr (ae_of_all _ neg)), ?_⟩
  rw [integral_twoHoleRadialLaw hρ, integral_twoHoleRadialLaw hρ]
  simpa only [neg,K] using (integral_neg_eq_self K volume)

private theorem green_mean_minus {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (hG : IsPeriodicGreen S G) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (θ : Cell) :
    Integrable (fun t => g.value (θ-greenProjection S t)) (twoHoleRadialLaw ρ) ∧
    (∫ t, g.value (θ-greenProjection S t) ∂twoHoleRadialLaw ρ) = smearPotential S G ρ θ := by
  have h := smearPotential_eq_phys_integral (S := S) (hG.1.congr g.ae_eq.symm) hρ θ
  exact ⟨(radial_integrable hρ _).2 h.1,
    (integral_twoHoleRadialLaw hρ _).trans (h.2.symm.trans (smearPotential_congr_ae S g.ae_eq ρ θ))⟩

private theorem green_mean_plus {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (hG : IsPeriodicGreen S G) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (θ : Cell) :
    Integrable (fun t => g.value (θ+greenProjection S t)) (twoHoleRadialLaw ρ) ∧
    (∫ t, g.value (θ+greenProjection S t) ∂twoHoleRadialLaw ρ) = smearPotential S G ρ θ := by
  obtain ⟨hi, id⟩ := green_mean_minus g hG hρ θ
  obtain ⟨hi',id'⟩ := radial_reflect hρ _ hi
  simpa only [greenProjection, greenLift_neg, sub_neg_eq_add] using And.intro hi' (id'.trans id)

private theorem pole_correction_mean {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (x : Phys) (hfit : ‖x‖+r ≤ greenInjectivityRadius S) :
    Integrable (fun t => twoHolePoleCorrection g (x+t)) (twoHoleRadialLaw ρ) ∧
    (∫ t, twoHolePoleCorrection g (x+t) ∂twoHoleRadialLaw ρ) =
      (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] ρ) x := by
  have hb : Integrable (fun t => greenBareCoulomb (x-t)) (twoHoleRadialLaw ρ) :=
    (radial_integrable hρ _).2 (hρ.hasCompactSupport'.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      hρ.smooth.continuous greenBareCoulomb_locallyIntegrable x)
  have back := radial_reflect hρ _ hb
  simp only [sub_neg_eq_add] at back
  have eq : (fun t => greenBareCoulomb (x+t)) =ᵐ[twoHoleRadialLaw ρ] fun t => twoHolePoleCorrection g (x+t) := by
    apply (ae_withDensity_iff hρ.smooth.continuous.measurable.ennreal_ofReal).mpr
    have hne : ∀ᵐ t : Phys ∂volume, t ≠ -x := compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [hne] with t ht hpos
    have hsup : ρ t ≠ 0 := fun h => hpos (by simp [h])
    have hrt := mem_ball_zero_iff.mp (hρ.support_ball hsup)
    have inball := mem_ball_zero_iff.mpr (lt_of_le_of_lt (norm_add_le x t) (by linarith : ‖x‖+‖t‖ < greenInjectivityRadius S))
    exact (twoHolePoleCorrection_offSite g inball (by intro h; apply ht; calc t = (-x)+(x+t) := by abel
                                                               _ = -x := by rw [h, add_zero])).symm
  refine ⟨back.1.congr eq, ?_⟩
  rw [← integral_congr_ae eq, back.2, integral_twoHoleRadialLaw hρ]
  rw [convolution_symm (ContinuousLinearMap.mul ℝ ℝ) (by ext; simp) (f := greenBareCoulomb) (f' := ρ)]
  rfl

/-- The exact one-tag Ewald increment leaves only the compensated, physical bare convolution
at its own site. Every exterior spectator and every other nucleus contributes the same mean,
so the remainder is the background constant `(n − q l³) · pointShortMass ρ / vol`. -/
theorem exact_tag_increment {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {n : ℕ} {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (hr : r < greenInjectivityRadius (Λ.supercell l hl)) (c : Cell) (x : Phys)
    (hx : x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl))) (q : SectorConfig n)
    (he : ∀ i, TorusDistGe (Λ.supercell l hl) r ((q i).1-(c+greenProjection (Λ.supercell l hl) x)))
    (hn : ∀ j t, nucleusCell M l hl j t ≠ c → TorusDistGe (Λ.supercell l hl) r ((c+greenProjection
      (Λ.supercell l hl) x)-nucleusCell M l hl j t)) :
    let S := Λ.supercell l hl
    let k := (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] ρ) x
    twoHoleSmearTagIncrement M l hl g ρ (c+greenProjection S x) q =
      twoHoleSiteCharge M l hl c * (twoHolePoleCorrection g x-k) +
        ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ))*(pointShortMass ρ/(S).vol) := by
  classical
  let := M.fintypeSite
  let S := Λ.supercell l hl
  let X := c+greenProjection S x
  let k := (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] ρ) x
  let m := pointShortMass ρ/(S).vol
  let D (j : Fin 3 → Fin l) (t : M.Site) :=
    smearPotential S G ρ (X-nucleusCell M l hl j t)-g.value (X-nucleusCell M l hl j t)
  let own (j : Fin 3 → Fin l) (t : M.Site) := if nucleusCell M l hl j t = c then M.charge t else 0
  have each (j : Fin 3 → Fin l) (t : M.Site) :
      M.charge t * D j t = M.charge t*m - own j t*(twoHolePoleCorrection g x-k) := by
    by_cases h : nucleusCell M l hl j t = c
    · have eq : X-nucleusCell M l hl j t=greenProjection S x := by dsimp [X]; rw [h]; abel
      dsimp only [D,own]
      rw [eq, twoHole_smearPotential_own hG g hρ hr hx]
      simp only [h, ↓reduceIte]
      change _ = _ - M.charge t * (g.value (greenProjection S x)-twoHoleOwnRegular g x-k)
      dsimp only [k,m]
      ring
    · have out := exterior_shift l hl hG g hρ (hn j t h)
      dsimp only [D, own]
      rw [out]
      simp only [h, ↓reduceIte, zero_mul, sub_zero]
      rfl
  have sum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3 → Fin l))) rfl
    (fun j _ => Finset.sum_congr (s₁ := (Finset.univ : Finset M.Site)) rfl (fun t _ => each j t))
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at sum
  have ht := nuclear_charge_total M l
  change (∑ j, ∑ t, M.charge t * D j t) = (∑ j, ∑ t, M.charge t)*m -
    twoHoleSiteCharge M l hl c * (twoHolePoleCorrection g x-k) at sum
  rw [ht] at sum
  have ee (i : Fin n) : smearPotential S G ρ ((q i).1-X)-g.value ((q i).1-X)=m :=
    exterior_shift l hl hG g hρ (he i)
  change (∑ i, (smearPotential S G ρ ((q i).1-X)-g.value ((q i).1-X))) - (∑ j, ∑ t, M.charge t*D j t)
    = twoHoleSiteCharge M l hl c*(twoHolePoleCorrection g x-k)+((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ))*m
  simp only [ee, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum]
  ring

private theorem tag_mean {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {n : ℕ}
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (X : Cell) (q : SectorConfig n) :
    let S := Λ.supercell l hl
    let W := twoHoleTaggedPotential M l hl g.value q
    Integrable (fun t => W (X+greenProjection S t)) (twoHoleRadialLaw ρ) ∧
    (∫ t, W (X+greenProjection S t) ∂twoHoleRadialLaw ρ) = W X + twoHoleSmearTagIncrement M l hl g ρ X q := by
  let := M.fintypeSite
  let S := Λ.supercell l hl
  let μ := twoHoleRadialLaw ρ
  let e (i : Fin n) (t : Phys) := g.value ((q i).1-(X+greenProjection S t))
  let nu (j : Fin 3 → Fin l) (a : M.Site) (t : Phys) := M.charge a*g.value ((X+greenProjection S t)-nucleusCell M l hl j a)
  have el (i : Fin n) : e i = fun t => g.value (((q i).1-X)-greenProjection S t) := by funext t; unfold e; congr 1; abel
  have nucl (j : Fin 3 → Fin l) (a : M.Site) : nu j a = fun t => M.charge a*g.value ((X-nucleusCell M l hl j a)+greenProjection S t) := by
    funext t
    dsimp only [nu]
    congr 2
    abel
  have ie (i : Fin n) : Integrable (e i) μ := (el i) ▸ (green_mean_minus g hG hρ _).1
  have inu (j : Fin 3 → Fin l) (a : M.Site) : Integrable (nu j a) μ :=
    (nucl j a) ▸ (green_mean_plus g hG hρ _).1.const_mul _
  have Ie (i : Fin n) : (∫ t, e i t ∂μ) = smearPotential S G ρ ((q i).1-X) := by
    rw [el]
    exact (green_mean_minus g hG hρ _).2
  have In (j : Fin 3 → Fin l) (a : M.Site) : (∫ t, nu j a t ∂μ) =
      M.charge a * smearPotential S G ρ (X-nucleusCell M l hl j a) := by
    rw [nucl, integral_const_mul, (green_mean_plus g hG hρ _).2]
  have ies := integrable_finsetSum Finset.univ (fun i _ => ie i)
  have ins := integrable_finsetSum Finset.univ (fun j _ => integrable_finsetSum Finset.univ (fun a _ => inu j a))
  refine ⟨ies.sub ins, ?_⟩
  change (∫ t, (∑ i, e i t) - ∑ j, ∑ a, nu j a t ∂μ) = _
  rw [integral_sub ies ins, integral_finsetSum _ (fun i _ => ie i),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun a _ => inu j a))]
  simp only [integral_finsetSum _ (fun a _ => inu _ a), Ie, In, twoHoleTaggedPotential,
    twoHoleSmearTagIncrement, mul_sub, Finset.sum_sub_distrib]
  ring

open private frozen_decompose from ThermalCrystals.Ground.TwoHoleCoulombAverage

/-- Radial mean of the regular tag potential, for any spectator count. -/
theorem regular_tag_mean {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {n : ℕ} {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (c : Cell) (x : Phys) (q : SectorConfig n) (hr : r < greenInjectivityRadius (Λ.supercell l hl))
    (hfit : ‖x‖+r ≤ greenInjectivityRadius (Λ.supercell l hl))
    (he : ∀ i, TorusDistGe (Λ.supercell l hl) r ((q i).1-(c+greenProjection (Λ.supercell l hl) x)))
    (hn : ∀ j t, nucleusCell M l hl j t ≠ c → TorusDistGe (Λ.supercell l hl) r ((c+greenProjection
      (Λ.supercell l hl) x)-nucleusCell M l hl j t)) :
    let S := Λ.supercell l hl
    let X := c+greenProjection S x
    let W := twoHoleTaggedPotential M l hl g.value q
    let Z := twoHoleSiteCharge M l hl c
    Integrable (fun u => W (X+greenProjection S u)+Z*twoHolePoleCorrection g (x+u)) (twoHoleRadialLaw ρ) ∧
    (∫ u, W (X+greenProjection S u)+Z*twoHolePoleCorrection g (x+u) ∂twoHoleRadialLaw ρ) =
      W X+Z*twoHolePoleCorrection g x+((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ))*(pointShortMass ρ/(S).vol) := by
  let S := Λ.supercell l hl
  let Z := twoHoleSiteCharge M l hl c
  let X := c+greenProjection S x
  have hx : x ∈ ball 0 (greenInjectivityRadius S) := mem_ball_zero_iff.mpr (by linarith [hρ.radius_pos])
  obtain ⟨it,et⟩ := tag_mean M l hl g hG hρ X q
  obtain ⟨ip,ep⟩ := pole_correction_mean g hρ x hfit
  have e := exact_tag_increment M l hl hG g hρ hr c x hx q he hn
  dsimp only at e ⊢
  refine ⟨it.add (ip.const_mul Z), ?_⟩
  rw [integral_add it (ip.const_mul Z), integral_const_mul, et, ep, e]
  ring

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

private theorem regular_shift_left {n : ℕ} (hN : M.q*l^3=n+2)
    (g : GreenLocalRepresentative S E.cell.green) (c R : Cell) (x y u : Phys) (q : SectorConfig n) :
    let X := c+greenProjection S x
    let Y := R+greenProjection S y
    let Z := twoHoleSiteCharge M l hl c
    let V (a b : Phys) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b q
    let W := twoHoleTaggedPotential M l hl g.value q
    V (x+u) y = ((V x y - g.value (Y-X)-W X-Z*twoHolePoleCorrection g x)+g.value ((Y-X)-greenProjection S u))+
      (W (X+greenProjection S u)+Z*twoHolePoleCorrection g (x+u)) := by
  let X := c+greenProjection S x
  let Y := R+greenProjection S y
  let Z := twoHoleSiteCharge M l hl c
  let W := twoHoleTaggedPotential M l hl g.value q
  let V (a b : Phys) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b q
  let A := V x y - g.value (Y-X) - W X - Z*twoHolePoleCorrection g x
  let P (u : Phys) := g.value ((Y-X) - greenProjection S u)
  let U (u : Phys) := W (X+greenProjection S u)+Z*twoHolePoleCorrection g (x+u)
  have hloc (u : Phys) : c+greenProjection S (x+u) = X+greenProjection S u := by
    rw [greenProjection_add]
    dsimp only [X]
    abel
  change V (x+u) y = (A + P u) + U u
  dsimp only [V,A,P,U, twoHoleRegularPotential]
  change twoHoleFrozenCoulomb M l hl hN g.value (c+greenProjection S (x+u)) Y q + _ + _ - _ = _
  rw [hloc, frozen_decompose M l hl hN g.value X Y q (X+greenProjection S u) Y]
  rw [show Y - (X+greenProjection S u) = (Y-X) - greenProjection S u by abel]
  simp only [show toCell (toCoord S x) = greenProjection S x from rfl,
    show toCell (toCoord S y) = greenProjection S y from rfl]
  dsimp only [W,Z,X,Y]
  ring

private theorem regular_shift_right {n : ℕ} (hN : M.q*l^3=n+2)
    (g : GreenLocalRepresentative S E.cell.green) (c R : Cell) (x y u : Phys) (q : SectorConfig n) :
    let X := c+greenProjection S x
    let Y := R+greenProjection S y
    let Z := twoHoleSiteCharge M l hl R
    let V (a b : Phys) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b q
    let W := twoHoleTaggedPotential M l hl g.value q
    V x (y+u) = ((V x y - g.value (Y-X)-W Y-Z*twoHolePoleCorrection g y)+g.value ((Y-X)+greenProjection S u))+
      (W (Y+greenProjection S u)+Z*twoHolePoleCorrection g (y+u)) := by
  let X := c+greenProjection S x
  let Y := R+greenProjection S y
  let Z := twoHoleSiteCharge M l hl R
  let W := twoHoleTaggedPotential M l hl g.value q
  let V (a b : Phys) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b q
  let A := V x y - g.value (Y-X) - W Y - Z*twoHolePoleCorrection g y
  let P (u : Phys) := g.value ((Y-X) + greenProjection S u)
  let U (u : Phys) := W (Y+greenProjection S u)+Z*twoHolePoleCorrection g (y+u)
  have hloc (u : Phys) : R+greenProjection S (y+u) = Y+greenProjection S u := by
    rw [greenProjection_add]
    dsimp only [Y]
    abel
  change V x (y+u) = (A + P u) + U u
  dsimp only [V,A,P,U, twoHoleRegularPotential]
  change twoHoleFrozenCoulomb M l hl hN g.value X (R+greenProjection S (y+u)) q + _ + _ - _ = _
  rw [hloc, frozen_decompose M l hl hN g.value X Y q X (Y+greenProjection S u)]
  rw [show (Y+greenProjection S u) - X = (Y-X) + greenProjection S u by abel]
  simp only [show toCell (toCoord S x) = greenProjection S x from rfl,
    show toCell (toCoord S y) = greenProjection S y from rfl]
  dsimp only [W,Z,X,Y]
  ring

/-- Exact physical radial mean of the frozen potential in the left tag displacement,
with both nuclear poles regularized. The remaining mean shift is one unit of background. -/
theorem twoHoleRegularPotential_radial_left {n : ℕ} (hN : M.q*l^3=n+2)
    (g : GreenLocalRepresentative S E.cell.green) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (c R : Cell) (x y : Phys) (q : SectorConfig n)
    (hfit : ‖x‖+r < greenInjectivityRadius S)
    (he : ∀ i, TorusDistGe S r ((q i).1-(c+greenProjection S x)))
    (hn : ∀ j t, nucleusCell M l hl j t ≠ c → TorusDistGe S r ((c+greenProjection S x)-nucleusCell M l hl j t))
    (hp : TorusDistGe S r ((R+greenProjection S y)-(c+greenProjection S x))) :
    let V (a b : Phys) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c)
      (twoHoleSiteCharge M l hl R) a b q
    Integrable (fun u => V (x+u) y) (twoHoleRadialLaw ρ) ∧
    (∫ u, V (x+u) y ∂twoHoleRadialLaw ρ) = V x y - pointShortMass ρ/(S).vol := by
  let μ := twoHoleRadialLaw ρ
  let : IsProbabilityMeasure μ := twoHoleRadialLaw_probability hρ
  let X := c+greenProjection S x
  let Y := R+greenProjection S y
  let Z := twoHoleSiteCharge M l hl c
  let W := twoHoleTaggedPotential M l hl g.value q
  let V (a b : Phys) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b q
  let A := V x y - g.value (Y-X) - W X - Z*twoHolePoleCorrection g x
  let P (u : Phys) := g.value ((Y-X) - greenProjection S u)
  let U (u : Phys) := W (X+greenProjection S u)+Z*twoHolePoleCorrection g (x+u)
  have hr : r < greenInjectivityRadius S := by
    linarith [norm_nonneg x]
  obtain ⟨it,et⟩ := regular_tag_mean M l hl g E.cell.green_eq hρ c x q hr hfit.le he hn
  have two : ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ)) = -2 := by rw [hN]; push_cast; ring
  rw [two, neg_mul, ← sub_eq_add_neg] at et
  obtain ⟨ip,ep⟩ := green_mean_minus g E.cell.green_eq hρ (Y-X)
  have ce := exterior_shift l hl E.cell.green_eq g hρ hp
  have eq (u : Phys) : V (x+u) y = (A + P u) + U u := E.regular_shift_left hN g c R x y u q
  have ca : Integrable (fun _ : Phys => A) μ := integrable_const _
  change Integrable P μ at ip
  change Integrable U μ at it
  change (∫ u, P u ∂μ) = _ at ep
  change (∫ u, U u ∂μ) = W X+Z*twoHolePoleCorrection g x-2*(pointShortMass ρ/(S).vol) at et
  change Integrable (fun u => V (x+u) y) μ ∧ (∫ u, V (x+u) y ∂μ) = _
  simp only [eq]
  refine ⟨(ca.add ip).add it, ?_⟩
  have cap : Integrable (fun u => A+P u) μ := ca.add ip
  rw [integral_add cap it, integral_add ca ip, integral_const, probReal_univ, one_smul, et, ep]
  dsimp only [A]
  change smearPotential S E.cell.green ρ (Y-X) - g.value (Y-X) = _ at ce
  change _ = V x y - _
  linarith

/-- Exact physical radial mean of the frozen potential in the right tag displacement,
with both nuclear poles regularized. The remaining mean shift is one unit of background. -/
theorem twoHoleRegularPotential_radial_right {n : ℕ} (hN : M.q*l^3=n+2)
    (g : GreenLocalRepresentative S E.cell.green) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    (c R : Cell) (x y : Phys) (q : SectorConfig n)
    (hfit : ‖y‖+r < greenInjectivityRadius S)
    (he : ∀ i, TorusDistGe S r ((q i).1-(R+greenProjection S y)))
    (hn : ∀ j t, nucleusCell M l hl j t ≠ R → TorusDistGe S r ((R+greenProjection S y)-nucleusCell M l hl j t))
    (hp : TorusDistGe S r ((R+greenProjection S y)-(c+greenProjection S x))) :
    let V (a b : Phys) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c)
      (twoHoleSiteCharge M l hl R) a b q
    Integrable (fun u => V x (y+u)) (twoHoleRadialLaw ρ) ∧
    (∫ u, V x (y+u) ∂twoHoleRadialLaw ρ) = V x y - pointShortMass ρ/(S).vol := by
  let μ := twoHoleRadialLaw ρ
  let : IsProbabilityMeasure μ := twoHoleRadialLaw_probability hρ
  let X := c+greenProjection S x
  let Y := R+greenProjection S y
  let Z := twoHoleSiteCharge M l hl R
  let W := twoHoleTaggedPotential M l hl g.value q
  let V (a b : Phys) := E.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) a b q
  let A := V x y - g.value (Y-X) - W Y - Z*twoHolePoleCorrection g y
  let P (u : Phys) := g.value ((Y-X) + greenProjection S u)
  let U (u : Phys) := W (Y+greenProjection S u)+Z*twoHolePoleCorrection g (y+u)
  have hr : r < greenInjectivityRadius S := by
    linarith [norm_nonneg y]
  obtain ⟨it,et⟩ := regular_tag_mean M l hl g E.cell.green_eq hρ R y q hr hfit.le he hn
  have two : ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ)) = -2 := by rw [hN]; push_cast; ring
  rw [two, neg_mul, ← sub_eq_add_neg] at et
  obtain ⟨ip,ep⟩ := green_mean_plus g E.cell.green_eq hρ (Y-X)
  have ce := exterior_shift l hl E.cell.green_eq g hρ hp
  have eq (u : Phys) : V x (y+u) = (A + P u) + U u := E.regular_shift_right hN g c R x y u q
  have ca : Integrable (fun _ : Phys => A) μ := integrable_const _
  change Integrable P μ at ip
  change Integrable U μ at it
  change (∫ u, P u ∂μ) = _ at ep
  change (∫ u, U u ∂μ) = W Y+Z*twoHolePoleCorrection g y-2*(pointShortMass ρ/(S).vol) at et
  change Integrable (fun u => V x (y+u)) μ ∧ (∫ u, V x (y+u) ∂μ) = _
  simp only [eq]
  refine ⟨(ca.add ip).add it, ?_⟩
  have cap : Integrable (fun u => A+P u) μ := ca.add ip
  rw [integral_add cap it, integral_add ca ip, integral_const, probReal_univ, one_smul, et, ep]
  dsimp only [A]
  change smearPotential S E.cell.green ρ (Y-X) - g.value (Y-X) = _ at ce
  change _ = V x y - _
  linarith


end GroundCell
end ThermalCrystals.Ground

import ThermalCrystals.Ground.TwoHoleFormMean
import ThermalCrystals.Ground.TwoHoleRadialHarnack

/-! # Positive radial reproduction on a common two-hole physical chart -/

noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private radial_integrable radial_reflect from ThermalCrystals.Ground.TwoHoleRadialMean
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
open private packet_pair_clearance from ThermalCrystals.Ground.TwoHoleFormLower
open private torusDist_of_notMem_packet from ThermalCrystals.Ground.TwoHoleExteriorEnergy

private theorem radial_continuous_integrable {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) {F : Phys → ℝ}
    (hF : Continuous F) : Integrable F (twoHoleRadialLaw ρ) := (radial_integrable hρ _).2
  ((hρ.smooth.continuous.mul hF).integrable_of_hasCompactSupport hρ.hasCompactSupport'.mul_right)

private theorem mean_norm_sq_add {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (x : Phys) :
    Integrable (fun t => ‖x+t‖^2) (twoHoleRadialLaw ρ) ∧
    (∫ t, ‖x+t‖^2 ∂twoHoleRadialLaw ρ) = ‖x‖^2+∫ t, ρ t*‖t‖^2 := by
  let μ := twoHoleRadialLaw ρ
  let : IsProbabilityMeasure μ := twoHoleRadialLaw_probability hρ
  have hi : Integrable (fun t : Phys => inner ℝ x t) μ :=
    radial_continuous_integrable hρ (continuous_const.inner continuous_id)
  have iz : (∫ t : Phys, inner ℝ x t ∂μ) = 0 := by
    have eq := (radial_reflect hρ _ hi).2
    simp only [inner_neg_right, integral_neg] at eq
    linarith
  have it : Integrable (fun t : Phys => ‖t‖^2) μ := radial_continuous_integrable hρ (continuous_norm.pow 2)
  have iA : Integrable (fun t : Phys => ‖x‖^2+2*(inner ℝ x t)) μ := (integrable_const _).add (hi.const_mul 2)
  refine ⟨radial_continuous_integrable hρ ((continuous_const.add continuous_id).norm.pow 2), ?_⟩
  change (∫ t, ‖x+t‖^2 ∂μ) = _
  simp only [norm_add_sq_real]
  rw [integral_add iA it, integral_add (integrable_const _) (hi.const_mul 2), integral_const_mul, iz,
    integral_const, probReal_univ, one_smul, mul_zero, add_zero,integral_twoHoleRadialLaw hρ]

private theorem corrected_mean {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (S : Lattice) (x : Phys)
    {F : Phys → ℝ} (K m q : ℝ) (hi : Integrable F (twoHoleRadialLaw ρ))
    (h : (∫ t, F t ∂twoHoleRadialLaw ρ) = q-(pointShortMass ρ/S.vol)*m) :
    let coeff := (2*Real.pi/(3*S.vol))*m
    Integrable (fun t => F t + K + coeff*‖x+t‖^2) (twoHoleRadialLaw ρ) ∧
      (∫ t, F t + K + coeff*‖x+t‖^2 ∂twoHoleRadialLaw ρ) = q+K+coeff*‖x‖^2 := by
  let μ := twoHoleRadialLaw ρ
  let : IsProbabilityMeasure μ := twoHoleRadialLaw_probability hρ
  let b := (2*Real.pi/(3*S.vol))*m
  obtain ⟨it,ex⟩ := mean_norm_sq_add hρ x
  have iK : Integrable (fun t => F t+K) μ := hi.add (integrable_const K)
  refine ⟨iK.add (it.const_mul b), ?_⟩
  change (∫ t, F t+K+b*‖x+t‖^2 ∂μ) = _
  rw [integral_add iK (it.const_mul b), integral_add hi (integrable_const K), integral_const_mul,
    integral_const,probReal_univ, one_smul, ex, h, twoHole_pointShortMass_moment hρ]
  dsimp only [b]
  ring

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- Shifted physical form with its exactly known periodic quadratic background removed
from the Poisson equation in both tag variables. -/
def twoHoleHarmonicForm {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative S E.cell.green)
    (c R : Cell) (C : ℝ) (x y : Phys) (v : ColumnSpace' S n) : ℝ :=
  E.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y v +
    C*‖v‖^2+(2*Real.pi/(3*(S).vol))*‖v‖^2*(‖x‖^2+‖y‖^2)

private theorem harmonic_reproduction {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative S E.cell.green)
    (c R : Cell) (C a : ℝ) (v : ColumnSpace' S n)
    (hbase : ∀ x y : Phys, ‖x‖<a → ‖y‖<a →
      Integrable (fun p : ColumnIndex' n => E.twoHoleRegularPotential hN g c R
        (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y p.2.2.2 * ‖v p‖^2) (columnMeasure' S n) ∧
        ‖v‖^2 ≤ E.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y v + C*‖v‖^2)
    (hi : 2*a < greenInjectivityRadius S)
    (he : ∀ x y : Phys, ‖x‖<a → ‖y‖<a → ∀ᵐ p ∂twoHoleColumnMeasure v, ∀ i,
      TorusDistGe S a ((p.2.2.2 i).1-(c+greenProjection S x)) ∧ TorusDistGe S a ((p.2.2.2 i).1-(R+greenProjection S y)))
    (hn : ∀ x y : Phys, ‖x‖<a → ‖y‖<a → ∀ j t,
      (nucleusCell M l hl j t ≠ c → TorusDistGe S a ((c+greenProjection S x)-nucleusCell M l hl j t)) ∧
      (nucleusCell M l hl j t ≠ R → TorusDistGe S a ((R+greenProjection S y)-nucleusCell M l hl j t)))
    (hp : ∀ x y : Phys, ‖x‖<a → ‖y‖<a → TorusDistGe S a ((R+greenProjection S y)-(c+greenProjection S x))) :
    let F (x y : Phys) := E.twoHoleHarmonicForm hN g c R C x y v
    (∀ y : Phys, ‖y‖<a → PositiveRadialReproduction a (fun x => F x y)) ∧
      ∀ x : Phys, ‖x‖<a → PositiveRadialReproduction a (F x) := by
  let Q (x y : Phys) := E.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y v
  let b := (2*Real.pi/(3*(S).vol))*‖v‖^2
  have pos (x y : Phys) (hx : ‖x‖ < a) (hy : ‖y‖ < a) : 0 ≤ E.twoHoleHarmonicForm hN g c R C x y v := by
    have h := (hbase x y hx hy).2
    have hb : 0 ≤ b := by dsimp only [b]; positivity [vol_pos S]
    change 0 ≤ Q x y+C*‖v‖^2+b*(‖x‖^2+‖y‖^2)
    exact add_nonneg ((sq_nonneg _).trans h) (mul_nonneg hb (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  constructor
  · intro y hy
    refine ⟨fun x hx => pos x y hx hy,?_⟩
    intro x r ρ hρ fit
    have hx : ‖x‖<a := by linarith [hρ.radius_pos]
    have hr : r ≤ a := by linarith [norm_nonneg x]
    obtain ⟨it,et⟩ := E.twoHoleRegularForm_radial_left hN g hρ c R x y v (by linarith)
      ((he x y hx hy).mono fun p h i z hz => hr.trans ((h i).1 z hz))
      (fun j t h z hz => hr.trans ((hn x y hx hy j t).1 h z hz))
      (fun z hz => hr.trans (hp x y hx hy z hz)) (hbase x y hx hy).1
    have corr := corrected_mean hρ S x (C*‖v‖^2+b*‖y‖^2) (‖v‖^2) (Q x y) it et
    have eq (u : Phys) : Q u y+(C*‖v‖^2+b*‖y‖^2)+b*‖u‖^2 = E.twoHoleHarmonicForm hN g c R C u y v := by
      change _ = Q u y + C*‖v‖^2 + b*(‖u‖^2+‖y‖^2)
      ring
    change Integrable (fun t => Q (x+t) y+(C*‖v‖^2+b*‖y‖^2)+b*‖x+t‖^2) _ ∧
      (∫ t, Q (x+t) y+(C*‖v‖^2+b*‖y‖^2)+b*‖x+t‖^2 ∂twoHoleRadialLaw ρ) = Q x y+(C*‖v‖^2+b*‖y‖^2)+b*‖x‖^2 at corr
    simpa only [eq] using corr
  · intro x hx
    refine ⟨fun y hy => pos x y hx hy,?_⟩
    intro y r ρ hρ fit
    have hy : ‖y‖<a := by linarith [hρ.radius_pos]
    have hr : r ≤ a := by linarith [norm_nonneg y]
    obtain ⟨it,et⟩ := E.twoHoleRegularForm_radial_right hN g hρ c R x y v (by linarith)
      ((he x y hx hy).mono fun p h i z hz => hr.trans ((h i).2 z hz))
      (fun j t h z hz => hr.trans ((hn x y hx hy j t).2 h z hz))
      (fun z hz => hr.trans (hp x y hx hy z hz)) (hbase x y hx hy).1
    have corr := corrected_mean hρ S y (C*‖v‖^2+b*‖x‖^2) (‖v‖^2) (Q x y) it et
    have eq (u : Phys) : Q x u+(C*‖v‖^2+b*‖x‖^2)+b*‖u‖^2 = E.twoHoleHarmonicForm hN g c R C x u v := by
      change _ = Q x u + C*‖v‖^2 + b*(‖x‖^2+‖u‖^2)
      ring
    change Integrable (fun t => Q x (y+t)+(C*‖v‖^2+b*‖x‖^2)+b*‖y+t‖^2) _ ∧
      (∫ t, Q x (y+t)+(C*‖v‖^2+b*‖x‖^2)+b*‖y+t‖^2 ∂twoHoleRadialLaw ρ) = Q x y+(C*‖v‖^2+b*‖x‖^2)+b*‖y‖^2 at corr
    simpa only [eq] using corr

/-- On sufficiently large supercells the same chart and the same positive shift work for
all physical ensembles, Green representatives and two-hole exterior form vectors. -/
theorem exists_twoHole_positive_chart {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let L :=  Λ.supercell l hl
    let X := greenProjection L c
    let Y := greenProjection L R
    ∀ v : ColumnSpace' L n, TwoHoleFormDomain X Y (δ/(l:ℝ)) v →
    let F (x y : Phys) := E.twoHoleHarmonicForm hN g X Y C x y v
    (∀ x y : Phys, ‖x‖<a → ‖y‖<a → ‖v‖^2 ≤ E.twoHoleRegularForm hN g X Y
      (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) x y v+C*‖v‖^2) ∧
    (∀ y : Phys, ‖y‖<a → PositiveRadialReproduction a (fun x => F x y)) ∧
      ∀ x : Phys, ‖x‖<a → PositiveRadialReproduction a (F x) := by
  obtain ⟨δ₁,hδ₁,coerc⟩ := exists_twoHole_coercive_chart M hne
  obtain ⟨d,hd,L₁,gap⟩ := eventually_dist_twoHoleProjection_ge Λ hne
  obtain ⟨dc,hdc,sc⟩ := exists_crystalNucleus_clearance M c
  obtain ⟨dR,hdR,sR⟩ := exists_crystalNucleus_clearance M R
  refine ⟨min δ₁ (d/4),lt_min hδ₁ (by positivity),?_⟩
  intro δ hδ small
  obtain ⟨a₀,ha₀,C,hC,Lc,base⟩ := coerc δ hδ (small.trans (min_le_left ..))
  let K := ‖toCoordCLM Λ‖
  let a := min a₀ (min (δ/(2*(K+1))) (min (dc/4) (dR/4)))
  have hk : 0 ≤ K := norm_nonneg _
  have ha : 0 < a := lt_min ha₀ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have aa : a ≤ a₀ := min_le_left ..
  have ak : a ≤ δ/(2*(K+1)) := (min_le_right ..).trans (min_le_left ..)
  have ac : a ≤ dc/4 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have ar : a ≤ dR/4 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have fit : K*(a+a) < 2*δ := by
    have h := (le_div_iff₀ (show 0 < 2*(K+1) by positivity)).mp ak
    nlinarith
  obtain ⟨L₂,inj⟩ := exists_supercell_injectivity_gt Λ (2*a)
  refine ⟨a,ha,C,hC,max Lc (max L₁ L₂),?_⟩
  intro l hl large E n hN g L X Y v hv F
  have large₁ := (le_max_right ..).trans large
  have hc := base l hl ((le_max_left ..).trans large) E hN g
  have hb (x y : Phys) (hx : ‖x‖<a) (hy : ‖y‖<a) := hc x y (hx.le.trans aa) (hy.le.trans aa) v hv
  refine ⟨fun x y hx hy => (hb x y hx hy).2, harmonic_reproduction E hN g X Y C a v hb
    (inj l hl ((le_max_right ..).trans large₁)) ?_ ?_ ?_⟩
  · intro x y hx hy
    have ex : dist (c+x) c ≤ a := by simpa [dist_eq_norm] using hx.le
    have ey : dist (R+y) R ≤ a := by simpa [dist_eq_norm] using hy.le
    filter_upwards [hv.ae_column_exterior] with p hp i
    have no := twoHoleSupport_excludes_packets hl ex ey fit fit hp i
    have h₁ := torusDist_of_notMem_packet (p := p.2.2.2 i) no.1
    have h₂ := torusDist_of_notMem_packet (p := p.2.2.2 i) no.2
    simpa only [greenProjection_add] using And.intro h₁ h₂
  · intro x y hx hy j t
    have h₁ := twoHole_nuclear_clearance M l hl (c := c) (x := x) (r := a) sc (by linarith) j t
    have h₂ := twoHole_nuclear_clearance M l hl (c := R) (x := y) (r := a) sR (by linarith) j t
    simpa only [greenProjection_add] using And.intro h₁ h₂
  · intro x y hx hy
    have hpos : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
    have small' := small.trans (min_le_right δ₁ (d/4))
    have sep : 4*(δ/(l:ℝ)) ≤ dist X Y := by
      calc 4*(δ/(l:ℝ)) = (4*δ)/(l:ℝ) := by ring
           _ ≤ d/(l:ℝ) := div_le_div_of_nonneg_right (by linarith) hpos.le
           _ ≤ dist X Y := gap l hl ((le_max_left ..).trans large₁)
    have ex : dist (c+x) c ≤ a := by simpa [dist_eq_norm] using hx.le
    have ey : dist (R+y) R ≤ a := by simpa [dist_eq_norm] using hy.le
    have hd := packet_pair_clearance (disjoint_twoHolePacketSet ex ey fit fit sep)
    rw [greenProjection_add,greenProjection_add] at hd
    exact fun t ht => (le_add_of_nonneg_right ha.le).trans (hd t ht)

end GroundCell
end ThermalCrystals.Ground

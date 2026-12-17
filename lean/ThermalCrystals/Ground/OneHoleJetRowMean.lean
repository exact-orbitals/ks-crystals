import ThermalCrystals.Ground.TwoHolePositiveChart
import ThermalCrystals.Ground.OneHoleJetRowLower
import ThermalCrystals.Ground.NormingTaylorReproduction

/-! # Physical radial means of the one-hole regular potential and form (row step R2)

The one-hole tag sees the `N-1` spectators and all `N` units of nuclear charge. Replacing
its point charge by a radial profile therefore shifts every exterior interaction by the same
background mass, with net coefficient `(N-1) - N = -1`. At its own site, the compensated
pole and the regularized pole combine to the regularized pole. The radial mean of the regular
potential is the potential minus one unit of background, exactly as for one tag of the
two-hole potential.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private pole_correction_mean from ThermalCrystals.Ground.TwoHoleRadialMean
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
open private integrable_moving_tag from ThermalCrystals.Ground.TwoHoleRadialFubini
open private radial_form_fubini from ThermalCrystals.Ground.TwoHoleFormMean

/-! ## Column weights of one-hole vectors -/

/-- The finite weight of a one-hole column vector. Its total mass is the squared norm. -/
def oneHoleColumnMeasure {S : Lattice} {n : ℕ} (v : ColumnSpace S n) : Measure (ColumnIndex n) :=
  (columnMeasure S n).withDensity (fun p => ENNReal.ofReal (‖v p‖^2))

theorem oneHoleColumnMeasure_univ {S : Lattice} {n : ℕ} (v : ColumnSpace S n) :
    oneHoleColumnMeasure v univ = ENNReal.ofReal (‖v‖^2) := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hm := norm_sq_toLp (Lp.memLp v)
  rw [Lp.toLp_coeFn] at hm
  rw [oneHoleColumnMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => sq_nonneg _), ← hm]

instance {S : Lattice} {n : ℕ} (v : ColumnSpace S n) : IsFiniteMeasure (oneHoleColumnMeasure v) :=
  ⟨(oneHoleColumnMeasure_univ v).trans_lt ENNReal.ofReal_lt_top⟩

theorem integrable_oneHoleColumnMeasure_iff {S : Lattice} {n : ℕ} (v : ColumnSpace S n)
    (F : ColumnIndex n → ℝ) :
    Integrable F (oneHoleColumnMeasure v) ↔ Integrable (fun p => F p*‖v p‖^2) (columnMeasure S n) := by
  rw [oneHoleColumnMeasure, integrable_withDensity_iff
    (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem integral_oneHoleColumnMeasure {S : Lattice} {n : ℕ} (v : ColumnSpace S n)
    (F : ColumnIndex n → ℝ) :
    (∫ p, F p ∂oneHoleColumnMeasure v) = ∫ p, F p*‖v p‖^2 ∂columnMeasure S n := by
  rw [oneHoleColumnMeasure, integral_withDensity_eq_integral_toReal_smul
    (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

theorem OneHoleFormDomain.ae_column_exterior {S : Lattice} {n : ℕ} {c : Cell} {δ : ℝ}
    {v : ColumnSpace S n} (hv : OneHoleFormDomain c δ v) :
    ∀ᵐ p ∂oneHoleColumnMeasure v, p ∈ oneHoleSupport c δ n := by
  apply (ae_withDensity_iff (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal)).mpr
  filter_upwards [hv.exterior] with p hp hn
  by_contra hm
  exact hn (by simp [hp hm])

/-- Spectators of the one-hole exterior avoid every physical packet ball inside the reduced hole. -/
theorem oneHoleSupport_excludes_packet {Λ : Lattice} {l n : ℕ} (hl : 1 ≤ l)
    {c x : Phys} {a b δ : ℝ} (hx : dist x c ≤ a) (h : ‖toCoordCLM Λ‖*(a+b) < 2*δ)
    {p : ColumnIndex n} (hp : p ∈ oneHoleSupport (greenProjection (Λ.supercell l hl) c) (δ/(l:ℝ)) n)
    (i : Fin n) : TorusDistGe (Λ.supercell l hl) b ((p.2.2 i).1 - greenProjection (Λ.supercell l hl) x) := by
  intro v hv
  apply le_of_not_gt
  intro hsmall
  have mem : (p.2.2 i).1 ∈ radialCoreBall (Λ.supercell l hl) x b := by
    refine ⟨x+v, ?_, ?_⟩
    · simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hsmall.le
    · change greenProjection (Λ.supercell l hl) (x+v) = (p.2.2 i).1
      rw [greenProjection_add, hv]
      abel
  have hd := mem_ball.mp (radialCoreBall_subset_twoHoleBox hl hx h mem)
  rw [dist_comm] at hd
  exact (not_lt_of_ge (hp i)) hd

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n_spec" => spectators M l

/-- The one-hole regular potential is the spectator energy plus the tagged potential and the
regularized own-site pole. -/
theorem oneHoleRegularPotential_eq_tagged (g : GreenLocalRepresentative S E.cell.green)
    (c : Cell) (x : Phys) (q : SectorConfig n_spec) :
    E.oneHoleRegularPotential g c (twoHoleSiteCharge M l hl c) x q =
      spectatorCoulomb M l hl g.value q + twoHoleTaggedPotential M l hl g.value q (c+greenProjection S x) +
        twoHoleSiteCharge M l hl c * twoHolePoleCorrection g x - E.groundEnergy := by
  rw [E.oneHoleRegularPotential_eq_nuclearPart, oneHoleNuclearPart_eq]
  unfold twoHoleTaggedPotential
  ring

private theorem regular_shift (g : GreenLocalRepresentative S E.cell.green) (c : Cell) (x u : Phys)
    (q : SectorConfig n_spec) :
    let X := c+greenProjection S x
    let Z := twoHoleSiteCharge M l hl c
    let W := twoHoleTaggedPotential M l hl g.value q
    E.oneHoleRegularPotential g c Z (x+u) q =
      (spectatorCoulomb M l hl g.value q - E.groundEnergy) +
        (W (X+greenProjection S u)+Z*twoHolePoleCorrection g (x+u)) := by
  intro X Z W
  rw [E.oneHoleRegularPotential_eq_tagged]
  have hloc : c+greenProjection S (x+u) = X+greenProjection S u := by
    rw [greenProjection_add]
    dsimp only [X]
    abel
  rw [hloc]
  ring

/-- Exact physical radial mean of the one-hole regular potential. The remaining mean shift is
one unit of background. -/
theorem oneHoleRegularPotential_radial (g : GreenLocalRepresentative S E.cell.green)
    {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (c : Cell) (x : Phys) (q : SectorConfig n_spec)
    (hfit : ‖x‖+r < greenInjectivityRadius S)
    (he : ∀ i, TorusDistGe S r ((q i).1-(c+greenProjection S x)))
    (hn : ∀ j t, nucleusCell M l hl j t ≠ c → TorusDistGe S r ((c+greenProjection S x)-nucleusCell M l hl j t)) :
    let V (a : Phys) := E.oneHoleRegularPotential g c (twoHoleSiteCharge M l hl c) a q
    Integrable (fun u => V (x+u)) (twoHoleRadialLaw ρ) ∧
    (∫ u, V (x+u) ∂twoHoleRadialLaw ρ) = V x - pointShortMass ρ/(S).vol := by
  intro V
  let μ := twoHoleRadialLaw ρ
  let : IsProbabilityMeasure μ := twoHoleRadialLaw_probability hρ
  let X := c+greenProjection S x
  let Z := twoHoleSiteCharge M l hl c
  let W := twoHoleTaggedPotential M l hl g.value q
  let A := spectatorCoulomb M l hl g.value q - E.groundEnergy
  let U (u : Phys) := W (X+greenProjection S u)+Z*twoHolePoleCorrection g (x+u)
  have hr : r < greenInjectivityRadius S := by linarith [norm_nonneg x]
  obtain ⟨it,et⟩ := regular_tag_mean M l hl g E.cell.green_eq hρ c x q hr hfit.le he hn
  have hBackground : ((n_spec : ℕ) : ℝ) - ((M.q*l^3 : ℕ) : ℝ) = -1 := by
    rw [particles_succ M hl]; push_cast; ring
  rw [hBackground, neg_one_mul, ← sub_eq_add_neg] at et
  have eq (u : Phys) : V (x+u) = A + U u := E.regular_shift g c x u q
  have e0 : V x = A + (W X + Z*twoHolePoleCorrection g x) := by
    change E.oneHoleRegularPotential g c (twoHoleSiteCharge M l hl c) x q = _
    rw [E.oneHoleRegularPotential_eq_tagged]
    ring
  change Integrable U μ at it
  change (∫ u, U u ∂μ) = W X+Z*twoHolePoleCorrection g x-pointShortMass ρ/(S).vol at et
  simp only [eq]
  refine ⟨(integrable_const A).add it, ?_⟩
  rw [integral_add (integrable_const A) it, integral_const, probReal_univ, one_smul, et, e0]
  ring

/-- The complete one-hole column form inherits the radial mean on the exterior. -/
theorem oneHoleRegularForm_radial (g : GreenLocalRepresentative S E.cell.green)
    {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (c : Cell) (x : Phys) (v : ColumnSpace S n_spec)
    (hfit : ‖x‖+r < greenInjectivityRadius S)
    (he : ∀ᵐ p ∂oneHoleColumnMeasure v, ∀ i, TorusDistGe S r ((p.2.2 i).1-(c+greenProjection S x)))
    (hn : ∀ j t, nucleusCell M l hl j t ≠ c → TorusDistGe S r ((c+greenProjection S x)-nucleusCell M l hl j t))
    (hbase : Integrable (fun p : ColumnIndex n_spec => E.oneHoleRegularPotential g c
      (twoHoleSiteCharge M l hl c) x p.2.2 * ‖v p‖^2) (columnMeasure S n_spec)) :
    let F (a : Phys) := E.oneHoleRegularForm g c (twoHoleSiteCharge M l hl c) a v
    Integrable (fun t => F (x+t)) (twoHoleRadialLaw ρ) ∧
    (∫ t, F (x+t) ∂twoHoleRadialLaw ρ) = F x-(pointShortMass ρ/(S).vol)*‖v‖^2 := by
  intro F
  let μ := oneHoleColumnMeasure v
  let ν := twoHoleRadialLaw ρ
  let : IsProbabilityMeasure ν := twoHoleRadialLaw_probability hρ
  let X := c+greenProjection S x
  let Z := twoHoleSiteCharge M l hl c
  let Q (p : ColumnIndex n_spec) := p.2.2
  let V (a : Phys) (p : ColumnIndex n_spec) := E.oneHoleRegularPotential g c Z a (Q p)
  let P (p : ColumnIndex n_spec × Phys) := V (x+p.2) p.1
  let W (p : ColumnIndex n_spec) := twoHoleTaggedPotential M l hl g.value (Q p)
  let A (p : ColumnIndex n_spec) := V x p-W p X-Z*twoHolePoleCorrection g x
  let C (t : Phys) := Z*twoHolePoleCorrection g (x+t)
  have hQ : Measurable Q := measurable_snd.comp measurable_snd
  obtain ⟨hW,hFix⟩ := integrable_moving_tag μ M l hl g E.cell.green_eq hρ X hQ he
  have h0 : Integrable (V x) μ := (integrable_oneHoleColumnMeasure_iff v _).2 hbase
  have hA : Integrable A μ := (h0.sub hFix).sub (integrable_const _)
  have hC : Integrable C ν := ((pole_correction_mean g hρ x hfit.le).1).const_mul Z
  have hj : Integrable P (μ.prod ν) := by
    apply ((hA.comp_fst ν).add (hW.add (hC.comp_snd μ))).congr
    filter_upwards with p
    have e1 := E.regular_shift g c x p.2 (Q p.1)
    have e0 := E.oneHoleRegularPotential_eq_tagged g c x (Q p.1)
    change V x p.1 - W p.1 X - Z*twoHolePoleCorrection g x +
      (W p.1 (X+greenProjection S p.2) + Z*twoHolePoleCorrection g (x+p.2)) = V (x+p.2) p.1
    change E.oneHoleRegularPotential g c Z (x+p.2) (Q p.1) = _ at e1
    change E.oneHoleRegularPotential g c Z x (Q p.1) = _ at e0
    change E.oneHoleRegularPotential g c Z x (Q p.1) - W p.1 X - Z*twoHolePoleCorrection g x +
      (W p.1 (X+greenProjection S p.2) + Z*twoHolePoleCorrection g (x+p.2)) =
      E.oneHoleRegularPotential g c Z (x+p.2) (Q p.1)
    rw [e1, e0]
    ring
  have hm : ∀ᵐ p ∂μ, (∫ t, P (p,t) ∂ν) = V x p - pointShortMass ρ/(S).vol := by
    filter_upwards [he] with p h
    exact (E.oneHoleRegularPotential_radial g hρ c x (Q p) hfit h hn).2
  have h := radial_form_fubini (columnKinForm v) (pointShortMass ρ/(S).vol) hj h0 hm
  have mass : μ.real univ = ‖v‖^2 := by
    rw [measureReal_def,oneHoleColumnMeasure_univ,ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [mass] at h
  simpa only [integral_oneHoleColumnMeasure, μ,P,V,Q,F,oneHoleRegularForm] using h

end GroundCell
end ThermalCrystals.Ground

module

public import ThermalCrystals.CountPlacement
public import ThermalCrystals.GibbsCellMass

/-! # Admissible positions of the inside electrons

There is a radius `t` for which the count cutoff keeps at least three quarters of the mass of the
configurations with at least two electrons in the ball, and on its support the spreading radii of
the electrons in the ball of radius `t` are bounded below, with a bounded sum of inverse powers. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Metric
namespace ThermalCrystals.Crowding
open Interacting RadialCountCutoff

/-- The configurations of `n` electrons whose lifts `L` project back to them and whose spreading
radii `clippedRadius z R W r` are at least `ℓ / 2`, with the sum of their powers `-6/5` bounded
relative to `n`. -/
def directInsideLists (S : Lattice) (L : Cell → Phys) (z : Phys) (R W r ℓ : ℝ) (n : ℕ) :
    Set (SectorConfig n) :=
  {b | let a := fun i => clippedRadius z R W r (L (b i).1)
       (∀ i, greenProjection S (L (b i).1)=(b i).1) ∧
       (∀ i, ℓ/2 ≤ a i) ∧ (∑ i, (2*a i/ℓ)^(-(6/5):ℝ)) ≤ 1+n*(r/ℓ)^(-(6/5):ℝ)}

theorem measurableSet_directInsideLists (S : Lattice) (L : Cell → Phys) (mL : Measurable L)
    (z : Phys) (R W r ℓ : ℝ) (n : ℕ) : MeasurableSet (directInsideLists S L z R W r ℓ n) := by
  have obs i : Measurable (fun b : SectorConfig n => (b i).1) := measurable_fst.comp (measurable_pi_apply i)
  let a := fun (b : SectorConfig n) i => clippedRadius z R W r (L (b i).1)
  have ma i : Measurable (fun b => a b i) := (continuous_clippedRadius z R W r).measurable.comp (mL.comp (obs i))
  unfold directInsideLists
  change MeasurableSet {b : SectorConfig n | (∀ i, _) ∧ (∀ i, ℓ/2 ≤ a b i) ∧ _}
  simp only [ofPred_and,ofPred_forall]
  apply (MeasurableSet.iInter fun i => measurableSet_eq_fun ((measurable_liftId S).comp (mL.comp (obs i))) (obs i)).inter
  apply (MeasurableSet.iInter fun i => measurableSet_le measurable_const (ma i)).inter
  exact measurableSet_le (Finset.measurable_sum _ fun i _ => (((ma i).const_mul 2).div_const ℓ).pow_const _) measurable_const

/-- One radius `t` keeps at least three quarters of the weighted mass of the configurations with at
least two electrons in the ball, and wherever the cutoff `g` is not zero the positions in the ball
of radius `t` are in `directInsideLists`. -/
theorem exists_radius_acceptedLists {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (z : Phys)
    {r a lo : ℝ} (hr : 0 < r) (ha : 0 < a) (low : 2*r < lo) (pad : lo+3*r ≤ a)
    (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl))
    (K α b W : ℝ) (hK : 0 ≤ K) (hb : 0 < b) (hW : 1 ≤ W) :
    let S := Λ.supercell l hl
    let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
    let H := {x : SectorConfig (M.q*l^3) | K ≤ electronCount (torusBall S z r) x ∧
      electronCount (torusBall S z (2*a)) x ≤ b}
    ∃ t ∈ Icc lo (lo+r), ∃ ht : 2*r < t, ∃ L : Cell → Phys, Measurable L ∧
      (∀ q ∈ closedBall z (2*a), L (greenProjection S q)=q) ∧
      let g := RadialCountCutoff.cutoff K α b (countProfile_cartesian S z hr)
        (countProfile_cartesian S z ha) (collarProfile_cartesian S z ℓ hr ht)
      let w := fun x : SectorConfig (M.q*l^3) =>
          lowerCountCutoff K α (profileCount (countProfile_cartesian S z hr).val x) *
            upperCountCutoff b (profileCount (countProfile_cartesian S z ha).val x)
      B.configurationLaw.real H ≤ ∫ x, (w x)^2 ∂B.configurationLaw ∧
      (3/4)*(∫ x, (w x)^2 ∂B.configurationLaw) ≤ ∫ x, (g x)^2 ∂B.configurationLaw ∧
      ∀ (x : SectorConfig (M.q*l^3)), g x ≠ 0 →
        (∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) ∧
        ∀ {n : ℕ} (e : Fin n ↪ Fin (M.q*l^3)),
          (∀ i, (x (e i)).1 ∈ torusBall S z t) →
          (n:ℝ)<2*b ∧ (n:ℝ)≤r/ℓ ∧
            (fun i => x (e i)) ∈ directInsideLists S L z t W r ℓ n := by
  intro S ℓ H
  obtain ⟨mass, t, inI, ht, selected⟩ := RadialCountCutoff.radius_retention
    S B.configurationLaw z hr ha low pad fit K α b hK hb
  obtain ⟨L,mL,left,lists⟩ := RadialCountCutoff.cutoff_inside_lists S z hr ha ht
    (by linarith [inI.2]) fit K α b W hb hW
  refine ⟨t,inI,ht,L,mL,left,?_⟩
  intro g w
  refine ⟨mass,selected,?_⟩
  intro x hit
  have succ := lists x hit
  refine ⟨succ.1,?_⟩
  intro n e inside
  obtain ⟨cap,scale,widths,budget⟩ := succ.2 e inside
  exact ⟨cap,scale,fun i => (widths i).1,fun i => (widths i).2,budget⟩

end ThermalCrystals.Crowding

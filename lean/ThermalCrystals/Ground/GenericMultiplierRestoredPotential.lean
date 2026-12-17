import ThermalCrystals.Ground.GenericMultiplierPhysicalSymbols
import ThermalCrystals.Ground.TwoHoleFieldMark
import ThermalCrystals.Ground.TwoHoleRadialMean
import ThermalCrystals.Ground.TwoHolePotentialIncrement
import ThermalCrystals.SharedCountCalibratedClassical

/-! # The signed restoring field is the derivative of the physical one-tag increment -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator
open private singleton_smearPotential from ThermalCrystals.Ground.TwoHoleAmplitudeEwald
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

namespace SpectatorSymbol

private theorem smear_reversed {S : Lattice} {H : Cell → ℝ} (hH : IsPeriodicGreen S H)
    (η : NeutralSmear) (c d : Cell) :
    smearPotential S H η.profile (c-d)=smearPotential S H η.profile (d-c) := by
  have ref := PhysicalBoundary.smearPotential_congr_ae S (evenGreen_ae hH) η.profile
  have ev := smearPotential_even S (evenGreen_neg hH) η.even (d-c)
  rw [neg_sub] at ev
  exact (ref _).symm.trans (ev.trans (ref _))

private theorem sources {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1≤l) {H : Cell → ℝ}
    (hH : IsPeriodicGreen (Λ.supercell l hl) H) (g : GreenLocalRepresentative (Λ.supercell l hl) H)
    (η : NeutralSmear) {n : ℕ} (q : SectorConfig n) (u : Cell) :
    let S := Λ.supercell l hl
    twoHoleTaggedPotential M l hl g.value q u+twoHoleSmearTagIncrement M l hl g η.profile u q =
      -smearedPotential S H η (clampedCharges M l hl) u -
        smearedPotential S H η (List.ofFn fun i => (-1,(q i).1)) u := by
  classical
  let := M.fintypeSite
  intro S
  let W := smearPotential S H η.profile
  have ions : smearedPotential S H η (clampedCharges M l hl) u =
      ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a*W (u-nucleusCell M l hl j a) := by
    rw [smearedPotential_sources S hH]
    simp only [clampedCharges,List.map_map,Function.comp_def,Finset.sum_map_toList,Fintype.sum_prod_type,
      nucleusCell,W,singleton_smearPotential]
  have es : smearedPotential S H η (List.ofFn fun i => (-1,(q i).1)) u =
      -(∑ i,W ((q i).1-u)) := by
    rw [smearedPotential_sources S hH]
    simp only [List.map_ofFn,Function.comp_def,List.sum_ofFn,singleton_smearPotential,neg_one_mul,Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => smear_reversed hH η u (q i).1)
  rw [ions,es]
  unfold twoHoleTaggedPotential twoHoleSmearTagIncrement
  simp only [mul_sub,Finset.sum_sub_distrib]
  dsimp only [W]
  ring

private theorem field_gradient {S : Lattice} {H : Cell → ℝ} (hH : IsPeriodicGreen S H)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (c x : Phys) :
    gradient (fun y => smearedPotential S H η X (greenProjection S (c+y))) x =
      -neutralField S H η X (greenProjection S (c+x)) := by
  have eqn (y : Phys) : greenProjection S (c+y)=toCell (toCoord S c+toCoord S y) := by
    change toCell (toCoord S (c+y)) = _
    exact congrArg toCell ((toCoordCLM S).map_add c y)
  simp_rw [eqn]
  exact smeared_chart_gradient S hH η X (toCoord S c) x

/-- Near every observation in an exterior patch, the compensated one-tag potential
differs from the negative smeared signed potential plus its restored own-site bare
potential by a constant. This holds at the centre including when its charge is zero. -/
theorem oneTag_restored_potential {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1≤l)
    {H : Cell → ℝ} (hH : IsPeriodicGreen (Λ.supercell l hl) H) (g : GreenLocalRepresentative (Λ.supercell l hl) H)
    (η : NeutralSmear) {r : ℝ} (hη : GreenSmear r η.profile) (hr : r < greenInjectivityRadius (Λ.supercell l hl))
    {n : ℕ} (hn : M.q*l^3=n+2) (c : Phys) (q : SectorConfig n) (x : Phys)
    (hx : x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)))
    (clear : ∀ᶠ y in 𝓝 x,
      (∀ i, TorusDistGe (Λ.supercell l hl) r ((q i).1-greenProjection (Λ.supercell l hl) (c+y))) ∧
      (∀ j t, nucleusCell M l hl j t ≠ greenProjection (Λ.supercell l hl) c →
        TorusDistGe (Λ.supercell l hl) r (greenProjection (Λ.supercell l hl) (c+y)-nucleusCell M l hl j t))) :
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Z := twoHoleSiteCharge M l hl X
    let B := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] η.profile
    let k := 2*(pointShortMass η.profile/S.vol)-twoHoleTaggedPotential M l hl g.value q X-Z*twoHolePoleCorrection g 0
    (fun y => twoHoleOneTagIncrement M l hl g X y q) =ᶠ[𝓝 x] fun y =>
      -smearedPotential S H η (clampedCharges M l hl) (greenProjection S (c+y)) -
       smearedPotential S H η (List.ofFn fun i => (-1,(q i).1)) (greenProjection S (c+y)) + Z*B y+k := by
  intro S X Z B k
  filter_upwards [isOpen_ball.mem_nhds hx,clear] with y hy he
  obtain ⟨e,nuc⟩ := he
  rw [greenProjection_add] at e nuc ⊢
  have inc := exact_tag_increment M l hl hH g hη hr X y hy q e nuc
  have two : ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ)) = -2 := by rw [hn]; push_cast; ring
  dsimp only at inc
  rw [two, neg_mul, ← sub_eq_add_neg] at inc
  have src := sources M hl hH g η q (X+greenProjection S y)
  change twoHoleSmearTagIncrement M l hl g η.profile (X+greenProjection S y) q =
      Z*(twoHolePoleCorrection g y-B y)-2*(pointShortMass η.profile/S.vol) at inc
  rw [←src,inc]
  unfold twoHoleOneTagIncrement
  dsimp only [k]
  ring

private theorem potential_diff {S : Lattice} {H : Cell → ℝ} (hH : IsPeriodicGreen S H)
    (η : NeutralSmear) (Xs : List (ℝ × Cell)) (c : Phys) :
    Differentiable ℝ (fun y => smearedPotential S H η Xs (greenProjection S (c+y))) := by
  have shift : ContDiff ℝ ∞ (fun y : Phys => c+y) := contDiff_const.add contDiff_id
  have sm := (smearedPotential_contDiff S hH η Xs).comp ((toCoordCLM S).contDiff.comp shift)
  exact sm.differentiable (by simp)

/-- The physical signed field with the own bare pole restored is the derivative
of the one-tag term on the exterior. The other selected tag is absent from this term. -/
theorem oneTag_restored_gradient {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1≤l)
    {H : Cell → ℝ} (hH : IsPeriodicGreen (Λ.supercell l hl) H) (g : GreenLocalRepresentative (Λ.supercell l hl) H)
    (η : NeutralSmear) {r : ℝ} (hη : GreenSmear r η.profile) (hr : r < greenInjectivityRadius (Λ.supercell l hl))
    {n : ℕ} (hn : M.q*l^3=n+2) (c : Phys) (q : SectorConfig n) (x : Phys)
    (hx : x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)))
    (clear : ∀ᶠ y in 𝓝 x,
      (∀ i, TorusDistGe (Λ.supercell l hl) r ((q i).1-greenProjection (Λ.supercell l hl) (c+y))) ∧
      (∀ j t, nucleusCell M l hl j t ≠ greenProjection (Λ.supercell l hl) c →
        TorusDistGe (Λ.supercell l hl) r (greenProjection (Λ.supercell l hl) (c+y)-nucleusCell M l hl j t))) :
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Z := twoHoleSiteCharge M l hl X
    let F := twoHoleRestoredIonic M l hl H η c Z (c+x) +
      neutralField S H η (List.ofFn fun i => (-1,(q i).1)) (greenProjection S (c+x))
    HasFDerivAt (fun y => twoHoleOneTagIncrement M l hl g X y q) ((InnerProductSpace.toDual ℝ Phys) F) x := by
  intro S X Z F
  let ions := clampedCharges M l hl
  let es := List.ofFn fun i => ((-1:ℝ),(q i).1)
  let P (L : List (ℝ × Cell)) (y : Phys) := smearedPotential S H η L (greenProjection S (c+y))
  let E (L : List (ℝ × Cell)) := neutralField S H η L (greenProjection S (c+x))
  let B := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile
  let k := 2*(pointShortMass η.profile/S.vol)-twoHoleTaggedPotential M l hl g.value q X-Z*twoHolePoleCorrection g 0
  have hP (L) : HasFDerivAt (P L) ((InnerProductSpace.toDual ℝ Phys) (-E L)) x := by
    rw [←field_gradient hH η L c x,toDual_gradient]
    exact (potential_diff hH η L c x).hasFDerivAt
  have hb : HasFDerivAt B ((InnerProductSpace.toDual ℝ Phys) (gradient B x)) x := by
    rw [toDual_gradient]
    exact ((bare_smear_smooth hη).differentiable (by simp) _).hasFDerivAt
  have near := oneTag_restored_potential M hl hH g η hη hr hn c q x hx clear
  have deriv := ((((hP ions).neg.sub (hP es)).add (hb.const_smul Z)).add_const k)
  apply HasFDerivAt.congr_of_eventuallyEq _ near
  convert deriv using 1
  change (InnerProductSpace.toDual ℝ Phys) F = _
  have val : F = E ions + Z • gradient B x + E es := by
    dsimp only [F,twoHoleRestoredIonic,E,ions,es,B]
    rw [add_sub_cancel_left]
  rw [val,map_add,map_add,map_smul]
  simp only [map_neg,neg_neg,sub_neg_eq_add]
  abel


end SpectatorSymbol
end ThermalCrystals.Ground

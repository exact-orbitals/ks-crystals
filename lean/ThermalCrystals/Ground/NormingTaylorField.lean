import ThermalCrystals.Ground.NormingPhysicalTaylorSymbol
import ThermalCrystals.Ground.TwoHoleFieldMark

/-! # The signed field is the physical derivative of the one-tag Taylor potential -/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private singleton_smearPotential from ThermalCrystals.Ground.TwoHoleAmplitudeEwald
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

/-- Differentiating the physical spectator potential gives the electric field with
the own-nuclear restoration and exactly the two inserted charges removed. -/
theorem normingRegularTag_gradient {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1≤l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) {n : ℕ} (q : Fin n → Cell) (x : Phys) :
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Z := twoHoleSiteCharge M l hl X
    gradient (normingRegularTag M l hl G η X q) x =
      twoHoleRestoredIonic M l hl G η c Z (c+x) +
        neutralField S G η (List.ofFn fun i => (-1,q i)) (greenProjection S (c+x)) := by
  classical
  let := M.fintypeSite
  intro S X Z
  let I := clampedCharges M l hl
  let E := List.ofFn fun i => ((-1:ℝ),q i)
  let T := toCoord S c
  let P := smearPotential S G η.profile
  let F := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] η.profile
  have even (s : Cell) : P (-s)=P s := by
    simp only [P,←PhysicalBoundary.smearPotential_congr_ae S (evenGreen_ae hG)]
    exact smearPotential_even S (evenGreen_neg hG) (fun x => hη.radial _ _ (norm_neg x)) _
  have ee (y : Cell) : smearedPotential S G η E y= -∑ i, P (q i-y) := by
    rw [smearedPotential_sources S hG]
    simp only [E,List.map_ofFn,List.sum_ofFn,Function.comp_apply,neg_one_mul,singleton_smearPotential,←Finset.sum_neg_distrib]
    congr 1
    funext i
    change -P (y-q i) = -P (q i-y)
    rw [show y-q i= -(q i-y) by abel, even]
  have ii (y : Cell) : smearedPotential S G η I y=∑ j : Fin 3 → Fin l, ∑ t : M.Site,
      M.charge t * P (y-nucleusCell M l hl j t) := by
    rw [smearedPotential_sources S hG]
    simp [I,clampedCharges,List.map_map,Function.comp_def,Finset.sum_map_toList,singleton_smearPotential,
      P,nucleusCell,Fintype.sum_prod_type]
  have proj (u : Phys) : toCell (T+toCoord S u)=X+greenProjection S u := by
    change toCell (toCoord S c + toCoord S u)=toCell (toCoord S c)+toCell (toCoord S u)
    ext i
    exact AddCircle.coe_add (1:ℝ) _ _
  let ion := smearChart S G η I T
  let el := smearChart S G η E T
  have eq : normingRegularTag M l hl G η X q = fun z => -ion z-el z+Z*F z := by
    funext z
    simp only [normingRegularTag,twoHoleTaggedPotential,ion,el,smearChart,ee,ii,proj]
    change (∑ i, P (q i-(X+greenProjection S z))) - _ + Z*F z = _
    ring
  let D := InnerProductSpace.toDual ℝ Phys
  have hI : DifferentiableAt ℝ ion x := (smearChart_contDiff S hG η I T).differentiable (by simp) x
  have hE : DifferentiableAt ℝ el x := (smearChart_contDiff S hG η E T).differentiable (by simp) x
  have hF : DifferentiableAt ℝ F x := (bare_smear_smooth hη).differentiable (by simp) x
  have hi := congrArg D (smeared_chart_gradient S hG η I T x)
  have he := congrArg D (smeared_chart_gradient S hG η E T x)
  change D (gradient ion x) = D (-neutralField S G η I _) at hi
  change D (gradient el x) = D (-neutralField S G η E _) at he
  simp only [D,toDual_gradient,map_neg,proj] at hi he
  apply D.injective
  rw [eq]
  change (InnerProductSpace.toDual ℝ Phys) (gradient _ x) = _
  rw [toDual_gradient]
  change fderiv ℝ (fun z => -ion z-el z+Z*F z) x = _
  have der : HasFDerivAt (fun z => -ion z-el z+Z*F z) (-fderiv ℝ ion x-fderiv ℝ el x+Z • fderiv ℝ F x) x :=
    (hI.hasFDerivAt.neg.sub hE.hasFDerivAt).add (hF.hasFDerivAt.const_smul Z)
  rw [der.fderiv,hi,he]
  simp only [twoHoleRestoredIonic,add_sub_cancel_left,greenProjection_add,D,map_add,map_smul,toDual_gradient,neg_neg]
  change _=_
  abel

end ThermalCrystals.Ground

module

public import ThermalCrystals.Ground.MultiplierCutoffEstimate
public import ThermalCrystals.Ground.MultiplierFieldForm
public import ThermalCrystals.Ground.MultiplierSiteCharge
public import ThermalCrystals.Ground.TwoTagExteriorBound

/-! # One uniform field-moment step on the original ground ensemble -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff ComplexConjugate
namespace ThermalCrystals.Ground
open Interacting ColumnRegularity SmoothMultiplier SpectatorSymbol

private theorem at_chosen_site {X : Type*} (P : X → Prop) {a b x : X}
    (hx : x = a ∨ x = b) (ok : P a ∧ P b) : P x :=
  hx.elim (fun h => h ▸ ok.1) (fun h => h ▸ ok.2)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- A single restored field component as a bounded spectator function,
with the own-nuclear subtraction evaluated at its observation point. -/
def restoredFieldSymbol (Γ : GroundCell M l hl) (η : NeutralSmear) (site v : Phys) (k : Fin 3) : Rep (N-2) :=
  rep S _ (fieldComponent_smooth Γ.cell.green_eq η
    (fun _ => twoHoleRestoredIonic M l hl Γ.cell.green η site (twoHoleSiteCharge M l hl (greenProjection S site)) (site+v)) (site+v) k)

end GroundCell

/-- One uniform bounded pairing holds for either restored field, every
ground mixture and both finite scalar tests. The next measure uses half the previous
exterior radius. The two tag cutoffs obey the elementary padding estimates realized
by `exists_fieldTagLadder`. -/
theorem GroundCell.twoColumn_field_step {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ a > (0:ℝ), ∀ (η : NeutralSmear) {r : ℝ},
      GreenSmear r η.profile → r ≤ a → ∀ A ≥ (0:ℝ), ∃ T : ℝ≥0, ∃ L : ℕ, ∀ l ≥ L,
      ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
        (_green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
        (cut wide : FieldTagCutoffs (Λ.supercell l hl)),
      (∀ x ∈ tsupport cut.χ, x-c ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl))) →
      (∀ y ∈ tsupport cut.η, y-R ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl))) →
      tsupport cut.χ ⊆ closedBall c a → tsupport cut.η ⊆ closedBall R a →
      (∀ z, (jointTagCutoff cut.χ cut.η z)^2 ≤ (jointTagCutoff wide.χ wide.η z)^2) →
      (∀ z, (∑ j, (cut.delta j z)^2) ≤ A*(jointTagCutoff wide.χ wide.η z)^2) →
      ∀ (site v : Phys), (site=c ∨ site=R) → ‖v‖ < a → ∀ (k : Fin 3) (t : FieldTest),
      let S := Λ.supercell l hl
      let n := M.q*l^3-2
      let x := greenProjection S c
      let y := greenProjection S R
      let m := fun w : Euclid 6 × TwoColumnIndex n => Γ.restoredFieldSymbol η site v k w.2.2.2.2
      let s := fun w : Euclid 6 × TwoColumnIndex n => rep S _ (countSmooth S l x y n) w.2.2.2.2
      t.pair m s (Γ.twoColumnFieldMeasure hn cut x y (2*(δ/l))) ≤
        T*t.totalBound m s (Γ.twoColumnFieldMeasure hn wide x y (δ/l)) := by
  obtain ⟨δ₀,hδ₀,physical⟩ := field_form M hne
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨a,ha,σ,hσ,C,hC,L₁,mixed⟩ := physical δ hδ small
  refine ⟨a,ha,?_⟩
  intro η r hr ra A hA
  obtain ⟨B,hB,D,hD,L₂,cost⟩ := GroundCell.twoColumn_field_bound Λ η hr a a δ hδ
  let T₀ := max (1/2:ℝ) ((2*(M.q+M.q:ℝ))^2+σ)
  let T₁ := 1+2*(A+B)+8*D
  have p₀ : 0 ≤ T₀ := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left ..)
  have p₁ : 0 ≤ T₁ := by dsimp [T₁]; positivity
  let T : ℝ≥0 := ⟨C*(T₀*T₁),mul_nonneg hC (mul_nonneg p₀ p₁)⟩
  have coeT : (T:ℝ≥0∞) = ENNReal.ofReal (C*(T₀*T₁)) := ENNReal.ofReal_coe_nnreal.symm
  refine ⟨T,max L₁ L₂,?_⟩
  intro l hL hl Γ hn green cut wide gx gy sx sy ht hd site v which hv k t S n x y m s
  have hlpos : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
  let Z := twoHoleSiteCharge M l hl x
  let ζ := twoHoleSiteCharge M l hl y
  let ion := twoHoleRestoredIonic M l hl Γ.cell.green η site (twoHoleSiteCharge M l hl (greenProjection S site))
  let field := Γ.restoredFieldSymbol η site v k
  let count := rep S _ (countSmooth S l x y n)
  let one (q : SectorConfig n) : 1 ≤ count q := one_le_twoHoleCountMajorant ..
  let g b := t.spectatorCutoff b x y (δ/l) field count one
  let G b := t.spectatorCutoffFirst b x y (δ/l) field count
    (first (fieldComponent_smooth Γ.cell.green_eq η (fun _ => ion (site+v)) (site+v) k)) (first (countSmooth S l x y n)) one
  let q b := Γ.fieldCutoffQuadratic hn green c R σ cut (g b)
  have pm := fieldComponent_perm (n:=n) Γ.cell.green_eq η (fun _ => ion (site+v)) (site+v) k
  have ps (π : Equiv.Perm (Fin n)) (u : SectorConfig n) : count (u ∘ π)=count u :=
    twoHoleCountMajorant_perm l x y (fun i => (u i).1) π
  have realForm := mixed l hl ((le_max_left ..).trans hL) Γ (n:=n) (by dsimp [n]; omega) green η hr ra
  have loc : site+v ∈ closedBall c a ∪ closedBall R a := by
    rcases which with h|h
    · left; simpa [h,mem_closedBall,dist_eq_norm] using hv.le
    · right; simpa [h,mem_closedBall,dist_eq_norm] using hv.le
  let momentBound := t.totalBound m s (Γ.twoColumnFieldMeasure hn wide x y (δ/l))
  have coeff : max (1/2:ℝ) ((2*(Z+ζ))^2+σ) ≤ T₀ := by
    apply max_le_max_left
    apply add_le_add_left
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (add_nonneg (twoHoleSiteCharge_nonneg ..) (twoHoleSiteCharge_nonneg ..)))
    exact mul_le_mul_of_nonneg_left (add_le_add (twoHoleSiteCharge_le_q ..) (twoHoleSiteCharge_le_q ..)) (by norm_num)
  have cap b : ENNReal.ofReal (∫ z, q b z) ≤ ENNReal.ofReal T₀*(ENNReal.ofReal T₁*momentBound) := by
    let E := Γ.fieldChartShiftedEnergy hn green c R Z ζ σ cut (g b)
    have ene : ENNReal.ofReal (∫ z, q b z) ≤ ENNReal.ofReal E := by
      exact ENNReal.ofReal_le_ofReal (Γ.fieldCutoffQuadratic_integral hn green c R σ cut (g b) (G b)
        (t.spectatorCutoff_perm b _ _ _ field count one pm ps) gx gy).2
    -- In the kinetic bound the field of the ions at the fixed point is a constant.
    let m₀ := rep S _ (fieldComponent_smooth (n:=n) Γ.cell.green_eq η (fun _ => ion (site+v)) (site+v) k)
    let momentBound₀ := t.totalBound (fun w : Euclid 6 × TwoColumnIndex n => m₀ w.2.2.2.2)
      (fun w => count w.2.2.2.2) (Γ.twoColumnFieldMeasure hn wide x y (δ/l))
    let E₀ := Γ.fieldChartShiftedEnergy hn green c R Z ζ σ cut
      (t.spectatorCutoff b x y (δ/l) m₀ count one)
    let c₀ := max (1/2:ℝ) ((2*(Z+ζ))^2+σ)
    have hShiftedEnergyBound : ENNReal.ofReal E₀ ≤ ENNReal.ofReal c₀*(ENNReal.ofReal T₁*momentBound₀) := by
      exact cost l ((le_max_right ..).trans hL) hl M Γ hn green c R (site+v) (ion (site+v)) loc k Z ζ σ
        (twoHoleSiteCharge_nonneg ..) (twoHoleSiteCharge_nonneg ..) cut wide A hA gx gy ht hd t b
    have eqm : m₀ = field := by apply ContinuousMap.ext; intro z; rfl
    have eqg : t.spectatorCutoff b x y (δ/l) m₀ count one = g b :=
      congrArg (fun f => t.spectatorCutoff b x y (δ/l) f count one) eqm
    have eqE : E₀ = E := congrArg (fun f => Γ.fieldChartShiftedEnergy hn green c R Z ζ σ cut f) eqg
    have hMomentEq : momentBound₀ = momentBound :=
      congrArg (fun f : Rep n => t.totalBound (fun w : Euclid 6 × TwoColumnIndex n => f w.2.2.2.2)
        (fun w => count w.2.2.2.2) (Γ.twoColumnFieldMeasure hn wide x y (δ/l))) eqm
    rw [eqE,hMomentEq] at hShiftedEnergyBound
    exact ene.trans (hShiftedEnergyBound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal coeff) _))
  have scale : (T:ℝ≥0∞)*momentBound = ENNReal.ofReal C*(ENNReal.ofReal T₀*(ENNReal.ofReal T₁*momentBound)) := by
    rw [coeT,ENNReal.ofReal_mul hC,ENNReal.ofReal_mul p₀]
    ac_rfl
  have pair := Γ.twoColumn_shifted_pair_of_bound hn green c R σ cut (div_pos hδ hlpos) hC gx gy sx sy field count
    (first (fieldComponent_smooth Γ.cell.green_eq η (fun _ => ion (site+v)) (site+v) k)) (first (countSmooth S l x y n)) one pm ps t (ENNReal.ofReal T₀*(ENNReal.ofReal T₁*momentBound)) realForm.1
    (fun u w uadm wadm z near => by
      let Q (f : ColumnSpace' S n) := Γ.twoHoleRegularForm (n:=n) (by dsimp [n]; omega) green x y Z ζ z.1 z.2 f+σ*‖f‖^2
      let P (symbol : TwoColumnIndex n → ℝ) := let f := fun p : TwoColumnIndex n => (symbol p:ℂ)*(conj (u p)*w p)
        Integrable f (twoTagColumnMeasure S n) ∧ ‖∫ p, f p ∂twoTagColumnMeasure S n‖ ≤ C*(Real.sqrt (Q u)*Real.sqrt (Q w))
      let read (site' : Phys) (p : TwoColumnIndex n) := restoredVector M l hl Γ.cell.green η site' p.2.2.2 v k
      have er : (fun p : TwoColumnIndex n => field p.2.2.2) = read site := funext fun _ => rfl
      change P (fun p : TwoColumnIndex n => field p.2.2.2)
      rw [er]
      exact at_chosen_site (fun o => P (read o)) which (realForm.2 u w uadm wadm v v hv hv z near k)) cap
  exact pair.trans_eq scale.symm

end ThermalCrystals.Ground

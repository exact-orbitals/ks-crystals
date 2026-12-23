module

public import ThermalCrystals.Ground.AngularSupportedFibre

/-! # Bochner L² slicing for the physical transverse chart -/

@[expose] public noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity.TransverseDomain
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [TopologicalSpace.SeparableSpace B]
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure (Phys × Phys))

/-- The primary and transverse coordinates can be separated in the Bochner
square-integrable form norm. The resulting pair of representatives agrees with
the original joint function almost everywhere in each variable. -/
theorem exists_curry_L2 {u : Phys × Phys → B} (mem : MemLp u 2 volP) :
    ∃ q : Lp (Lp B 2 volY) 2 volY, ∀ᵐ x ∂volY, ⇑(q x) =ᵐ[volY] fun y => u (x,y) := by
  classical
  let f := mem.aestronglyMeasurable.mk u
  have hf : StronglyMeasurable f := mem.aestronglyMeasurable.stronglyMeasurable_mk
  have mf := mem.ae_eq mem.aestronglyMeasurable.ae_eq_mk
  have ms (x : Phys) : StronglyMeasurable (fun y => f (x,y)) := hf.comp_measurable measurable_prodMk_left
  let A : Set Phys := {x | MemLp (fun y => f (x,y)) 2 volY}
  have int_m (a : Phys × Phys → B) (ma : StronglyMeasurable a) :
      Measurable (fun x : Phys => ∫⁻ y, ‖a (x,y)‖ₑ^2) :=
    (ma.eNorm.pow_const 2).lintegral_prod_right'
  have Aeq : A = {x | (∫⁻ y, ‖f (x,y)‖ₑ^2)<⊤} :=
    Set.ext fun x => memLp_two_iff_lintegral (ms x).aestronglyMeasurable
  have mA : MeasurableSet A := Aeq ▸ measurableSet_lt (int_m f hf) measurable_const
  let F (x : Phys) : Lp B 2 volY := if h : x∈A then h.toLp _ else 0
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : MeasurableSpace (Lp B 2 volY) := borel _
  have : BorelSpace (Lp B 2 volY) := ⟨rfl⟩
  have sm : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    apply measurable_of_dist
    intro b
    let I := fun x : Phys => ∫⁻ y, ‖f (x,y)-b y‖ₑ^2
    have mI : Measurable I := int_m (fun p => f p-b p.2) (hf.sub ((Lp.stronglyMeasurable b).comp_measurable measurable_snd))
    let d := fun x => Real.sqrt (I x).toReal
    have md : Measurable d := mI.ennreal_toReal.sqrt
    have eqn : (fun x => dist (F x) b) = A.piecewise d (fun _ => ‖b‖) := by
      funext x
      by_cases hx : x∈A
      · have p : MemLp (fun y => f (x,y)) 2 volY := hx
        have e := lintegral_enorm_sq_eq (p.sub (Lp.memLp b))
        rw [MemLp.toLp_sub p (Lp.memLp b),Lp.toLp_coeFn] at e
        rw [piecewise_eq_of_mem _ _ _ hx,dist_eq_norm]
        change ‖(if h : x∈A then h.toLp _ else 0)-b‖=Real.sqrt (I x).toReal
        rw [dite_eq_left hx]
        change ‖p.toLp _ - b‖=Real.sqrt (∫⁻ y, ‖f (x,y)-b y‖ₑ^2).toReal
        rw [show (∫⁻ y, ‖f (x,y)-b y‖ₑ^2)=_ from e,ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
      · simp [F,hx]
    rw [eqn]
    exact Measurable.piecewise mA md measurable_const
  have fin := (memLp_two_iff_lintegral hf.aestronglyMeasurable).mp mf
  change (∫⁻ p, ‖f p‖ₑ^2 ∂(volume.prod volume)) < ⊤ at fin
  rw [lintegral_prod _ (hf.eNorm.pow_const 2).aemeasurable] at fin
  have good : ∀ᵐ x ∂volY, x∈A := Aeq ▸ ae_lt_top (int_m f hf) fin.ne
  have normid : ∀ᵐ x ∂volY, ‖F x‖ₑ^2 = ∫⁻ y, ‖f (x,y)‖ₑ^2 := by
    filter_upwards [good] with x hx
    have p : MemLp (fun y => f (x,y)) 2 volY := hx
    rw [show F x=p.toLp _ from dite_eq_left hx,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
    exact (lintegral_enorm_sq_eq p).symm
  have Fm : MemLp F 2 volY := (memLp_two_iff_lintegral sm.aestronglyMeasurable).mpr ((lintegral_congr_ae normid).trans_lt fin)
  refine ⟨Fm.toLp F,?_⟩
  have old : ∀ᵐ x ∂volY, (fun y => u (x,y)) =ᵐ[volY] fun y => f (x,y) :=
    Measure.ae_ae_of_ae_prod (μ:=volY) (ν:=volY) (p:=fun z => u z=f z) mem.aestronglyMeasurable.ae_eq_mk
  filter_upwards [Fm.coeFn_toLp,good,old] with x hx g eqn
  have p : MemLp (fun y => f (x,y)) 2 volY := g
  rw [hx,show F x=p.toLp _ from dite_eq_left g]
  exact p.coeFn_toLp.trans eqn.symm

end ThermalCrystals.Ground.ColumnRegularity.TransverseDomain

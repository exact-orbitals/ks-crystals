import ThermalCrystals.Ground.GenericAngularGaugedFibre

/-! # Absolute integrability in the physical y-gauged equation -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary
open private gauge_joint_mem from ThermalCrystals.Ground.GenericAngularGaugedFibre
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private twoColumn_original_pole_L2 from ThermalCrystals.Ground.GenericAngularGroundGraphIntegrable
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)

private theorem add_centres_preserving (c R : Phys) : MeasurePreserving (fun p : P => (p.1+c,p.2+R)) μ μ :=
  (measurePreserving_add_right volume c).prod (measurePreserving_add_right volume R)

private theorem dir_prod_top (i : Fin 3) : MemLp (fun p : P => cuspDirection i p.2) ∞ μ := by
  have sm : Measurable (fun p : P => cuspDirection i p.2) :=
    ((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).continuous.measurable.div continuous_norm.measurable).comp measurable_snd
  refine memLp_top_of_bound sm.aestronglyMeasurable 1 (.of_forall fun p => ?_)
  change ‖p.2 i / ‖p.2‖‖≤1
  rw [Real.norm_eq_abs,abs_div,abs_norm]
  by_cases h : p.2=0
  · simp [h]
  exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le p.2 i)

set_option maxHeartbeats 650000 in
/-- On the displaced physical chart the original y-gauged column has six
separately square-integrable tagged, rest, pole, drift and mass terms after
multiplying by the local cutoff. Their mixed pairings with any joint L² test
are absolutely integrable and sum to zero for the physical signed equation. -/
theorem twoColumn_yGauge_product_integrable (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (Z ζ : ℝ)
    (cut : FieldTagCutoffs S) (T : K →L[ℂ] K) (w : P → K) (mw : MemLp w 2 μ) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let xy := fun x y => (X+greenProjection S x,Y+greenProjection S y)
    let f := fun x y => Γ.twoColumn hn (xy x y)
    let d := fun x (j : Fin 3) y => Γ.twoColumnGradSecond hn j (xy x y)
    let dd := fun x (j t : Fin 3) y => Γ.twoLevelColumn hn (fun k => hardySectorGradient S
      (hardySectorGradient S (Γ.cell.ψ k) (tagSlotSecond (n:=N-2) (by omega)) j) (tagSlotSecond (n:=N-2) (by omega)) t) (xy x y)
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let loc := fun (v : P → K) z => m z • T (v z)
    let gw := fun (v : P → K) => loc (fun z => cuspGauge ζ z.2 • v z)
    let kx := gw fun z => Γ.twoTagKinFirst hn (xy z.1 z.2)
    let px := gw fun z => (Z/‖z.1‖) • f z.1 z.2
    let ky := loc fun z => (-(1/2):ℝ) • ∑ i, cuspGaugeDD ζ (f z.1) (d z.1) (dd z.1) i i z.2
    let drift := loc fun z => ζ • ∑ i, cuspDirection i z.2 • cuspGaugeD ζ (f z.1) (d z.1) i z.2
    let mass := gw fun z => (ζ^2/2) • f z.1 z.2
    let rest := gw (Γ.twoHoleRestGraph hn X Y Z ζ)
    (∀ v ∈ ({kx,px,ky,drift,mass,rest} : Set (P → K)), MemLp v 2 μ ∧
      Integrable (fun z => ⟪w z,v z⟫_ℂ) μ) ∧
      (∫ z, ⟪w z,kx z⟫_ℂ) - (∫ z, ⟪w z,px z⟫_ℂ) + (∫ z, ⟪w z,ky z⟫_ℂ) +
      (∫ z, ⟪w z,drift z⟫_ℂ) - (∫ z, ⟪w z,mass z⟫_ℂ) + (∫ z, ⟪w z,rest z⟫_ℂ) = 0 := by
  classical
  intro X Y xy f d dd m loc gw kx px ky drift mass rest
  obtain ⟨B,hB⟩ := cut.cy.isBounded.subset_closedBall R
  have zout (p : P) (h : B<‖p.2‖) : m p=0 := by
    apply mul_eq_zero_of_right
    apply image_eq_zero_of_notMem_tsupport
    intro s
    have a := mem_closedBall.mp (hB s)
    simp only [dist_eq_norm,add_sub_cancel_right,not_le.mpr h] at a
  have bound (v : P → K) (mv : MemLp (fun p => m p • v p) 2 μ) : MemLp (gw v) 2 μ := by
    have g := gauge_joint_mem ζ B (T.comp_memLp' mv) (.of_forall fun p hp => by simp [zout p hp])
    exact g.ae_eq (.of_forall fun p => by
      simp only [gw,loc,Function.comp_def,T.map_smul_of_tower]
      rw [smul_comm])
  have point (p : P) : (greenProjection S (p.1+c),greenProjection S (p.2+R)) = xy p.1 p.2 := by
    simp only [xy,X,Y,greenProjection_add,add_comm]
  have lift (v : Cell × Cell → K) (mv : MemLp v 2 ((cellMeasure S).prod (cellMeasure S))) :
      MemLp (gw fun z => v (xy z.1 z.2)) 2 μ := by
    apply bound
    have a := (twoTagChartLift_memLp S cut.b cut.d cut.sx.continuous cut.sy.continuous cut.cx cut.cy cut.ix cut.iy mv).comp_measurePreserving
      (add_centres_preserving c R)
    exact a.ae_eq (.of_forall fun p => congrArg (fun t => m p • v t) (point p))
  have mkx : MemLp kx 2 μ := lift _ (Γ.twoLevelColumn_memLp hn _)
  have gf : MemLp (gw fun z => f z.1 z.2) 2 μ := lift _ (Γ.twoColumn_memLp hn)
  have gd (j : Fin 3) : MemLp (gw fun z => d z.1 j z.2) 2 μ := lift _ (Γ.twoColumnGradSecond_memLp hn j)
  have mpx : MemLp px 2 μ := by
    apply bound
    have a := ((twoColumn_original_pole_L2 Γ hn cut c R).1.const_smul Z).comp_measurePreserving (add_centres_preserving c R)
    apply a.ae_eq (.of_forall fun p => ?_)
    change Z • (‖p.1+c-c‖⁻¹ • (m p • Γ.twoColumn hn (greenProjection S (p.1+c),greenProjection S (p.2+R)))) =
      m p • ((Z/‖p.1‖) • Γ.twoColumn hn (xy p.1 p.2))
    rw [point,add_sub_cancel_right,div_eq_mul_inv]
    module
  have mmass : MemLp mass 2 μ := (gf.const_smul (ζ^2/2)).ae_eq (.of_forall fun p => by
    simp only [mass,gw,loc,Pi.smul_apply,T.map_smul_of_tower]
    module)
  have mdr (i : Fin 3) : MemLp (loc fun z => cuspDirection i z.2 • cuspGaugeD ζ (f z.1) (d z.1) i z.2) 2 μ := by
    let e := dir_prod_top i
    have h := e.smul (r:=2) (((e.const_mul ζ).smul (r:=2) gf).add (gd i))
    apply h.ae_eq (.of_forall fun p => ?_)
    change cuspDirection i p.2 • ((ζ*cuspDirection i p.2) • (m p • T (cuspGauge ζ p.2 • f p.1 p.2)) +
      m p • T (cuspGauge ζ p.2 • d p.1 i p.2)) = m p • T (cuspDirection i p.2 • cuspGaugeD ζ (f p.1) (d p.1) i p.2)
    simp only [cuspGaugeD,T.map_smul_of_tower,map_add,smul_add]
    module
  have md : MemLp drift 2 μ := by
    have h := (memLp_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => mdr i).const_smul ζ
    apply h.ae_eq (.of_forall fun p => ?_)
    simp only [drift,loc,Pi.smul_apply,T.map_smul_of_tower,map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by module
  have mr : MemLp rest 2 μ := by
    apply bound
    let result := Γ.twoColumn_original_product_integrable hn cut c R Z ζ (fun _ => 0) (MemLp.zero)
    let r := fun z : P => (cut.χ z.1*cut.η z.2) • Γ.twoHoleRestGraph hn X Y Z ζ (z.1-c,z.2-R)
    have rr : MemLp r 2 μ := (result.1 r (by simp [r,X,Y])).1
    apply (rr.comp_measurePreserving (add_centres_preserving c R)).ae_eq (.of_forall fun p => ?_)
    simp only [r,m,Function.comp_def,add_sub_cancel_right]
  have eq : ∀ᵐ z ∂μ, kx z-px z+ky z+drift z-mass z+rest z=0 := by
    filter_upwards [Γ.twoColumn_yGauge_graph hn X Y] with z h
    have ez := h Z ζ
    change cuspGauge ζ z.2 • (Γ.twoTagKinFirst hn (xy z.1 z.2) - (Z/‖z.1‖) • f z.1 z.2) +
      ((-(1/2):ℝ) • (∑ j, cuspGaugeDD ζ (f z.1) (d z.1) (dd z.1) j j z.2) +
       ζ • (∑ j, cuspDirection j z.2 • cuspGaugeD ζ (f z.1) (d z.1) j z.2) -
       (ζ^2/2) • (cuspGauge ζ z.2 • f z.1 z.2)) +
      cuspGauge ζ z.2 • Γ.twoHoleRestGraph hn X Y Z ζ z=0 at ez
    have e := congrArg (fun t : K => m z • T t) ez
    simp only [loc,gw,kx,px,ky,drift,mass,rest,smul_sub,T.map_smul_of_tower,map_add,map_sub,smul_add,map_zero,smul_zero] at e ⊢
    linear_combination (norm := module) e
  have mk : MemLp ky 2 μ := ((((mpx.sub mkx).sub md).add mmass).sub mr).ae_eq (eq.mono fun p e => by
    change px p-kx p-drift p+mass p-rest p=ky p
    linear_combination (norm := abel) -e)
  have I (v : P → K) (mv : MemLp v 2 μ) : Integrable (fun z => ⟪w z,v z⟫_ℂ) μ := by
    apply (L2.integrable_inner (𝕜:=ℂ) (mw.toLp w) (mv.toLp v)).congr
    filter_upwards [mw.coeFn_toLp,mv.coeFn_toLp] with z e f
    rw [e,f]
  refine ⟨?_,?_⟩
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro v (rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first | exact ⟨mkx,I _ mkx⟩ | exact ⟨mpx,I _ mpx⟩ | exact ⟨mk,I _ mk⟩ |
      exact ⟨md,I _ md⟩ | exact ⟨mmass,I _ mmass⟩ | exact ⟨mr,I _ mr⟩
  let pair := fun (v : P → K) z => ⟪w z,v z⟫_ℂ
  have a : Integrable (fun z => pair kx z-pair px z) μ := (I _ mkx).sub (I _ mpx)
  have b : Integrable (fun z => pair kx z-pair px z+pair ky z) μ := a.add (I _ mk)
  have c₁ : Integrable (fun z => pair kx z-pair px z+pair ky z+pair drift z) μ := b.add (I _ md)
  have d₁ : Integrable (fun z => pair kx z-pair px z+pair ky z+pair drift z-pair mass z) μ := c₁.sub (I _ mmass)
  have z : (∫ z, pair kx z-pair px z+pair ky z+pair drift z-pair mass z+pair rest z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [eq] with p e
    change ⟪w p,kx p⟫_ℂ-⟪w p,px p⟫_ℂ+⟪w p,ky p⟫_ℂ+⟪w p,drift p⟫_ℂ-⟪w p,mass p⟫_ℂ+⟪w p,rest p⟫_ℂ=0
    simpa only [inner_add_right,inner_sub_right,inner_zero_right] using congrArg (inner ℂ (w p)) e
  rw [integral_add d₁ (I _ mr),integral_sub c₁ (I _ mmass),integral_add b (I _ md),
    integral_add a (I _ mk),integral_sub (I _ mkx) (I _ mpx)] at z
  exact z

end GroundCell
end ThermalCrystals.Ground

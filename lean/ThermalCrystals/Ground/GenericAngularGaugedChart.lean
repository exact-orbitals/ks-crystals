import ThermalCrystals.Ground.GenericAngularGaugedFibre
import ThermalCrystals.Ground.GenericMultiplierSiteCharge

/-! # Both physical displacement coordinates of the gauged ground column -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain PhysicalBoundary
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "n" => M.q*l^3-2
local notation "K" => ColumnSpace' S n
local notation "μ" => (volume : Measure Phys)
local notation "H" => (Lp K 2 μ)
attribute [local irreducible] graph supported embed
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- The physical ground column in the three-dimensional x chart with its full
transverse Hilbert fibre. Both tag variables are displacements from the physical
pole centres. The y gauge uses the actual second-site charge and all six
components are identified with the translated sector gradients and cutoff terms. -/
theorem twoColumn_gauged_physical_chart (Γ : GroundCell M l hl) (hn : 2≤M.q*l^3) (c R : Phys)
    {δ : ℝ} (hδ : 0<δ) {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E)
    (range : ∀ v, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ v ↔ ∃ q, E q=v)
    (cut : FieldTagCutoffs S) {Y : Set Phys} (mY : MeasurableSet Y)
    (inside : ∀ y, y+R∈tsupport cut.η → y∈Y) :
    let T := twoHoleSmoothMask S n (greenProjection S c) (greenProjection S R) δ
    let ζ := twoHoleSiteCharge M l hl (greenProjection S R)
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let dx := fun i p => twoTagChartLift S (fun x => gradient cut.χ x i) cut.η (Γ.twoColumn hn) p +
      twoTagChartLift S cut.χ cut.η (Γ.twoColumnGradFirst hn i) p
    ∃ w : GraphColumn E mY, ∃ D : Fin 3 → Lp H 2 μ,
      HasHilbertWeakGradient (lpValue (B:=H) (graphColumnKinetic E inj mY w)) (fun i => lpValue (B:=H) (D i)) ∧
      ∀ᵐ x ∂μ,
        (lpValue (B:=K) (graphColumnValue E mY w x) =ᵐ[μ] fun y => cuspGauge ζ y • f (x+c) y) ∧
        (∀ i, lpValue (B:=K) (graphColumnDy E mY w i x) =ᵐ[μ] cuspGaugeD ζ (f (x+c)) (dy (x+c)) i) ∧
        ∀ i, lpValue (B:=K) (lpValue (B:=H) (D i) x) =ᵐ[μ]
          fun y => cuspGauge ζ y • T (dx i (x+c,y+R)) := by
  intro T ζ f dy dx
  let A := Γ.twoColumn_yGauge_supported hn (greenProjection S c) (greenProjection S R) R hδ ζ E inj range cut mY inside
  let w := A.choose
  have aw := A.choose_spec
  let U := graphColumnKinetic E inj mY w
  have ev := graphColumnKinetic_ae E inj mY w
  have B := Γ.twoColumn_yGauge_first_gradient hn R ζ cut T U (by
    filter_upwards [aw,ev] with x e h
    exact h ▸ e.1)
  let D := B.choose
  have db := B.choose_spec
  let shift := measurePreserving_add_right μ c
  let w' : GraphColumn E mY := Lp.compMeasurePreserving (·+c) shift w
  let D' (i : Fin 3) : Lp H 2 μ := Lp.compMeasurePreserving (·+c) shift (D i)
  have wr : lpValue (B:=graph (embed E mY)) w' =ᵐ[μ] fun x => lpValue (B:=graph (embed E mY)) w (x+c) :=
    Lp.coeFn_compMeasurePreserving w shift
  have dr (i : Fin 3) : lpValue (B:=H) (D' i) =ᵐ[μ] fun x => lpValue (B:=H) (D i) (x+c) :=
    Lp.coeFn_compMeasurePreserving (D i) shift
  have ke : lpValue (B:=H) (graphColumnKinetic E inj mY w') =ᵐ[μ] fun x => lpValue (B:=H) U (x+c) := by
    filter_upwards [graphColumnKinetic_ae E inj mY w',wr,shift.quasiMeasurePreserving.ae ev] with x h e v
    exact (h.trans (congrArg (fun t : graph (embed E mY) => embed E mY t.val.fst) e)).trans (Eq.symm v)
  refine ⟨w',D',chartWeakGradient_congr_ae (weakGradient_translate c db.1)
    (Filter.EventuallyEq.symm ke) (fun i => Filter.EventuallyEq.symm (dr i)),?_⟩
  have dd := ae_all_iff.mpr db.2
  filter_upwards [wr,ae_all_iff.mpr dr,shift.quasiMeasurePreserving.ae aw,shift.quasiMeasurePreserving.ae dd] with x wh dh hv hd
  have val := congrArg (fun t : graph (embed E mY) => embed E mY t.val.fst) wh
  have der (i : Fin 3) := congrArg (fun t : graph (embed E mY) => t.val.snd i) wh
  change graphColumnValue E mY w' x = graphColumnValue E mY w (x+c) at val
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · rw [val]
    exact hv.1
  · have eqn : graphColumnDy E mY w' i x=graphColumnDy E mY w i (x+c) := der i
    rw [eqn]
    exact hv.2 i
  · exact dh i ▸ hd i

end GroundCell
end ThermalCrystals.Ground

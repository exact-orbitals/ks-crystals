import ThermalCrystals.Ground.GenericAngularGaugedExterior
import ThermalCrystals.Ground.GenericAngularExteriorPlateau
import ThermalCrystals.Ground.GenericTwoTagExteriorColumn

/-! # Vanishing of the exterior source for the physical narrow squared test -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary GateKinetic
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nspec" => M.q*l^3-2
local notation "K" => ColumnSpace' S nspec
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)

/-- A local L² joint test under a squared narrow C¹ spectator mask pairs the
complete x,y-dependent form with Γ's wide-cutoff column exactly. The expression
is integrable and agrees with the actual rest term of the y-gauged product
equation. The ordinary pointwise plateau is the only compatibility needed
between the wide cutoff and the inner field or unweighted mask. -/
theorem twoColumn_yGauge_squared_form (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (Z ζ δ : ℝ)
    (green : GreenLocalRepresentative S Γ.cell.green) (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    {b : Rep nspec} (B : FirstDerivatives S b) (sym : ∀ (π : Equiv.Perm (Fin nspec)) q, b (q ∘ π)=b q)
    (plateau : ∀ q, twoHoleSmoothRep nspec (greenProjection S c) (greenProjection S R) δ q*b q=b q)
    (w : P → K) (mw : MemLp w 2 μ)
    (hw : ∀ᵐ z ∂μ, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ (w z)) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let T := twoHoleSmoothMask S nspec X Y δ
    let J := twoHoleColumnMult S b
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let F := fun z : P => Γ.twoColumn hn (X+greenProjection S z.1,Y+greenProjection S z.2)
    let rest := fun z : P => m z • T (cuspGauge ζ z.2 • Γ.twoHoleRestGraph hn X Y Z ζ z)
    let q := fun z : P => (m z*cuspGauge ζ z.2 : ℝ) • conj
      (Γ.twoHoleRegularFormPair (n:=nspec) (by omega) green X Y Z ζ z.1 z.2 (T (F z)) (J (J (w z))))
    q =ᵐ[μ] (fun z => ⟪J (J (w z)),rest z⟫_ℂ) ∧ Integrable q μ ∧
      (∫ z, q z) = ∫ z, ⟪J (J (w z)),rest z⟫_ℂ := by
  intro X Y T J m F rest q
  let g := twoHoleSmoothRep nspec X Y δ
  have jsquare : ∀ᵐ z ∂μ, TwoHoleFormDomain X Y δ (J (J (w z))) :=
    hw.mono fun z h => (h.mult B sym).mult B sym
  have fix (v : K) : T (J v)=J v := by
    apply Lp.ext
    filter_upwards [twoHoleSmoothMask_coe S nspec X Y δ (J v),twoHoleColumnMult_ae b v] with p h e
    have z : (twoHoleSmooth X Y δ nspec p : ℂ)*(b p.2.2.2:ℂ) = b p.2.2.2 := by exact_mod_cast plateau p.2.2.2
    change (twoHoleSmoothMask S nspec X Y δ (J v)) p=(J v) p
    change (J v) p=_ at e
    rw [h,e,←mul_assoc,z]
  have base := Γ.twoColumn_yGauge_exterior_form hn c R Z ζ δ green cut ix iy (fun z => J (J (w z)))
    (J.comp_memLp' (J.comp_memLp' mw)) jsquare
  obtain ⟨u,eu⟩ := Γ.exists_twoColumnSpectatorGraph hn X Y
  have hdom : ∀ᵐ z ∂μ, TwoHoleFormDomain X Y 0 (F z) := by
    filter_upwards [ae_twoHoleChart S X Y eu] with z e
    let p := (X+greenProjection S z.1,Y+greenProjection S z.2)
    have goal := twoHoleExteriorEmbed_domain (u p)
    have ev : twoHoleExteriorEmbed S nspec X Y 0 (u p)=F z := congrArg (fun j : ExteriorTagJet S nspec => j none) e
    rwa [ev] at goal
  have eqn : q =ᵐ[μ] (fun z => ⟪J (J (w z)),rest z⟫_ℂ) := by
    filter_upwards [base.1,hdom,hw] with z hz hu hv
    have form := Γ.twoHoleRegularFormPair_squared_plateau (n:=nspec) (by omega) green X Y Z ζ z.1 z.2
      (twoHoleSmoothFirstDerivatives S nspec X Y δ) B plateau hu.memH1 hv.memH1
    dsimp only at form
    rw [twoHoleColumnMult_smoothRep] at form
    change (m z*cuspGauge ζ z.2) • conj (Γ.twoHoleRegularFormPair _ green X Y Z ζ z.1 z.2 (T (F z)) (J (J (w z)))) = _
    change (m z*cuspGauge ζ z.2) • conj (Γ.twoHoleRegularFormPair _ green X Y Z ζ z.1 z.2 (F z) (T (J (J (w z))))) = _ at hz
    rw [fix (J (w z))] at hz
    exact (congrArg (fun v : ℂ => (m z*cuspGauge ζ z.2) • conj v) form).trans hz
  have mrest := base.2.1.congr base.1
  exact ⟨eqn,mrest.congr (Filter.EventuallyEq.symm eqn),integral_congr_ae eqn⟩

/-- The two physical two-hole C¹ cutoffs at reduced radii δ and 2δ satisfy
the plateau needed by the full squared-test exterior equation for every n. -/
theorem smoothMask_inner_plateau (count : ℕ) (c R : Cell) {δ : ℝ} (hδ : 0<δ) (q : SectorConfig count) :
    twoHoleSmoothRep count c R δ q * twoHoleSmoothRep count c R (2*δ) q = twoHoleSmoothRep count c R (2*δ) q := by
  rw [mul_comm]
  exact twoHoleSmooth_padded_mul c R hδ count (0,0,0,q)

end GroundCell
end ThermalCrystals.Ground

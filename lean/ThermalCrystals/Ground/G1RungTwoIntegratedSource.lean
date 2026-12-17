import ThermalCrystals.Ground.G1RungTwoCommonLaws
import ThermalCrystals.Ground.G1RungTwoLogNull
import ThermalCrystals.Ground.G1RungTwoBaseAssembly
import ThermalCrystals.Ground.G1RungTwoCutBudget
import ThermalCrystals.Ground.G1RungTwoPhysicalGuards
import ThermalCrystals.Ground.G1RungTwoLowerSphere
import ThermalCrystals.Ground.G1RungTwoSourceBase

/-! # Direct paired tests on the signed paid projection at physical depth two -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine
open private GroundCell.g1_sphere_gaugedBand_continuous from ThermalCrystals.Ground.G1PhysicalSubcritical

/-- The paid projection agrees with the physical source on the chosen
chart. The unweighted multiplier on the upper tail is integrable by
subtracting finitely many continuous bands from the full integrand. -/
theorem g1_rungTwo_projection_identity {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys)
    (hRc : R ≠ c) {D δ : ℝ} (hD : 0 < D) (sep : ChartSeparated M c D) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∃ L₀ : ℕ,
    ∀ (r s : ℝ), r ≤ L → s ≤ L →
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ L/2 →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (Z ζ o : ℝ) (k : ℕ) (a : Fin (2*k+1)),
    let T := E.g1RungTwoPaidSplit hN g η c R Z ζ o δ k
    ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
      E.twoHolePhysicalSmoothMask c R (2*δ) (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a z) =
        g1CutoffLift k a (twoHoleKappa Z k) (fun _ => 1) (fun _ => 1) T z := by
  obtain ⟨L,hL,L₀,guards⟩ := g1_rungTwo_physical_guards M c R hRc hD sep hδ
  refine ⟨L,hL,L₀,?_⟩
  intro r s hr hs η ρ hη hρ l hl hl₀ E hN g Z ζ o k a T
  filter_upwards [guards r s hr hs η hη hρ l hl hl₀ E hN g ζ k] with z hz hx hy
  obtain ⟨hu,hb,coeff,hT,hf⟩ := hz hx hy
  refine E.g1_rungTwo_source_base_holds hN g η hη c R Z ζ o δ hδ k a z hu
    (.of_forall hb) coeff hf ?_
  let p («ω» : sphere (0 : Phys) 1) := (‖z.1‖ • («ω» : Phys),z.2)
  let A («ω» : sphere (0 : Phys) 1) := E.twoHoleBMultiplier hN g c R (δ/2) (p «ω»).1 z.2
  let F («ω» : sphere (0 : Phys) 1) := A «ω» (E.twoHoleGaugedAngularTail hN c R ζ k (p «ω»))
  let G («ω» : sphere (0 : Phys) 1) := ∑ d ∈ Finset.range k,
    A «ω» (E.g1GaugedBand hN c R ζ d (p «ω»))
  have hg : Continuous G := continuous_finsetSum _ fun d _ =>
    hT.clm_apply (GroundCell.g1_sphere_gaugedBand_continuous E hN c R ζ d z.2 hu)
  have hi : Integrable F sphMeasure := by
    refine (hf.sub (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).congr
      (.of_forall fun «ω» => ?_)
    exact sub_eq_iff_eq_add.mpr (E.g1_BMultiplier_angular_split hN g c R ζ (δ/2) k (p «ω»))
  let J := E.twoHolePhysicalSmoothMask c R (2*δ)
  let P := E.g1RungTwoPaidLower hN g η c R Z ζ o δ k
  have lower := E.g1_rungTwo_lower_sphere hN g η hη c R Z ζ o hδ k a z.2 hu hb coeff hT
  refine ((integrable_Yk_smul ⟨k,a⟩ (J.integrable_comp hi)).add lower).congr
    (.of_forall fun «ω» => ?_)
  change Yk ⟨k,a⟩ «ω» • J (F «ω») + Yk ⟨k,a⟩ «ω» • P (p «ω») = Yk ⟨k,a⟩ «ω» • T (p «ω»)
  rw [← smul_add]
  have e := E.g1_rungTwo_paid_factor_holds η hη c R Z ζ o δ hδ _ (hb «ω»)
    (E.twoHoleGaugedAngularTail hN c R ζ k (p «ω»))
  exact congrArg (Yk ⟨k,a⟩ «ω» • ·) (congrArg (· + P (p «ω»)) e)

end ThermalCrystals.Ground

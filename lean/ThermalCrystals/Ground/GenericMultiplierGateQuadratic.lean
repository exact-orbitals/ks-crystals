import ThermalCrystals.Ground.GenericTwoTagExteriorFieldBudget
import ThermalCrystals.Ground.TwoHoleFormPolarization

/-! # The actual localized shifted form and its exterior columns -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic ColumnEngine
open private gate_pad from ThermalCrystals.Ground.GenericTwoTagExteriorGateTest
open private ae_twoColumnChartEntry from ThermalCrystals.Ground.GenericTwoTagExteriorTrace
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "P" => ColumnIndex' (N-2)
local notation "K" => ColumnSpace' S (N-2)
local notation "X" => ProductChartSpace 6
local notation "μ" => (volume : Measure X)
local notation "ν" => columnMeasure' S (N-2)

/-- The actual tag-localized spectator vector at one physical chart point. -/
def fieldGateVector (Γ : GroundCell M l hl) (hn : 2 ≤ N) (cut : FieldTagCutoffs S)
    (g : Rep (N-2)) (z : X) : K :=
  twoHoleColumnMult S g (jointTagCutoff cut.χ cut.η z • Γ.twoColumn hn (FieldTagCutoffs.pair S z))

theorem fieldGateVector_ae (Γ : GroundCell M l hl) (hn : 2 ≤ N) (cut : FieldTagCutoffs S)
    (g : Rep (N-2)) : ∀ᵐ z ∂μ, ⇑(Γ.fieldGateVector hn cut g z) =ᵐ[ν] fun p =>
      (jointTagCutoff cut.χ cut.η z*g p.2.2.2) • Γ.twoColumnChartEntry hn (z,p) := by
  filter_upwards [ae_twoColumnChartEntry Γ hn] with z hz
  let a := jointTagCutoff cut.χ cut.η z
  let F := Γ.twoColumn hn (FieldTagCutoffs.pair S z)
  filter_upwards [twoHoleColumnMult_ae g (a • F), Lp.coeFn_smul a F, hz] with p m s e
  change twoHoleColumnMult S g (a • F) p = (a*g p.2.2.2) • _
  rw [m,s,Pi.smul_apply,e]
  simp [Complex.real_smul,mul_assoc,mul_left_comm]

/-- The true localized vector is in the exterior form domain at positive radius.
The original unmasked column is used before cutting in the spectator variables. -/
theorem fieldGateVector_domain (Γ : GroundCell M l hl) (hn : 2 ≤ N) (cut : FieldTagCutoffs S)
    (c R : Cell) {δ : ℝ} (hδ : 0 < δ) (g : Rep (N-2)) (G : FirstDerivatives S g)
    (sym : ∀ (π : Equiv.Perm (Fin (N-2))) q, g (q ∘ π) = g q)
    (pad : ∀ p : P, g p.2.2.2*twoHoleSmooth c R δ (N-2) p = g p.2.2.2) :
    ∀ᵐ z ∂μ, TwoHoleFormDomain c R δ (Γ.fieldGateVector hn cut g z) := by
  obtain ⟨q,hq⟩ := Γ.exists_twoColumnSpectatorGraph hn c R
  have hpair := ae_twoHoleChart S 0 0 hq
  simp only [zero_add] at hpair
  filter_upwards [jointTagCoords_preserving.quasiMeasurePreserving.ae hpair] with z rep
  let f := Γ.twoColumn hn (FieldTagCutoffs.pair S z)
  let w := q (FieldTagCutoffs.pair S z)
  have val : twoHoleExteriorEmbed S (N-2) c R 0 w = f :=
    congrArg (fun u : ExteriorTagJet S (N-2) => u none) rep
  have dom := twoHoleExteriorEmbed_domain (twoHoleExteriorCut S (N-2) c R hδ w)
  rw [twoHoleExteriorEmbed_cut,val] at dom
  have acted := dom.mult G sym
  rw [gate_pad S (N-2) c R δ g pad] at acted
  let a := jointTagCutoff cut.χ cut.η z
  change TwoHoleFormDomain c R δ (twoHoleColumnMult S g (a • f))
  rw [ContinuousLinearMap.map_smul_of_tower]
  have h := acted.smul (a:ℂ)
  have e : a • (twoHoleColumnMult S g f) = (a:ℂ) • (twoHoleColumnMult S g f) := RCLike.real_smul_eq_coe_smul a _
  rwa [e]

/-- The actual shifted form evaluated on the tag-localized configuration column. -/
def fieldGateQuadratic (Γ : GroundCell M l hl) (hn : 2 ≤ N) (green : GreenLocalRepresentative S Γ.cell.green)
    (c R : Phys) (σ : ℝ) (cut : FieldTagCutoffs S) (g : Rep (N-2)) (z : X) : ℝ :=
  let x := greenProjection S c
  let y := greenProjection S R
  let v := Γ.fieldGateVector hn cut g z
  Γ.twoHoleRegularForm (n:=N-2) (by omega) green x y (twoHoleSiteCharge M l hl x)
    (twoHoleSiteCharge M l hl y) ((jointTagCoords z).1-c) ((jointTagCoords z).2-R) v + σ*‖v‖^2

/-- The integrated quadratic form here is the shifted form in the original
energy bound, with its nonnegative tag kinetic contribution removed. -/
theorem fieldGateQuadratic_integral (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Phys) (σ : ℝ)
    (cut : FieldTagCutoffs S) (g : Rep (N-2)) (G : FirstDerivatives S g)
    (sym : ∀ (π : Equiv.Perm (Fin (N-2))) q, g (q ∘ π) = g q)
    (gx : ∀ x ∈ tsupport cut.χ, x-c ∈ ball 0 (greenInjectivityRadius S))
    (gy : ∀ y ∈ tsupport cut.η, y-R ∈ ball 0 (greenInjectivityRadius S)) :
    let Z := twoHoleSiteCharge M l hl (greenProjection S c)
    let ζ := twoHoleSiteCharge M l hl (greenProjection S R)
    Integrable (Γ.fieldGateQuadratic hn green c R σ cut g) μ ∧
      (∫ z, Γ.fieldGateQuadratic hn green c R σ cut g z ∂μ) ≤
        Γ.fieldChartShiftedEnergy hn green c R Z ζ σ cut g := by
  intro Z ζ
  let x := greenProjection S c
  let y := greenProjection S R
  let J := twoHoleColumnMult S g
  let F := fun u : Phys × Phys => Γ.twoColumn hn (greenProjection S u.1,greenProjection S u.2)
  let a := fun u : Phys × Phys => cut.χ u.1 * cut.η u.2
  let q := fun u : Phys × Phys => (a u)^2*Γ.twoHoleRegularForm (n:=N-2) (by omega) green x y Z ζ
    (u.1-c) (u.2-R) (J (F u)) + σ*‖J (a u • F u)‖^2
  have eqn : Γ.fieldGateQuadratic hn green c R σ cut g = q ∘ jointTagCoords := by
    funext z
    let u := jointTagCoords z
    let w := J (F u)
    have scale := Γ.twoHoleShiftedForm_smul (n:=N-2) (by omega) green x y σ (u.1-c) (u.2-R) w ((a u):ℂ)
    dsimp only at scale
    change Γ.twoHoleRegularForm _ green x y Z ζ (u.1-c) (u.2-R) (J (a u • F u)) +
      σ*‖J (a u • F u)‖^2 = q u
    change _ = (a u)^2*Γ.twoHoleRegularForm _ green x y Z ζ (u.1-c) (u.2-R) w+σ*‖J (a u • F u)‖^2
    rw [ContinuousLinearMap.map_smul_of_tower]
    rw [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at scale
    change Γ.twoHoleRegularForm _ green x y Z ζ (u.1-c) (u.2-R) (a u • w)+σ*‖a u • w‖^2 = _ at scale
    rw [scale,norm_smul,Real.norm_eq_abs,mul_pow (|a u|),sq_abs]
    change (a u)^2*(_+σ*‖w‖^2) = (a u)^2*_+σ*((a u)^2*‖w‖^2)
    ring
  have iq : Integrable q volume :=
    (Γ.twoColumn_shifted_gate_energy hn green c R Z ζ (twoHoleSiteCharge_nonneg ..)
      (twoHoleSiteCharge_nonneg ..) g G sym cut gx gy σ).1
  rw [eqn]
  refine ⟨jointTagCoords_preserving.integrable_comp_of_integrable iq,?_⟩
  simp only [Function.comp_apply]
  rw [jointTagCoords_preserving.integral_comp jointTagCoords.toHomeomorph.measurableEmbedding q]
  exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

end GroundCell
end ThermalCrystals.Ground

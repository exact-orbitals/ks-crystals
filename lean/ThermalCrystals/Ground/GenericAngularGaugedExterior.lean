import ThermalCrystals.Ground.GenericAngularGaugedProduct
import ThermalCrystals.Ground.GenericTwoTagExteriorFormAction
import ThermalCrystals.Ground.GenericTwoTagExteriorMask

/-! # The integrable physical regular form in the original gauged equation -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)

/-- The complete exterior form on the displaced chart is the physical mixed
matrix element of the actual regular rest graph, even for a varying L² joint
test. The wide spectator cutoff is moved onto the test and preserves its H¹
domain. Absolute integrability follows from the same gauged graph equation. -/
theorem twoColumn_yGauge_exterior_form (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (Z ζ δ : ℝ)
    (green : GreenLocalRepresentative S Γ.cell.green) (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    (w : P → K) (mw : MemLp w 2 μ)
    (hw : ∀ᵐ z ∂μ, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ (w z)) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let T := twoHoleSmoothMask S (N-2) X Y δ
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let F := fun z : P => Γ.twoColumn hn (X+greenProjection S z.1,Y+greenProjection S z.2)
    let rest := fun z : P => m z • T (cuspGauge ζ z.2 • Γ.twoHoleRestGraph hn X Y Z ζ z)
    let a := fun z : P => (m z*cuspGauge ζ z.2 : ℝ) •
      conj (Γ.twoHoleRegularFormPair (n:=N-2) (by omega) green X Y Z ζ z.1 z.2 (F z) (T (w z)))
    a =ᵐ[μ] (fun z => ⟪w z,rest z⟫_ℂ) ∧ Integrable a μ ∧
      (∫ z, a z) = ∫ z, ⟪w z,rest z⟫_ℂ := by
  classical
  intro X Y T m F rest a
  have rr := Γ.twoColumn_yGauge_product_integrable hn c R Z ζ cut T w mw
  have mr : Integrable (fun z => ⟪w z,rest z⟫_ℂ) μ := (rr.1 rest (by simp [rest,X,Y,m])).2
  have s := ae_twoHoleChart S X Y (Γ.twoColumn_regularForm_graph_action hn green)
  have nx : ∀ᵐ z : P ∂μ, z.1≠0 := Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne (0:Phys))
  have ny : ∀ᵐ z : P ∂μ, z.2≠0 := Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Phys))
  have eqn : a =ᵐ[μ] (fun z => ⟪w z,rest z⟫_ℂ) := by
    filter_upwards [s,nx,ny,hw] with z hz hx hy hdom
    by_cases h : m z=0
    · simp [a,rest,h]
    have ax : z.1+c∈tsupport cut.χ := by
      by_contra h'
      exact h (by simp [m,image_eq_zero_of_notMem_tsupport h'])
    have ay : z.2+R∈tsupport cut.η := by
      by_contra h'
      exact h (by simp [m,image_eq_zero_of_notMem_tsupport h'])
    have td := hdom.mult (twoHoleSmoothFirstDerivatives S (N-2) X Y δ) (twoHoleSmoothRep_perm (N-2) X Y δ)
    rw [twoHoleColumnMult_smoothRep] at td
    have raw := hz X Y Z ζ z.1 z.2 rfl (ix z.1 ax) (iy z.2 ay) hx hy (T (w z)) td.memH1
    have adj : T.adjoint=T := (isSelfAdjoint_twoHoleSmoothMask S (N-2) X Y δ).adjoint_eq
    have comm (b : K) : ⟪T (w z),b⟫_ℂ=⟪w z,T b⟫_ℂ := by rw [←adj,T.adjoint_inner_left,adj]
    simp only [a,rest,F,raw,inner_conj_symm,comm,T.map_smul_of_tower,smul_smul]
    let b := T (Γ.twoHoleRestGraph hn X Y Z ζ z)
    let r := m z*cuspGauge ζ z.2
    change r • ⟪w z,b⟫_ℂ = ⟪w z,r • b⟫_ℂ
    exact (inner_smul_real_right (𝕜:=ℂ) (w z) b r).symm.trans
      (congrArg (inner ℂ (w z)) (Complex.coe_smul r b))
  exact ⟨eqn,mr.congr (Filter.EventuallyEq.symm eqn),integral_congr_ae eqn⟩

end GroundCell
end ThermalCrystals.Ground

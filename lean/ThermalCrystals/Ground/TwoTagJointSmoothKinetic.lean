module

public import ThermalCrystals.Ground.AngularTensorKinetic
public import ThermalCrystals.Ground.TwoTagJointSmoothTest

/-! The kinetic equation of the two-tag cusp-gauged column tested against smooth compact joint
functions. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open ColumnRegularity Interacting
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "P" => Phys × Phys
local notation "volP" => (volume : Measure P)

set_option maxHeartbeats 4000000 in
/-- The original once-y-gauged strong kinetic fields give the two ordinary
weak gradient pairings against any smooth compact joint test in the plateau. -/
theorem twoColumn_yGauge_jointSmooth_kinetic (Γ : GroundCell M l hl) (hn : 2 ≤ N) (c R : Phys) (ζ : ℝ)
    (cut : FieldTagCutoffs S) (T : K →L[ℂ] K)
    (w : P → K) (sw : ContDiff ℝ ∞ w) (cw : HasCompactSupport w)
    (plateau : ∀ z : P, w z ≠ 0 →
      (cut.χ =ᶠ[𝓝 (z.1 + c)] fun _ => 1) ∧ (cut.η =ᶠ[𝓝 (z.2 + R)] fun _ => 1)) :
    let ux := fun (i : Fin 3) (z : P) =>
      cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let d := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1 + c)) (d (z.1 + c)) i z.2
    let k := Γ.gaugedTaggedKinetics hn c R ζ cut T
    (2 : ℂ)⁻¹ * (∑ i, ∫ z, ⟪jointSmoothDX w i z, ux i z⟫_ℂ) = ∫ z, ⟪w z, (k z).1⟫_ℂ ∧
    (2 : ℂ)⁻¹ * (∑ i, ∫ z, ⟪jointSmoothDY w i z, uy i z⟫_ℂ) = ∫ z, ⟪w z, (k z).2⟫_ℂ := by
  classical
  intro ux f d uy k
  have tw := jointSmooth_test sw cw
  have norms := Γ.twoColumn_yGauge_joint_H1_norms hn T c R ζ cut
  have prod := Γ.twoColumn_yGauge_product_integrable hn c R 0 ζ cut T w tw.1
  have mx : Integrable (fun z : P => ⟪w z, (k z).1⟫_ℂ) volP := (prod.1 _ (Or.inl rfl)).2
  have my : Integrable (fun z : P => ⟪w z, (k z).2⟫_ℂ) volP := (prod.1 _ (Or.inr (Or.inr (Or.inl rfl)))).2
  let tx := fun z : P => ∑ i : Fin 3, cuspGauge ζ z.2 • Γ.chartXSliceDD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i i z.1
  let dd := Γ.chartYSliceDD hn T R cut.χ cut.η Γ.cell.ψ
  let ty := fun z : P => ∑ i : Fin 3, cuspGaugeDD ζ (f (z.1+c)) (d (z.1+c)) (dd (z.1+c)) i i z.2
  have eqn : ∀ᵐ z : P ∂volP,
      ⟪w z,tx z⟫_ℂ=(-2:ℂ)*⟪w z,(k z).1⟫_ℂ ∧ ⟪w z,ty z⟫_ℂ=(-2:ℂ)*⟪w z,(k z).2⟫_ℂ := by
    filter_upwards [Γ.twoColumn_gauged_plateau_jets hn c R] with z h
    by_cases hz : w z = 0
    · simp [hz]
    obtain ⟨hx, hy⟩ := plateau z hz
    let j := h cut T ζ hx hy
    have e : cut.χ (z.1+c)*cut.η (z.2+R)=1 := by rw [hx.self_of_nhds,hy.self_of_nhds,mul_one]
    constructor
    · have eq : tx z=(-2:ℝ) • (k z).1 := by simpa only [k,gaugedTaggedKinetics,e,one_smul] using j.1
      rw [eq,inner_real_scalar]
      norm_cast
    · have v := j.2.2
      have eq : (k z).2=(-(1/2):ℝ) • ty z := by
        simp only [k,gaugedTaggedKinetics,e,one_smul,T.map_smul_of_tower,map_sum,ty]
        exact congrArg ((-(1/2):ℝ) • ·) (Finset.sum_congr rfl fun i _ => (v i i).symm)
      rw [eq,inner_real_scalar]
      push_cast
      ring
  have ex := Measure.ae_ae_of_ae_prod (μ:=volume) (ν:=volume) (p:=fun z => ⟪w z.swap,tx z.swap⟫_ℂ=(-2:ℂ)*⟪w z.swap,(k z.swap).1⟫_ℂ)
    ((Measure.measurePreserving_swap (μ:=(volume : Measure Phys)) (ν:=(volume : Measure Phys))).quasiMeasurePreserving.ae (eqn.mono fun z h => h.1))
  have ey := Measure.ae_ae_of_ae_prod (μ:=volume) (ν:=volume) (p:=fun z => ⟪w z,ty z⟫_ℂ=(-2:ℂ)*⟪w z,(k z).2⟫_ℂ)
    (eqn.mono fun z h => h.2)
  apply joint_kinetic_of_sections (fun i => jointPair_integrable (tw.2.1 i) (norms.2.1 i))
    (fun i => jointPair_integrable (tw.2.2.1 i) (norms.2.2 i)) mx my
  · filter_upwards [Γ.twoColumn_yGauge_primary_kinetic_test hn T c R ζ cut,ex] with y h e
    have b := tw.2.2.2.1 y
    have t := h (fun x => w (x,y)) (fun i x => jointSmoothDX w i (x,y))
      b.2.1 b.2.2.1 b.2.2.2 (tsupport (fun x => w (x,y))) b.1
      (.of_forall fun x hx => image_eq_zero_of_notMem_tsupport (f := fun x' : Phys => w (x',y)) hx)
    rw [show (∫ x, ⟪w (x,y),tx (x,y)⟫_ℂ) = (-2:ℂ)*∫ x, ⟪w (x,y),(k (x,y)).1⟫_ℂ from
      (integral_congr_ae e).trans (integral_const_mul ..)] at t
    exact t.trans (by ring)
  · filter_upwards [Γ.twoColumn_yGauge_kinetic_test hn T c R ζ cut,ey] with x h e
    have b := tw.2.2.2.2 x
    have t := h (fun y => w (x,y)) (fun i y => jointSmoothDY w i (x,y))
      b.2.1 b.2.2.1 b.2.2.2 (tsupport (fun y => w (x,y))) b.1
      (.of_forall fun y hy => image_eq_zero_of_notMem_tsupport (f := fun y' : Phys => w (x,y')) hy)
    rw [show (∫ y, ⟪w (x,y),ty (x,y)⟫_ℂ) = (-2:ℂ)*∫ y, ⟪w (x,y),(k (x,y)).2⟫_ℂ from
      (integral_congr_ae e).trans (integral_const_mul ..)] at t
    exact t.trans (by ring)

end GroundCell
end ThermalCrystals.Ground

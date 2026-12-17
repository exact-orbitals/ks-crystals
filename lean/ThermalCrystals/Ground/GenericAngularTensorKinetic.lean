import ThermalCrystals.Ground.GenericAngularTagPlateau
import ThermalCrystals.Ground.GenericAngularTensorIntegrals
import ThermalCrystals.Ground.GenericAngularGaugedFirstNorm

/-! # The two tested kinetic forms of the physical y-gauged Γ -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary
open private sectorY from ThermalCrystals.Ground.GenericAngularGroundGaugeSlice
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure P)

/-- The tagged physical kinetic operators of the original y-gauged product
equation, localized after differentiation. -/
def gaugedTaggedKinetics (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (ζ : ℝ)
    (cut : FieldTagCutoffs S) (T : K →L[ℂ] K) (z : P) : K × K :=
  let xy := fun (x y : Phys) => (greenProjection S c+greenProjection S x,greenProjection S R+greenProjection S y)
  let m := cut.χ (z.1+c)*cut.η (z.2+R)
  let f := fun y => Γ.twoColumn hn (xy z.1 y)
  let d := fun j y => Γ.twoColumnGradSecond hn j (xy z.1 y)
  let dd := fun j t y => Γ.twoLevelColumn hn (sectorY hn (sectorY hn Γ.cell.ψ j) t) (xy z.1 y)
  (m • T (cuspGauge ζ z.2 • Γ.twoTagKinFirst hn (xy z.1 z.2)),
    m • T ((-(1/2):ℝ) • ∑ i, cuspGaugeDD ζ f d dd i i z.2))

private theorem inner_real_scalar (r : ℝ) (w u : K) :
    ⟪w,r • u⟫_ℂ=(r:ℂ)*⟪w,u⟫_ℂ :=
  (congrArg (inner ℂ w) (Complex.coe_smul r u).symm).trans (inner_smul_right ..)

/-- The two actual signed kinetic terms are the ordinary first-derivative
forms against a compact tensor. Both tests extend through the physical poles;
the outer spatial cutoffs need only be one near the value of the tensor. -/
theorem twoColumn_yGauge_tensor_kinetic (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (ζ : ℝ)
    (cut : FieldTagCutoffs S) (T : K →L[ℂ] K)
    {φ : Phys → ℂ} (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    {v : Phys → K} {dv : Fin 3 → Phys → K} (mv : MemLp v 2 volY) (mdv : ∀ i, MemLp (dv i) 2 volY)
    (wv : HasHilbertWeakGradient v dv) {s : Set Phys} (cs : IsCompact s) (sv : ∀ᵐ y ∂volY, y∉s → v y=0)
    (px : ∀ x, φ x≠0 → cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1)
    (py : ∀ᵐ y ∂volY, v y≠0 → cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) :
    let w := fun z : P => φ z.1 • v z.2
    let wx := fun (i : Fin 3) (z : P) => fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • v z.2
    let wy := fun (i : Fin 3) (z : P) => φ z.1 • dv i z.2
    let ux := fun (i : Fin 3) (z : P) => cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let d := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1+c)) (d (z.1+c)) i z.2
    let k := Γ.gaugedTaggedKinetics hn c R ζ cut T
    (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wx i z,ux i z⟫_ℂ)=∫ z, ⟪w z,(k z).1⟫_ℂ ∧
    (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wy i z,uy i z⟫_ℂ)=∫ z, ⟪w z,(k z).2⟫_ℂ := by
  classical
  intro w wx wy ux f d uy k
  have tw := jointTensor_test sφ cφ mv mdv wv
  have norms := Γ.twoColumn_yGauge_joint_H1_norms hn T c R ζ cut
  have prod := Γ.twoColumn_yGauge_product_integrable hn c R 0 ζ cut T w tw.1
  have mx : Integrable (fun z : P => ⟪w z,(k z).1⟫_ℂ) volP := (prod.1 _ (Or.inl rfl)).2
  have my : Integrable (fun z : P => ⟪w z,(k z).2⟫_ℂ) volP := (prod.1 _ (Or.inr (Or.inr (Or.inl rfl)))).2
  let tx := fun z : P => ∑ i : Fin 3, cuspGauge ζ z.2 • Γ.chartXSliceDD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i i z.1
  let dd := Γ.chartYSliceDD hn T R cut.χ cut.η Γ.cell.ψ
  let ty := fun z : P => ∑ i : Fin 3, cuspGaugeDD ζ (f (z.1+c)) (d (z.1+c)) (dd (z.1+c)) i i z.2
  have eqn : ∀ᵐ z : P ∂volP,
      ⟪w z,tx z⟫_ℂ=(-2:ℂ)*⟪w z,(k z).1⟫_ℂ ∧ ⟪w z,ty z⟫_ℂ=(-2:ℂ)*⟪w z,(k z).2⟫_ℂ := by
    filter_upwards [Γ.twoColumn_gauged_plateau_jets hn c R,Measure.quasiMeasurePreserving_snd.ae py] with z h yp
    by_cases p : φ z.1=0
    · simp [w,p]
    by_cases q : v z.2=0
    · simp [w,q]
    let hx := px z.1 p
    let hy := yp q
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
    have t := h (fun x => w (x,y)) (fun i x => wx i (x,y)) b.1 b.2.1 b.2.2 (tsupport φ) cφ
      (.of_forall fun x h => by simp [w,image_eq_zero_of_notMem_tsupport h])
    rw [show (∫ x, ⟪w (x,y),tx (x,y)⟫_ℂ) = (-2:ℂ)*∫ x, ⟪w (x,y),(k (x,y)).1⟫_ℂ from
      (integral_congr_ae e).trans (integral_const_mul ..)] at t
    exact t.trans (by ring)
  · filter_upwards [Γ.twoColumn_yGauge_kinetic_test hn T c R ζ cut,ey] with x h e
    have b := tw.2.2.2.2 x
    have t := h (fun y => w (x,y)) (fun i y => wy i (x,y)) b.1 b.2.1 b.2.2 s cs
      (sv.mono fun y z e => by simp [w,z e])
    rw [show (∫ y, ⟪w (x,y),ty (x,y)⟫_ℂ) = (-2:ℂ)*∫ y, ⟪w (x,y),(k (x,y)).2⟫_ℂ from
      (integral_congr_ae e).trans (integral_const_mul ..)] at t
    exact t.trans (by ring)

end GroundCell
end ThermalCrystals.Ground

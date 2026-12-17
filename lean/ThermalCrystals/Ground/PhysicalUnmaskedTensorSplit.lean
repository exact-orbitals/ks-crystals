import ThermalCrystals.Ground.PhysicalGaugedTensorSplit
import ThermalCrystals.Ground.PhysicalGroundFrozenSources

/-! # Frozen form splitting for unrestricted spectator tests -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity ColumnEngine PhysicalBoundary
open private scalar_regular from ThermalCrystals.Ground.PhysicalGaugedTensorSplit
attribute [local instance] InnerProductSpace.complexToReal
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)
local notation "ν" => (volume : Measure Phys)
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2

/-- With an arbitrary form test the regular sector energy splits into the
frozen field, its x-dependent remainder and the scalar shift. All integrals
are absolutely convergent in the original six-dimensional coordinates. -/
theorem unmasked_frozen_tensor_split (Γ : GroundCell M l hl) (hn : 2≤N)
    {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ} {gr : GreenLocalRepresentative S Γ.cell.green}
    {hN : N=ns+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K) (small : b≤a)
    (cut : FieldTagCutoffs S) (U : Lp Q.Carrier 2 μ) (φ : Phys → ℂ) (mφ : MemLp φ 2 ν) (fx : tsupport φ⊆ball 0 b)
    (v₀ : Phys → Q.Carrier) (mv : MemLp v₀ 2 ν) (fy : ∀ᵐ y ∂ν, b≤‖y‖ → v₀ y=0)
    (v : Phys → ColumnSpace' S ns) (ev : (fun y => Q.evaluation (v₀ y)) =ᵐ[ν] v) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    let T := twoHoleSmoothMask S ns X Y δ
    let f := fun z : P => Γ.twoColumn hn (X+greenProjection S z.1,Y+greenProjection S z.2)
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)*cuspGauge ζ z.2
    let q := fun z : P => m z • conj (Γ.twoHoleRegularFormPair hN gr X Y Z ζ z.1 z.2 (T (f z)) (φ z.1 • v z.2))
    let t := fun z : P => φ z.1 • v₀ z.2
    let frozen := fun z : P => inner ℝ (F.op 0 Fin.elim0 z.2 (U z)) (t z)
    let rem := fun z : P => inner ℝ (G.remainder 0 Fin.elim0 z (U z)) (t z)
    let mass := fun z : P => (inner ℂ (Q.evaluation (U z)) (φ z.1 • v z.2)).re
    ((fun z => Q.evaluation (U z)) =ᵐ[μ] fun z => m z • T (f z)) →
    Integrable frozen μ ∧ Integrable rem μ ∧ Integrable mass μ ∧
      (∫ z, (q z).re)=(∫ z, frozen z)+(∫ z, rem z)-C*(∫ z, mass z) := by
  intro X Y Z ζ T f m q t frozen rem mass rep
  have mt : MemLp t 2 μ := jointTensor_memLp mφ mv
  have supp : ∀ᵐ z ∂μ, b≤‖z‖ → t z=0 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae fy] with z h big
    rcases le_max_iff.mp big with hx|hy
    · have outside : z.1∉tsupport φ := fun p => (not_lt_of_ge hx) (mem_ball_zero_iff.mp (fx p))
      simp only [t,image_eq_zero_of_notMem_tsupport outside,zero_smul]
    · simp only [t,h hy,smul_zero]
  have tested : (fun z => Q.evaluation (t z)) =ᵐ[μ] fun z => φ z.1 • v z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ev] with z h
    exact (Q.evaluation.map_smul (φ z.1) (v₀ z.2)).trans (congrArg (φ z.1 • ·) h)
  have eqn : (fun z => (q z).re) =ᵐ[μ] fun z => (Γ.twoHoleRegularFormPair hN gr X Y Z ζ
      z.1 z.2 (Q.evaluation (U z)) (Q.evaluation (t z))).re := by
    filter_upwards [tested,rep] with z hz u
    change Q.evaluation (U z)=m z • T (f z) at u
    change Q.evaluation (t z)=φ z.1 • v z.2 at hz
    rw [u,hz,scalar_regular]
  have em : (fun z => (inner ℂ (Q.evaluation (U z)) (Q.evaluation (t z))).re) =ᵐ[μ] mass :=
    tested.mono fun z h => congrArg (fun p => (inner ℂ (Q.evaluation (U z)) p).re) h
  have split := G.integral_rest_split F small U t (Lp.memLp U) mt supp
  refine ⟨split.2.1,split.2.2.1,split.2.2.2.1.congr em,?_⟩
  rw [integral_congr_ae eqn,←integral_congr_ae em]
  exact split.2.2.2.2

end ThermalCrystals.Ground.GroundCell

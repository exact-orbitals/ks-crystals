import ThermalCrystals.Ground.PhysicalFrozenOperator

/-! # Measurable complex jets of the actual two-hole form on supported transverse columns -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary LiftRegularity

private theorem measurable_jet_components {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    (basis : Module.Basis ι ℝ E) {d : ℕ} (p : Ω → E [×d]→L[ℝ] ℂ)
    (hp : ∀ t : Fin d → E, AEStronglyMeasurable (fun y => p y t) μ) : AEStronglyMeasurable p μ := by
  classical
  let A : (E [×d]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin d → ι) → ℂ) :=
    LinearMap.pi fun j => (ContinuousMultilinearMap.apply ℝ _ ℂ (fun k => basis (j k))).toLinearMap
  have inj : Function.Injective A := by
    intro f g eq
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => basis)
    exact congrFun eq
  let B := A.leftInverse.toContinuousLinearMap
  have base : AEMeasurable (fun y => A (p y)) μ :=
    AEMeasurable.of_eval fun j => (hp (fun k => basis (j k))).aemeasurable
  have out := B.continuous.comp_aestronglyMeasurable base.aestronglyMeasurable
  change AEStronglyMeasurable (fun y => A.leftInverse (A (p y))) μ at out
  simpa only [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)] using out

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
attribute [local instance] InnerProductSpace.complexToReal
local notation "P" => Phys × Phys

private theorem referenceChartPair_I (u v : Q.Carrier) :
    referenceChartPair Q (Complex.I • u) v = (-Complex.I) • referenceChartPair Q u v := by
  funext z
  unfold referenceChartPair
  rw [map_smul]
  simpa only [Complex.conj_I,mul_one,one_smul,Pi.smul_apply,smul_eq_mul] using
    Γ.twoHoleShiftedFormPair_smul hN gr X Y C z.1 z.2 (Q.evaluation u) (Q.evaluation v) Complex.I 1

/-- For rough Bochner representatives the true scalar matrix jets remain measurable in
the second tag. Both complex components are recovered from the physical operator field. -/
theorem PhysicalSecondTagFields.jointJets_measurable (F : PhysicalSecondTagFields Q a D K)
    (G : FullSpectatorFields Q b K) (ba : b≤a) (d : ℕ) {x : Phys} (hx : ‖x‖≤b)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : ∀ y∈Y₀, ‖y‖≤b)
    (u v : Lp Q.Carrier 2 (volume : Measure Phys)) :
    AEStronglyMeasurable (fun y => iteratedFDeriv ℝ d (referenceChartPair Q (u y) (v y)) (x,y))
      (volume.restrict Y₀) := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let basis := e.prod e
  apply measurable_jet_components basis
  intro t
  let op := fun y : Phys => G.op d t (x,y)
  have hop : Continuous op := (G.continuous d t).comp (continuous_const.prodMk continuous_id)
  have eval (w : Lp Q.Carrier 2 (volume : Measure Phys)) :
      AEStronglyMeasurable (fun y => inner ℝ (op y (w y)) (v y)) (volume.restrict Y₀) :=
    by
      have h : Continuous (fun p : (Q.Carrier →L[ℝ] Q.Carrier) × Q.Carrier => p.1 p.2) := by fun_prop
      exact (h.comp_aestronglyMeasurable (hop.aestronglyMeasurable.prodMk
        (Lp.stronglyMeasurable w).aestronglyMeasurable)).inner (Lp.stronglyMeasurable v).aestronglyMeasurable
  let w := Complex.I • u
  have ew := eval w
  have ec := (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (eval u)).add
    ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable ew).mul_const Complex.I)
  apply ec.congr
  filter_upwards [ae_restrict_mem mY, (Lp.coeFn_smul Complex.I u).filter_mono ae_restrict_le] with y hy wy
  have hz : ‖(x,y)‖≤b := by simpa only [Prod.norm_def,max_le_iff] using And.intro hx (cap y hy)
  have h := (F.chart.regular (u y) (v y) (x,y) (hz.trans ba)).of_le (show (d : WithTop ℕ∞)≤∞ by simp)
  have q := G.patch d t (x,y) hz (u y) (v y)
  have qi := G.patch d t (x,y) hz (w y) (v y)
  change inner ℝ (op y (u y)) (v y) = _ at q
  change inner ℝ (op y (w y)) (v y) = _ at qi
  change (((inner ℝ (op y (u y)) (v y) : ℝ):ℂ) + (inner ℝ (op y (w y)) (v y) : ℝ)*Complex.I) = _
  rw [q,qi]
  change w y = Complex.I • u y at wy
  simp only [jointPhysicalJet,wy,referenceChartPair_I,iteratedFDeriv_const_smul_apply h,
    smul_apply,smul_eq_mul,neg_mul,Complex.neg_re,
    Complex.I_mul_re,neg_neg,Complex.re_add_im]

end GroundCell
end ThermalCrystals.Ground

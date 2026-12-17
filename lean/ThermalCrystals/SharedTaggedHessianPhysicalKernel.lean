import ThermalCrystals.SharedTaggedHessianKernelColumns
import ThermalCrystals.SharedTaggedHessianCoulomb
import ThermalCrystals.SharedTaggedHessianFourier

/-! Realize the actual signed tagged Coulomb commutator as strongly summable
physical Fourier columns, at the precise local square cost of its difference. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Tag := Cell × Fin 2
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private abbrev Freq := Fin 3 → ℤ
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

def relocationKernel (S : Lattice) {n : ℕ} (V : SectorConfig (n+1) → ℝ) (g : Mode S) (θ : C(Cell,ℝ))
    (u : FermionSpace S (n+1)) (x : SectorConfig (n+1) × Tag) : ℂ :=
  let old := frozenTag 0 (x.1 ∘ Fin.succ) x.2
  (V x.1-V old : ℝ) * g (x.1 0) * θ x.2.1 * u.val old

theorem relocation_columns (S : Lattice) {n : ℕ} (V : SectorConfig (n+1) → ℝ) (g : Mode S) (θ : C(Cell,ℝ))
    (s : Fin 2) (u : FermionSpace S (n+1)) (U : Set Cell) (hm : MeasurableSet U)
    (supp : ∀ᵐ t ∂spaceSpinMeasure S,t.1∉U → g t=0)
    (joint : MemLp (relocationKernel S V g θ u) 2 ((fermionConfigMeasure S (n+1)).prod (spaceSpinMeasure S)))
    (C : SectorConfig (n+1) → ℝ) (hc : Integrable C (fermionConfigMeasure S (n+1)))
    (cost : ∀ᵐ q ∂fermionConfigMeasure S (n+1), taggedCount U q *
      (∫ t,‖relocationKernel S V g θ u (q,t)‖^2 ∂spaceSpinMeasure S) ≤ C q) :
    ∃ R : Freq → FermionSpace S (n+1), (∀ p z,inner ℂ z (R p)=
      replacementKernel S (cutoffPlaneWave S θ s p) g V z u) ∧
      Summable (fun p => ‖R p‖^2) ∧ ∑' p,‖R p‖^2 ≤ (n+1:ℝ)*∫ q,C q ∂fermionConfigMeasure S (n+1) := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let cfg := fermionConfigMeasure S (n+1)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Tag) 0).symm
  have he : MeasurePreserving e (μ.prod ν) cfg := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have head := Measure.quasiMeasurePreserving_fst.comp he.symm.quasiMeasurePreserving
  have hs : ∀ᵐ q ∂cfg, (q 0).1∉U → ∀ᵐ t ∂μ,relocationKernel S V g θ u (q,t)=0 := by
    filter_upwards [head.ae supp] with q hq
    intro h
    exact .of_forall fun t => by simp [relocationKernel,(show (q 0).1∉U → g (q 0)=0 from hq) h]
  obtain ⟨R,reads,eqn,sm,bd⟩ := projected_kernel_columns S (planeWaveMode S s) (planeWave_orthonormal S s)
    U hm _ joint hs C hc cost
  refine ⟨R,?_,sm,bd⟩
  intro p z
  let f := cutoffPlaneWave S θ s p
  let b := planeWaveMode S s p
  let A (q : SectorConfig (n+1)) := ∫ t, inner ℂ (b t) (relocationKernel S V g θ u (q,t)) ∂μ
  let r := (reads p).toLp A
  have ri := (reads p).coeFn_toLp
  have int : Integrable (fun q => inner ℂ (z.val q) (A q)) cfg :=
    (L2.integrable_inner (𝕜:=ℂ) z.val r).congr (ri.mono (fun q h => congrArg (inner ℂ (z.val q)) h))
  rw [eqn p z]
  unfold replacementKernel
  congr 1
  change (∫ q,inner ℂ (z.val q) (A q) ∂cfg) = _
  rw [←he.integral_comp' (fun q => inner ℂ (z.val q) (A q)),
    integral_prod_symm (fun x => inner ℂ (z.val (e x)) (A (e x))) (he.integrable_comp_of_integrable int)]
  apply integral_congr_ae
  exact .of_forall fun y => by
    apply integral_congr_ae
    exact .of_forall fun new => by
      let q := frozenTag 0 y new
      have h0 : q 0 = new := by simp [q,frozenTag,MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hS : q ∘ Fin.succ = y := by funext i; simp [q,frozenTag,MeasurableEquiv.piFinSuccAbove_symm_apply]
      change inner ℂ (z.val q) (A q) = _
      simp only [A,RCLike.inner_apply]
      rw [←integral_mul_const]
      apply integral_congr_ae
      filter_upwards [cutoffPlaneWave_ae S θ s p] with old hold
      simp only [relocationKernel,h0,hS,hold,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
      ring

end ThermalCrystals.PhysicalSpectator

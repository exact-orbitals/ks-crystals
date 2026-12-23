module

public import ThermalCrystals.TaggedHessianKernelColumns
public import ThermalCrystals.TaggedHessianCoulomb
public import ThermalCrystals.TaggedHessianFourier

/-! # The commutator of a move with the potential, summed over the plane waves -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Spectator
open Interacting
/-- The kernel of the change of the potential when electron 0 moves from `t` to its position in
`x`. -/
def relocKernel (S : Lattice) {N : ℕ} (hN : 1 ≤ N) (V : SectorConfig N → ℝ) (g : SpinOrbital S) (θ : C(Cell,ℝ))
    (u : FermionSpace S N) (x : SectorConfig N × (Cell × Fin 2)) : ℂ :=
  let old := Function.update x.1 ⟨0, hN⟩ x.2
  ((V x.1 - V old : ℝ) : ℂ) * g (x.1 ⟨0, hN⟩) * θ x.2.1 * u.val old

theorem placeTag_zero_update {n : ℕ} (x : SectorConfig (n+1)) (t : Cell × Fin 2) :
    placeTag 0 (x ∘ Fin.succ) t = Function.update x 0 t := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [placeTag, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · simp [placeTag, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succ_ne_zero]

private theorem relocKernel_placeTag (S : Lattice) {n : ℕ} (V : SectorConfig (n+1) → ℝ) (g : SpinOrbital S)
    (θ : C(Cell,ℝ)) (u : FermionSpace S (n+1)) (q : SectorConfig (n+1)) (t : Cell × Fin 2) :
    relocKernel S (Nat.succ_pos n) V g θ u (q, t) =
      ((V q - V (placeTag 0 (q ∘ Fin.succ) t) : ℝ) : ℂ) * g (q 0) * θ t.1 *
        u.val (placeTag 0 (q ∘ Fin.succ) t) := by
  simp only [relocKernel, placeTag_zero_update]
  rfl

/-- The commutators of the moves with the potential are given by a square summable family of
vectors, and the sum of their squared norms is bounded by the squared kernel weighted with the
count in the support `U` of the new orbital. -/
theorem relocation_columns (S : Lattice) {n : ℕ} (V : SectorConfig (n+1) → ℝ) (g : SpinOrbital S) (θ : C(Cell,ℝ))
    (s : Fin 2) (u : FermionSpace S (n+1)) (U : Set Cell) (hm : MeasurableSet U)
    (supp : ∀ᵐ t ∂spaceSpinMeasure S,t.1∉U → g t=0)
    (joint : MemLp (relocKernel S (Nat.succ_pos n) V g θ u) 2 ((fermionConfigMeasure S (n+1)).prod (spaceSpinMeasure S)))
    (C : SectorConfig (n+1) → ℝ) (hc : Integrable C (fermionConfigMeasure S (n+1)))
    (cost : ∀ᵐ q ∂fermionConfigMeasure S (n+1), electronCount U q *
      (∫ t,‖relocKernel S (Nat.succ_pos n) V g θ u (q,t)‖^2 ∂spaceSpinMeasure S) ≤ C q) :
    ∃ R : FourierMode → FermionSpace S (n+1), (∀ p z,inner ℂ z (R p)=
      replacementKernel S (cutoffPlaneWave S θ s p) g V z u) ∧
      Summable (fun p => ‖R p‖^2) ∧ ∑' p,‖R p‖^2 ≤ (n+1:ℝ)*∫ q,C q ∂fermionConfigMeasure S (n+1) := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let cfg := fermionConfigMeasure S (n+1)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SpaceSpin) 0).symm
  have he : MeasurePreserving e (μ.prod ν) cfg := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have head := Measure.quasiMeasurePreserving_fst.comp he.symm.quasiMeasurePreserving
  have hs : ∀ᵐ q ∂cfg, (q 0).1∉U → ∀ᵐ t ∂μ,relocKernel S (Nat.succ_pos n) V g θ u (q,t)=0 := by
    filter_upwards [head.ae supp] with q hq
    intro h
    exact .of_forall fun t => by simp [relocKernel_placeTag,(show (q 0).1∉U → g (q 0)=0 from hq) h]
  obtain ⟨R,reads,eqn,sm,bd⟩ := projected_kernel_columns S (planeWaveMode S s) (planeWave_orthonormal S s)
    U hm _ joint hs C hc cost
  refine ⟨R,?_,sm,bd⟩
  intro p z
  let f := cutoffPlaneWave S θ s p
  let b := planeWaveMode S s p
  let A (q : SectorConfig (n+1)) := ∫ t, inner ℂ (b t) (relocKernel S (Nat.succ_pos n) V g θ u (q,t)) ∂μ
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
      let q := placeTag 0 y new
      have h0 : q 0 = new := by simp [q,placeTag,MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hS : q ∘ Fin.succ = y := by funext i; simp [q,placeTag,MeasurableEquiv.piFinSuccAbove_symm_apply]
      change inner ℂ (z.val q) (A q) = _
      simp only [A,RCLike.inner_apply]
      rw [←integral_mul_const]
      apply integral_congr_ae
      filter_upwards [cutoffPlaneWave_ae S θ s p] with old hold
      simp only [relocKernel_placeTag,h0,hS,hold,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
      ring

end ThermalCrystals.Spectator

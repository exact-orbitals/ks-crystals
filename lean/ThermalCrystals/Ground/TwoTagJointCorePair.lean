module

public import ThermalCrystals.Ground.TwoTagJointSmoothTest
public import ThermalCrystals.Ground.ProductChartCoreAtoms

/-! The signed square-integrable pairing on the two-tag test graph extends from smooth product atoms
to their closed span. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ContDiff

namespace ThermalCrystals.Ground.ColumnRegularity

variable {Q K : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "G6" => ProductChartGraph 6 Q K
local notation "C6" => Euclid 6
local notation "μ6" => (volume : Measure C6)
local notation "μP" => (volume : Measure (Phys × Phys))

/-- Pairing in the test-linear convention, the conjugate of the form's
test-first convention. The unbounded operators never act on graph limits:
their already square-integrable values are the fixed pairing coefficients. -/
def twoTagCorePair (A : Q →L[ℂ] K)
    (s : Lp K 2 μ6) (g : Fin 6 → Lp K 2 μ6) : G6 →L[ℂ] ℂ :=
  ((innerSL ℂ s).comp (A.compLpL 2 μ6)).comp (ContinuousLinearMap.fst ℂ _ _) +
    (2 : ℂ)⁻¹ • ∑ j : Fin 6, ((innerSL ℂ (g j)).comp (ContinuousLinearMap.proj j)).comp
      (ContinuousLinearMap.snd ℂ _ _)

omit [CompleteSpace K] in
theorem twoTagCorePair_eq_integrals (A : Q →L[ℂ] K)
    (f : Phys × Phys → K) (g : Fin 6 → Phys × Phys → K)
    (mf : MemLp f 2 μP) (mg : ∀ j, MemLp (g j) 2 μP) (w : G6) :
    twoTagCorePair A ((mf.comp_measurePreserving jointTagCoords_preserving).toLp _)
      (fun j => ((mg j).comp_measurePreserving jointTagCoords_preserving).toLp _) w =
      (∫ z : C6, ⟪f (jointTagCoords z), A (w.1 z)⟫_ℂ) +
      (2 : ℂ)⁻¹ * ∑ j : Fin 6, ∫ z : C6, ⟪g j (jointTagCoords z), (w.2 j) z⟫_ℂ := by
  simp only [twoTagCorePair, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul,
    L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [(mf.comp_measurePreserving jointTagCoords_preserving).coeFn_toLp,
      A.coeFn_compLpL w.1] with z hf hw
    rw [hf, hw]; rfl
  · apply congrArg ((2 : ℂ)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [((mg j).comp_measurePreserving jointTagCoords_preserving).coeFn_toLp] with z h
    rw [h]; rfl

omit [CompleteSpace K] in
/-- A continuous signed pairing that vanishes on the smooth graph atoms vanishes
on their closed linear span. -/
theorem twoTagCorePair_zero_of_atoms (A : Q →L[ℂ] K)
    (s : Lp K 2 μ6) (g : Fin 6 → Lp K 2 μ6) {U : Set C6} {D : Q → Prop}
    (atoms : ∀ p ∈ productChartJetAtoms A U D, twoTagCorePair A s g p = 0)
    {p : G6} (hp : p ∈ productChartCore A U D) : twoTagCorePair A s g p = 0 := by
  have h : productChartCore A U D ≤ (twoTagCorePair A s g).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (twoTagCorePair A s g).isClosed_ker
    exact Submodule.span_le.mpr atoms
  exact h hp

private theorem jointTagCoords_single_first (a : Fin 3) :
    jointTagCoords (EuclideanSpace.single (Fin.castAdd 3 a) 1) = (EuclideanSpace.single a 1, 0) := by
  have h : (finSumFinEquiv.symm (Fin.castAdd 3 a) : Fin 3 ⊕ Fin 3) = Sum.inl a :=
    finSumFinEquiv_symm_apply_castAdd a
  ext i
  · simp [h, eq_comm]
  · simp [h]

private theorem jointTagCoords_single_second (a : Fin 3) :
    jointTagCoords (EuclideanSpace.single (Fin.natAdd 3 a) 1) = (0, EuclideanSpace.single a 1) := by
  have h : (finSumFinEquiv.symm (Fin.natAdd 3 a) : Fin 3 ⊕ Fin 3) = Sum.inr a :=
    finSumFinEquiv_symm_apply_natAdd a
  ext i
  · simp [h, -Fin.natAdd_eq_addNat]
  · simp [h, -Fin.natAdd_eq_addNat, eq_comm]

local instance corePairReal : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

omit [CompleteSpace K] in
/-- Read the scalar chart atom with its physical x and y directions. -/
theorem twoTagCore_pairAtom_rows {φ : C6 → ℂ} (hs : ContDiff ℝ ∞ φ) (v : K) (z : C6) :
    let w := fun p : Phys × Phys => φ (jointTagCoords.symm p) • v
    (∀ i : Fin 3, jointSmoothDX w i (jointTagCoords z) =
      fderiv ℝ φ z (EuclideanSpace.single (Fin.castAdd 3 i) 1) • v) ∧
    (∀ i : Fin 3, jointSmoothDY w i (jointTagCoords z) =
      fderiv ℝ φ z (EuclideanSpace.single (Fin.natAdd 3 i) 1) • v) := by
  let ψ : Phys × Phys → ℂ := φ ∘ jointTagCoords.symm
  have hψ : ContDiff ℝ ∞ ψ := hs.comp jointTagCoords.symm.contDiff
  have der (e : C6) :
      fderiv ℝ (fun p : Phys × Phys => ψ p • v) (jointTagCoords z) (jointTagCoords e) =
        fderiv ℝ φ z e • v := by
    rw [fderiv_smul_const (hψ.differentiable (by simp) _) v, ContinuousLinearMap.smulRight_apply]
    have eq : fderiv ℝ ψ (jointTagCoords z) (jointTagCoords e) = fderiv ℝ φ z e := by
      change fderiv ℝ (φ ∘ jointTagCoords.symm) _ _ = _
      rw [fderiv_comp _ (hs.differentiable (by simp) _) jointTagCoords.symm.differentiableAt,
        jointTagCoords.symm.fderiv]
      change fderiv ℝ φ (jointTagCoords.symm (jointTagCoords z))
        (jointTagCoords.symm (jointTagCoords e)) = _
      rw [jointTagCoords.symm_apply_apply, jointTagCoords.symm_apply_apply]
    rw [eq]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [jointSmoothDX, ← jointTagCoords_single_first i]
    exact der _
  · rw [jointSmoothDY, ← jointTagCoords_single_second i]
    exact der _

end ThermalCrystals.Ground.ColumnRegularity

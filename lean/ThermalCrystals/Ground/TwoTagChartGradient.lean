module

public import ThermalCrystals.Ground.TwoTagChartTest

/-! # Joint Cartesian weak derivatives from the two tag slices -/

@[expose] public noncomputable section
open MeasureTheory Set Topology
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- Splitting the six physical coordinates preserves Lebesgue measure on the two tags. -/
theorem jointTagCoords_preserving : MeasurePreserving (⇑jointTagCoords) volume volume := by
  let L := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (@finSumFinEquiv 3 3).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 3 ⊕ Fin 3 => ℝ))
  change MeasurePreserving (WithLp.ofLp ∘ L) volume volume
  exact (WithLp.volume_preserving_ofLp Phys Phys).comp L.measurePreserving

theorem jointTagCoords_symm_preserving :
    MeasurePreserving (⇑jointTagCoords.symm) volume volume :=
  MeasurePreserving.symm jointTagCoords.toHomeomorph.toMeasurableEquiv jointTagCoords_preserving

private theorem compact_slice_left {φ : Phys × Phys → ℝ} (hc : HasCompactSupport φ) (y : Phys) :
    HasCompactSupport (fun x => φ (x,y)) := by
  apply (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hc.image continuous_fst).isClosed
  exact fun x hx => ⟨(x,y),subset_tsupport _ hx,rfl⟩

private theorem compact_slice_right {φ : Phys × Phys → ℝ} (hc : HasCompactSupport φ) (x : Phys) :
    HasCompactSupport (fun y => φ (x,y)) := by
  apply (hc.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hc.image continuous_snd).isClosed
  exact fun y hy => ⟨(x,y),subset_tsupport _ hy,rfl⟩

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem jointTag_byParts {f : Phys × Phys → K} {dx dy : Fin 3 → Phys × Phys → K}
    (hf : LocallyIntegrable f volume) (hx : ∀ j, LocallyIntegrable (dx j) volume)
    (hy : ∀ j, LocallyIntegrable (dy j) volume)
    (wx : ∀ᵐ y ∂volume, HasHilbertWeakGradient (fun x => f (x,y)) (fun j x => dx j (x,y)))
    (wy : ∀ᵐ x ∂volume, HasHilbertWeakGradient (fun y => f (x,y)) (fun j y => dy j (x,y)))
    {φ : Phys × Phys → ℝ} (sm : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (u v : Phys) :
    (∫ z, fderiv ℝ φ z (u,v) • f z) = -∫ z, φ z • ((∑ j, u j • dx j z) + ∑ j, v j • dy j z) := by
  let A := fun (w : Phys × Phys) z => fderiv ℝ φ z w • f z
  let B := fun (w : Phys) (G : Fin 3 → Phys × Phys → K) z => φ z • ∑ j, w j • G j z
  have ia (w) : Integrable (A w) volume := hf.integrable_smul_left_of_hasCompactSupport
    ((sm.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  have ib (w G) (hi : ∀ j, LocallyIntegrable (G j) volume) : Integrable (B w G) volume :=
    (locallyIntegrable_finsetSum _ (fun j _ => (hi j).smul (w j))).integrable_smul_left_of_hasCompactSupport
      sm.continuous hc
  have ex : (∫ z, A (u,0) z) = -∫ z, B u dx z := by
    change (∫ z, A (u,0) z ∂volume.prod volume) = -∫ z, B u dx z ∂volume.prod volume
    rw [integral_prod_symm _ (ia (u,0)),integral_prod_symm _ (ib _ _ hx),←integral_neg]
    apply integral_congr_ae
    filter_upwards [wx] with y weak
    let ψ := fun x : Phys => φ (x,y)
    have hψ : ContDiff ℝ ∞ ψ := sm.comp (contDiff_id.prodMk contDiff_const)
    have eq := weak ψ hψ (compact_slice_left hc y) u
    have der (x : Phys) : fderiv ℝ ψ x u = fderiv ℝ φ (x,y) (u,0) :=
      by
      have dh := ((sm.differentiable (by simp) (x,y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv
      exact congrArg (fun L : Phys →L[ℝ] ℝ => L u) dh
    simpa only [A,B,der] using eq
  have ey : (∫ z, A (0,v) z) = -∫ z, B v dy z := by
    change (∫ z, A (0,v) z ∂volume.prod volume) = -∫ z, B v dy z ∂volume.prod volume
    rw [integral_prod _ (ia (0,v)),integral_prod _ (ib _ _ hy),←integral_neg]
    apply integral_congr_ae
    filter_upwards [wy] with x weak
    let ψ := fun y : Phys => φ (x,y)
    have hψ : ContDiff ℝ ∞ ψ := sm.comp (contDiff_const.prodMk contDiff_id)
    have eq := weak ψ hψ (compact_slice_right hc x) v
    have der (y : Phys) : fderiv ℝ ψ y v = fderiv ℝ φ (x,y) (0,v) :=
      by
      have dh := ((sm.differentiable (by simp) (x,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv
      exact congrArg (fun L : Phys →L[ℝ] ℝ => L v) dh
    simpa only [A,B,der] using eq
  have e (z : Phys × Phys) : fderiv ℝ φ z (u,v) • f z = A (u,0) z + A (0,v) z := by
    change _ = _ • f z + _ • f z
    rw [←add_smul,←map_add]
    simp
  simp_rw [e,smul_add]
  rw [integral_add (ia _) (ia _),integral_add (ib _ _ hx) (ib _ _ hy),ex,ey,neg_add]

/-- The two sectionwise weak gradients give the full Cartesian weak derivative in six
physical dimensions. The compact directional tests may depend jointly on both tags. -/
theorem jointTag_weakGradient_of_slices {f : Phys × Phys → K} {dx dy : Fin 3 → Phys × Phys → K}
    (hf : LocallyIntegrable f volume) (hx : ∀ j, LocallyIntegrable (dx j) volume)
    (hy : ∀ j, LocallyIntegrable (dy j) volume)
    (wx : ∀ᵐ y ∂volume, HasHilbertWeakGradient (fun x => f (x,y)) (fun j x => dx j (x,y)))
    (wy : ∀ᵐ x ∂volume, HasHilbertWeakGradient (fun y => f (x,y)) (fun j y => dy j (x,y))) :
    HasHilbertWeakGradientN (fun z => f (jointTagCoords z))
      (fun j z => Fin.addCases dx dy j (jointTagCoords z)) := by
  intro φ sm hc v
  let ψ := φ ∘ jointTagCoords.symm
  have sψ : ContDiff ℝ ∞ ψ := sm.comp jointTagCoords.symm.contDiff
  have cψ : HasCompactSupport ψ := hc.comp_isClosedEmbedding jointTagCoords.symm.toHomeomorph.isClosedEmbedding
  let u := (jointTagCoords v).1
  let w := (jointTagCoords v).2
  have h := jointTag_byParts hf hx hy wx wy sψ cψ u w
  let e := jointTagCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [←jointTagCoords_preserving.integral_comp e,←jointTagCoords_preserving.integral_comp e] at h
  have der (z : Euclid 6) : fderiv ℝ ψ (jointTagCoords z) (u,w) = fderiv ℝ φ z v := by
    change fderiv ℝ (φ ∘ jointTagCoords.symm) _ (jointTagCoords v) = _
    rw [fderiv_comp _ (sm.differentiable (by simp) _) jointTagCoords.symm.differentiableAt, jointTagCoords.symm.fderiv]
    change fderiv ℝ φ (jointTagCoords.symm (jointTagCoords z)) (jointTagCoords.symm (jointTagCoords v)) = _
    rw [jointTagCoords.symm_apply_apply,jointTagCoords.symm_apply_apply]
  have sums (z : Euclid 6) : (∑ j, v j • Fin.addCases dx dy j (jointTagCoords z)) =
      (∑ j, u j • dx j (jointTagCoords z)) + ∑ j, w j • dy j (jointTagCoords z) := by
    rw [Fin.sum_univ_add (a := 3) (b := 3)]
    simp only [Fin.addCases_left,Fin.addCases_right]
    rfl
  simpa only [der,sums,ψ, Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using h

end ThermalCrystals.Ground.ColumnRegularity

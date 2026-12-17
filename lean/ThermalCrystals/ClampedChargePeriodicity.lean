import ThermalCrystals.UniformSelfSource
import ThermalCrystals.NeutralMotif

/-! # Exact primitive repetition of the smeared clamped nuclear charge -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary

private abbrev Index3 := Fin 3 → ℤ
private abbrev Copies (l : ℕ) := Fin 3 → Fin l
private def indexNeg : Index3 ≃ Index3 := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩

/-- Decompose every primitive lattice image uniquely as a supercell image
minus the position of one nucleus-copy index. -/
private def copyImage (l : ℕ) [NeZero l] : Copies l × Index3 ≃ Index3 :=
  let split := (Equiv.piCongrRight (fun _ : Fin 3 => Int.divModEquiv l)).trans
    (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ℤ) (fun _ => Fin l))
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr indexNeg (Equiv.refl _)).trans
    (split.symm.trans indexNeg))

private theorem copyImage_apply (l : ℕ) [NeZero l] (j : Copies l) (m : Index3) (i : Fin 3) :
    copyImage l (j,m) i = m i * l - (j i : ℤ) := by
  change -(-m i * (l : ℤ) + (j i : ℤ)) = _
  ring

private theorem fromCoord_add' (S : Lattice) (x y : Fin 3 → ℝ) :
    fromCoord S (x+y) = fromCoord S x + fromCoord S y := by
  simp only [fromCoord, Matrix.mulVec_add, WithLp.toLp_add]
private theorem fromCoord_sub' (S : Lattice) (x y : Fin 3 → ℝ) :
    fromCoord S (x-y) = fromCoord S x - fromCoord S y := by
  simp only [fromCoord, Matrix.mulVec_sub, WithLp.toLp_sub]

/-- Sum over the actual nuclear positions of a single motif site. This is a
pointwise identity in physical coordinates and holds even on cell faces. -/
theorem periodized_nuclear_site (Λ : Lattice) (M : NeutralMotif Λ) (η : NeutralSmear)
    (l : ℕ) (hl : 1 ≤ l) (a : M.Site) (v : Phys) :
    let S := Λ.supercell l hl
    (∑ j : Copies l, periodizedSmear S η.profile
      (toCell (toCoord S v) - toCell (toCoord S (M.nuclearPosition l j a)))) =
      periodizedSmear Λ η.profile (toCell (toCoord Λ (v-M.site a))) := by
  intro S
  let _ : NeZero l := ⟨by omega⟩
  let u := toCoord Λ (v-M.site a)
  let g := fun m : Index3 => η.profile (fromCoord Λ (u + fun i => (m i : ℝ)))
  let e := copyImage l
  have hs : Summable (g ∘ e) := e.summable_iff.mpr (summable_smear_translates Λ η u)
  have each (j : Copies l) :
      periodizedSmear S η.profile (toCell (toCoord S v) - toCell (toCoord S (M.nuclearPosition l j a))) =
      ∑' m : Index3, g (e (j,m)) := by
    have sub (p q : Fin 3 → ℝ) : toCell p - toCell q = toCell (p-q) := rfl
    rw [sub, periodizedSmear_toCell]
    apply tsum_congr
    intro m
    apply congrArg η.profile
    rw [fromCoord_add', fromCoord_sub', fromCoord_toCoord, fromCoord_toCoord,
      fromCoord_add', fromCoord_toCoord]
    have scale : fromCoord S (fun i => (m i : ℝ)) =
        fromCoord Λ (fun i => (m i : ℝ) * l) := by
      simp only [fromCoord, S, Lattice.supercell, Matrix.smul_mulVec]
      congr 1
      rw [← Matrix.mulVec_smul]
      congr 1
      funext i
      simp [mul_comm]
    have shift : M.nuclearPosition l j a =
        M.site a + fromCoord Λ (fun i => ((j i : ℕ) : ℝ)) := rfl
    have split : (fun i => (e (j,m) i : ℝ)) =
        (fun i => (m i : ℝ) * l) - (fun i => ((j i : ℕ) : ℝ)) := by
      funext i
      simp [e, copyImage_apply]
    change v - M.nuclearPosition l j a + fromCoord S (fun i => (m i : ℝ)) =
      v - M.site a + fromCoord Λ (fun i => (e (j,m) i : ℝ))
    rw [scale, shift, split, fromCoord_sub']
    abel
  simp_rw [each]
  calc
    _ = ∑' j : Copies l, ∑' m : Index3, g (e (j,m)) := (tsum_fintype _).symm
    _ = ∑' jm, (g ∘ e) jm := (hs.tsum_prod' (fun j => hs.prod_factor j)).symm
    _ = ∑' m, g m := e.tsum_eq g
    _ = _ := (periodizedSmear_toCell Λ η.profile u).symm

/-- All clamped sites of one supercell in exactly the order used by the
full configuration charge list. -/
def clampedCharges {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    List (ℝ × Cell) := by
  classical
  let _ := M.fintypeSite
  exact ((Finset.univ : Finset ((Fin 3 → Fin l) × M.Site)).toList.map fun ja =>
    (M.charge ja.2, toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l ja.1 ja.2))))

def primitiveNuclearDensity {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    (θ : Cell) : ℝ := by
  let _ := M.fintypeSite
  exact ∑ a : M.Site, M.charge a * periodizedSmear Λ η.profile (θ - toCell (toCoord Λ (M.site a)))

theorem clamped_density_repeats {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    (l : ℕ) (hl : 1 ≤ l) (v : Phys) :
    let S := Λ.supercell l hl
    S.lift (smearedCharge S η (clampedCharges M l hl)) v =
      Λ.lift (primitiveNuclearDensity M η) v := by
  classical
  let _ := M.fintypeSite
  intro S
  change smearedCharge S η (clampedCharges M l hl) (toCell (toCoord S v)) = _
  simp only [smearedCharge, clampedCharges, List.map_map, Function.comp_def, Finset.sum_map_toList,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  change _ = ∑ a : M.Site, M.charge a * periodizedSmear Λ η.profile
    (toCell (toCoord Λ v) - toCell (toCoord Λ (M.site a)))
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  congr 1
  have hv : toCoord Λ (v - M.site a) = toCoord Λ v - toCoord Λ (M.site a) :=
    Matrix.mulVec_sub _ _ _
  have sub (p q : Fin 3 → ℝ) : toCell (p-q) = toCell p - toCell q := by
    funext i
    exact AddCircle.coe_sub _ _ _
  simpa only [S, hv, sub] using periodized_nuclear_site Λ M η l hl a v

theorem fold_toCell (l : ℕ) (x : Fin 3 → ℝ) :
    l • toCell x = toCell ((l : ℝ) • x) := by
  funext i
  change l • (x i : UnitAddCircle) = (((l : ℝ)*x i : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- Multiplication by the number of primitive cells along each axis
preserves normalized torus volume, for every positive supercell size. -/
theorem cellFold_preserving (l : ℕ) (hl : 1 ≤ l) :
    MeasurePreserving (fun θ : Cell => l • θ) μcell μcell := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let f : Cell →+ Cell := ⟨⟨fun θ => l • θ, nsmul_zero _⟩, fun x y => nsmul_add x y l⟩
  apply AddMonoidHom.measurePreserving (f := f) (continuous_id.const_smul l) _ rfl
  intro θ
  have onto : Function.Surjective toCell := (IsOpenQuotientMap.piMap
    (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective
  obtain ⟨t,rfl⟩ := onto θ
  refine ⟨toCell ((l : ℝ)⁻¹ • t), ?_⟩
  change l • toCell _ = _
  rw [fold_toCell, smul_smul, mul_inv_cancel₀ (by exact_mod_cast (show l ≠ 0 by omega)), one_smul]

theorem primitive_lift_fold {α : Type*} (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (f : Cell → α) :
    (Λ.supercell l hl).lift (fun θ => f (l • θ)) = Λ.lift f := by
  funext v
  let S := Λ.supercell l hl
  obtain ⟨u,rfl⟩ : ∃ u, fromCoord S u = v := ⟨toCoord S v, fromCoord_toCoord S v⟩
  rw [lift_supercell_fromCoord Λ l hl]
  change f (l • toCell (toCoord S (fromCoord S u))) = _
  rw [toCoord_fromCoord, fold_toCell]

theorem smooth_fold (l : ℕ) {f : Cell → ℝ} (hf : IsSmoothCell f) :
    IsSmoothCell (fun θ => f (l • θ)) := by
  change ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => f (l • toCell x))
  simp only [fold_toCell]
  exact hf.comp (((l : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contDiff)

theorem integral_fold (l : ℕ) (hl : 1 ≤ l) {f : Cell → ℝ} (hf : Continuous f) :
    (∫ θ, f (l • θ) ∂μcell) = ∫ θ, f θ ∂μcell := by
  have mp := cellFold_preserving l hl
  simpa only [mp.map_eq] using
    (integral_map (μ := μcell) mp.measurable.aemeasurable hf.aestronglyMeasurable).symm

def motifCharges {Λ : Lattice} (M : NeutralMotif Λ) : List (ℝ × Cell) := by
  classical
  let _ := M.fintypeSite
  exact (Finset.univ : Finset M.Site).toList.map fun a => (M.charge a, toCell (toCoord Λ (M.site a)))

theorem clamped_charge_fold {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    (l : ℕ) (hl : 1 ≤ l) :
    smearedCharge (Λ.supercell l hl) η (clampedCharges M l hl) =
      fun θ => smearedCharge Λ η (motifCharges M) (l • θ) := by
  classical
  let _ := M.fintypeSite
  have prim : smearedCharge Λ η (motifCharges M) = primitiveNuclearDensity M η := by
    funext θ
    simp [smearedCharge, motifCharges, primitiveNuclearDensity, Function.comp_def, Finset.sum_map_toList]
  rw [prim]
  let S := Λ.supercell l hl
  have onto : Function.Surjective toCell := (IsOpenQuotientMap.piMap
    (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective
  funext θ
  obtain ⟨u,rfl⟩ := onto θ
  have h := clamped_density_repeats M η l hl (fromCoord S u)
  rw [← primitive_lift_fold Λ l hl (primitiveNuclearDensity M η)] at h
  change smearedCharge S η _ (toCell (toCoord S (fromCoord S u))) =
    primitiveNuclearDensity M η (l • toCell (toCoord S (fromCoord S u))) at h
  simpa only [toCoord_fromCoord] using h

end ThermalCrystals.PhysicalBoundary

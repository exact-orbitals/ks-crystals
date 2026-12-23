module

public import ThermalCrystals.ForceBalancePairProfile
public import ThermalCrystals.ForceBalanceDoubleSmear

/-! # Smooth functions on the supercell with their derivatives -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.ForceBalance

/-- The directional derivative of a function on the unit torus. -/
def reducedDirectional (f : Cell → ℝ) (v : Fin 3 → ℝ) (θ : Cell) : ℝ :=
  fderiv ℝ (fun z => f (toCell z + θ)) 0 v

private theorem directional_toCell (f : Cell → ℝ) (v x : Fin 3 → ℝ) :
    reducedDirectional f v (toCell x) = fderiv ℝ (f ∘ toCell) x v := by
  have he : (fun z => f (toCell z+toCell x)) = fun z => (f ∘ toCell) (z+x) := rfl
  simp only [reducedDirectional,he,fderiv_comp_add_right,zero_add]

private theorem smooth_directional {f : Cell → ℝ} (h : IsSmoothCell f) (v : Fin 3 → ℝ) :
    IsSmoothCell (reducedDirectional f v) := by
  change ContDiff ℝ ∞ (reducedDirectional f v ∘ toCell)
  rw [show reducedDirectional f v ∘ toCell = _ from funext (directional_toCell f v)]
  exact (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=v))

private theorem periodic_along {f : Cell → ℝ} (h : IsSmoothCell f) (S : Lattice)
    (e : Phys) (θ : Cell) (t : ℝ) :
    HasDerivAt (fun r => f (toCell (toCoord S (r • e))+θ))
      (reducedDirectional f (toCoord S e) (toCell (toCoord S (t • e))+θ)) t := by
  have onto : Function.Surjective toCell :=
    (IsOpenQuotientMap.piMap fun _ : Fin 3 =>
      (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective
  obtain ⟨x,rfl⟩ := onto θ
  let v := toCoord S e
  have pos (r : ℝ) : toCell (toCoord S (r • e))+toCell x = toCell (r • v + x) := by
    change toCell (toCoord S (r • e)+x) = _
    rw [show toCoord S (r • e) = r • v from Matrix.mulVec_smul _ _ _]
  simp_rw [pos,directional_toCell]
  have di : HasDerivAt (fun r : ℝ => r • v+x) v t :=
    by simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).add_const x
  exact ((h.differentiable (by simp) (t • v+x)).hasFDerivAt.comp_hasDerivAt t di)

/-- A smooth function on the supercell with its first and pure second derivatives. -/
def periodicProfile (S : Lattice) {f : Cell → ℝ} (h : IsSmoothCell f) : WeightedDerivatives.Profile S :=
  let D a := toCoord S (EuclideanSpace.single a (1:ℝ))
  let C := fun (g : Cell → ℝ) (hg : IsSmoothCell g) => (⟨g,continuous_of_isSmoothCell hg⟩ : C(Cell,ℝ))
  { val := C f h
    d a := C (reducedDirectional f (D a)) (by exact smooth_directional h (D a))
    dd a := C (reducedDirectional (reducedDirectional f (D a)) (D a))
      (by exact smooth_directional (smooth_directional h (D a)) (D a))
    deriv a := by exact periodic_along h S (EuclideanSpace.single a 1)
    deriv₂ a := by exact periodic_along (smooth_directional h (D a)) S (EuclideanSpace.single a 1) }

/-- The smeared pair interaction is smooth. -/
theorem smooth_double_pair (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile) :
    IsSmoothCell (Interacting.symmetricSmearPair S G η) := by
  rw [← Interacting.double_smear_potential S hG η hr]
  exact smearedPotential_contDiff S hG _ _

end ThermalCrystals.ForceBalance

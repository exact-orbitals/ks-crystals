import ThermalCrystals.ContinuumTargetSpectralZone
import ThermalCrystals.ContinuumTargetForward
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong full-zone integrals in the original cell, with the reciprocal of
the physical Jacobian required by the Bloch representation. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget

attribute [local instance] Measure.Subtype.measureSpace

/-- Bochner integral over the actual volume-one reduced zone, with conversion
from normalized cell orbitals to physical particle or energy density. -/
def physicalZoneField {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Lattice) (f : BZ → Y) : Y := L.vol⁻¹ • ∫ k : BZ, f k

theorem physicalZoneField_tendsto {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SecondCountableTopology Y] (L : Lattice) {ys : ℕ → BZ → Y} {y : BZ → Y} {K : ℝ}
    (hc : ∀ j, Continuous (ys j)) (hb : ∀ j k, ‖ys j k‖ ≤ K)
    (h : ∀ k, Tendsto (fun j => ys j k) atTop (𝓝 (y k))) :
    Tendsto (fun j => physicalZoneField L (ys j)) atTop (𝓝 (physicalZoneField L y)) := by
  exact (tendsto_integral_of_dominated_convergence (fun _ => K) (fun j => (hc j).aestronglyMeasurable)
    (integrable_const K) (fun j => .of_forall (hb j)) (.of_forall h)).const_smul L.vol⁻¹

/-- Both cell-valued fibre diagonals are Bochner integrable in the actual
normalized zone measure, including at band crossings. -/
theorem integrable_fibre_fields {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : Cell → ℝ}
    (hv : MemLp v 2 μcell) (E : ∀ k : BZ, Eigenbasis L v k.val) :
    Integrable (fun k => densityFibre (E k) β μ) (volume : Measure BZ) ∧
    Integrable (fun k => energyFibre (E k) β μ) (volume : Measure BZ) := by
  obtain ⟨K,hK⟩ := fibre_fields_ball L hβ μ (lpNorm_nonneg (f:=v) (p:=2) (μ:=μcell))
  have c := continuous_fibre_fields (μ:=μ) hβ hv E
  exact ⟨(integrable_const K).mono' c.1.aestronglyMeasurable (.of_forall fun k => (hK hv le_rfl k (E k)).1),
    (integrable_const K).mono' c.2.aestronglyMeasurable (.of_forall fun k => (hK hv le_rfl k (E k)).2)⟩

/-- The full physical density and signed energy fields converge strongly in
the uniform topology after integrating every fibre. -/
theorem joint_zone_fields {L : Lattice} {β μ W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    {v : Cell → ℝ} {vs : ℕ → Cell → ℝ}
    (E : ∀ j, ∀ k : BZ, Eigenbasis L (vs j) k.val) (F : ∀ k : BZ, Eigenbasis L v k.val)
    (hs : ∀ j, eLpNorm (vs j) 2 μcell ≤ ENNReal.ofReal W) (hv : eLpNorm v 2 μcell ≤ ENNReal.ofReal W)
    (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun j => ∫ x, vs j x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) :
    Tendsto (fun j => physicalZoneField L (fun k => densityFibre (E j k) β μ)) atTop
      (𝓝 (physicalZoneField L (fun k => densityFibre (F k) β μ))) ∧
    Tendsto (fun j => physicalZoneField L (fun k => energyFibre (E j k) β μ)) atTop
      (𝓝 (physicalZoneField L (fun k => energyFibre (F k) β μ))) := by
  obtain ⟨K,hK⟩ := fibre_fields_ball L hβ μ hW
  have ms j : MemLp (vs j) 2 μcell := (hs j).trans_lt ENNReal.ofReal_lt_top
  have bs j : lpNorm (vs j) 2 μcell ≤ W := by
    have h := hs j
    rwa [←ofReal_lpNorm (ms j), ENNReal.ofReal_le_ofReal_iff hW] at h
  have pt k := joint_fibre_fields (μ:=μ) hβ hW (fun j => E j k) (F k) hs hv weak tendsto_const_nhds
  have cont j := continuous_fibre_fields (μ:=μ) hβ (ms j) (E j)
  exact ⟨physicalZoneField_tendsto L (fun j => (cont j).1) (fun j k => (hK (ms j) (bs j) k (E j k)).1)
      (fun k => (pt k).1),
    physicalZoneField_tendsto L (fun j => (cont j).2) (fun j k => (hK (ms j) (bs j) k (E j k)).2)
      (fun k => (pt k).2)⟩

/-- The strong continuum density field agrees with the physical diagonal
of the supplied representation for the same orbitals and same local potential. -/
theorem density_average_ae {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v d : Cell → ℝ}
    (hv : MemLp v 2 μcell) (B : BlochFDRep L β μ v d) :
    ⇑(physicalZoneField L (fun k : BZ => densityFibre (B.E k.val) β μ) : C(Cell,ℝ)) =ᵐ[μcell] d := by
  let f (k : BZ) := densityFibre (B.E k.val) β μ
  let U := ∫ k : BZ, f k
  have hf := (integrable_fibre_fields (μ:=μ) hβ hv fun k : BZ => B.E k.val).1
  have dI : Integrable (fun x => L.vol*d x) μcell := B.integrable.integral_prod_right.congr (B.density.mono fun x hx => hx.symm)
  have ae : (U : Cell → ℝ) =ᵐ[μcell] fun x => L.vol*d x := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (U.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) dI
    intro s hs _
    let I : C(Cell,ℝ) →L[ℝ] ℝ := L1.integralCLM.comp (ContinuousMap.toLp 1 (μcell.restrict s) ℝ)
    have hI (u : C(Cell,ℝ)) : I u = ∫ x in s, u x ∂μcell := by
      change L1.integral _ = _
      rw [L1.integral_eq_integral]
      exact integral_congr_ae (ContinuousMap.coeFn_toLp (p:=1) (𝕜:=ℝ) _ u)
    rw [←hI U,←I.integral_comp_comm hf, integral_congr_ae (ae_restrict_of_ae B.density)]
    have hprod := B.integrable.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s:=s)))
    rw [← integral_integral_swap hprod,←integral_subtype measurableSet_BZ (fun k => ∫ x in s, fibreDensity β μ (B.E k) x ∂μcell)]
    apply integral_congr_ae
    filter_upwards with k
    rw [hI]
    exact integral_congr_ae (ae_restrict_of_ae (fibre_fields_ae hβ hv k (B.E k.val)).1)
  filter_upwards [ae] with x hx
  change L.vol⁻¹*U x = d x
  rw [hx,inv_mul_cancel_left₀ (vol_pos L).ne']

end ThermalCrystals.ContinuumTarget

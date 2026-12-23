module

public import ThermalCrystals.PrescribedDensityTrace
public import ThermalCrystals.FixedPotentialEigenbasis
public import ThermalCrystals.FibreMassContinuity
public import ThermalCrystals.Uniqueness.GibbsL2Forms
public import ThermalCrystals.ReferenceMeasure

/-! Every real potential in `L²` represents a density at every positive temperature. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit

private theorem joint_basis {L : Lattice} {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {v : Cell → ℝ} (hv : MemLp v 2 μcell) :
    ∃ F : ∀ k, Eigenbasis L v k,
      (∀ k ∈ BZ, ∀ x, Summable (fun i => fd β μ ((F k).ε i) * ‖(F k).φ i x‖^2)) ∧
      Measurable (fun p : BZ × Cell => fibreDensity β μ (F p.1) p.2) ∧
      Integrable (fun p : (Fin 3 → ℝ) × Cell => fibreDensity β μ (F p.1) p.2)
        ((volume.restrict BZ).prod μcell) := by
  classical
  have hv' : MemLp v (ENNReal.ofReal 2) μcell := by simpa using hv
  let E (κ : Fin 3 → ℝ) := (exists_eigenbasis_of_memLp L (p:=2) (by norm_num) hv' κ).some
  have bounds := Uniqueness.GibbsFormBounds.of_memLp_two (L:=L) hv
  have hs (κ) (hκ : κ ∈ BZ) : Summable fun i => fd β μ ((E κ).ε i) :=
    (bounds.occupation hκ (E κ) hβ μ).1
  have hcont (s : Set Cell) (hm : MeasurableSet s) :=
    fixed_fibre_setMass_uniform hβ (p:=2) (by norm_num) (W:=lpNorm v (ENNReal.ofReal 2) μcell)
      lpNorm_nonneg (ofReal_lpNorm hv').ge E hs hm
  have hm (s : Set Cell) (hs' : MeasurableSet s) :
      Measurable (fun κ : BZ => ∫ x in s, fibreDensity β μ (E κ) x ∂μcell) :=
    (continuousOn_iff_continuous_domRestrict.mp (hcont s hs').continuousOn).measurable
  obtain ⟨C,hC⟩ := bounded_zone_tests (hcont univ MeasurableSet.univ)
  have hb (κ : Fin 3 → ℝ) (hκ : κ ∈ BZ) : (∑' i, fd β μ ((E κ).ε i)) ≤ C := by
    rw [← (MeasurableEigen.fibreDensity_integrable_of_summable (E κ) β μ (hs κ hκ)).2.2]
    simpa using hC κ hκ
  obtain ⟨F, _, hsum, joint, hi⟩ := MeasurableEigen.exists_bloch_family_of_setObservables E β μ hs hm hb
  exact ⟨F,hsum,joint,hi⟩

/-- Every real potential in `L²` represents an integrable density. The eigenbases are chosen so
that the fibre densities are jointly measurable, also at band crossings. -/
theorem exists_forward {L : Lattice} {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {v : Cell → ℝ} (hv : MemLp v 2 μcell) :
    ∃ (d : Cell → ℝ) (B : BlochFDRep L β μ v d),
      Integrable d μcell ∧ (∀ x, 0 ≤ d x) ∧
      Measurable (fun p : BZ × Cell => fibreDensity β μ (B.E p.1) p.2) ∧
      (∫ x, d x ∂cellMeasure L) = ∫ κ in BZ, ∑' i, fd β μ ((B.E κ).ε i) := by
  obtain ⟨F,hsum,joint,hi⟩ := joint_basis hβ μ hv
  let d (x : Cell) := L.vol⁻¹ * ∫ κ in BZ, fibreDensity β μ (F κ) x
  let B : BlochFDRep L β μ v d :=
    ⟨F, hsum, hi, Eventually.of_forall fun x => by simp [d, (vol_pos L).ne']⟩
  exact ⟨d,B,hi.integral_prod_right.const_mul _,fun x => mul_nonneg (inv_nonneg.mpr (vol_pos L).le)
    (integral_nonneg fun κ => MeasurableEigen.fibreDensity_nonneg (F κ) β μ x),joint,mass_eq_zone_trace B⟩

end ThermalCrystals.PrescribedDensity

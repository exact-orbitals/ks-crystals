import ThermalCrystals.CrystalBoundaryWithResidual
import ThermalCrystals.Uniqueness.GibbsL2Forms

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

/-- The cubic residual and the strictly positive continuous density place the actual
inverse witness in L² with respect to normalized cell measure. -/
theorem WardLimit.memLp_two_of_residual {Λ : Lattice} {ν : Measure Cell} {q : ℕ}
    {V v : Cell → ℝ} (W : WardLimit Λ ν q V)
    (hb : MemLp (fun x => v x - W.g x / (4 * W.d x)) 3 μcell) : MemLp v 2 μcell := by
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  obtain ⟨m, hm, hf⟩ := W.floor
  have hcont : Continuous (fun x => (4 * W.d x)⁻¹) :=
    (continuous_const.mul W.d.continuous).inv₀ fun x => mul_ne_zero
      (by norm_num : (4 : ℝ) ≠ 0) (hm.trans_le (hf x)).ne'
  have hinf := hcont.memLp_of_hasCompactSupport (p := ∞) (μ := μcell)
    (HasCompactSupport.of_compactSpace _)
  have hq : MemLp (fun x => W.g x / (4 * W.d x)) 2 μcell := by
    simpa only [div_eq_mul_inv] using W.laplacianL2.fun_mul (r := 2) hinf
  have hr := hb.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)
  exact (hr.add hq).ae_eq (ae_of_all _ fun x => sub_add_cancel _ _)

/-- With the physical L² witness fixed, comparison excludes every strong-cubic competitor
at every chemical potential. -/
theorem excludesStrong_of_memLp_two {Λ : Lattice} {β : ℝ} (hβ : 0 < β)
    {v V d : Cell → ℝ} (hd : MemLp d ∞ μcell) (hv : MemLp v 2 μcell)
    (B : BlochFDRep Λ β 0 v d) (hr : MemLp (fun x => v x + V x) 3 μcell)
    (hV : ¬ MemLp V 3 μcell) (w : Cell → ℝ) (μ : ℝ)
    (hw : MemLp w 3 μcell) : ¬ Nonempty (BlochFDRep Λ β μ w d) := by
  rintro ⟨F⟩
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have hw₂ := hw.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)
  have he := Uniqueness.bloch_gauge_uniqueness_of_bounds hβ hd
    (.of_memLp_two hv) (.of_memLp_two hw₂) B F
  have hwμ := hw.sub (memLp_const (p := 3) (μ := μcell) μ)
  apply hV
  apply (hr.sub hwμ).ae_eq
  filter_upwards [he] with x hx
  change v x - 0 = w x - μ at hx
  change v x + V x - (w x - μ) = V x
  linarith

/-- The residual, weak tail and all competitor exclusions for the same Ward density. -/
theorem WardLimit.boundary_with_residual_of_l2_forms {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {ν : Measure Cell} {V : Cell → ℝ} (W : WardLimit Λ ν M.q V)
    (hβ : 0 < β)
    (inv : H2ResidualInverse Λ β) (weakV : WeakCellL3 Λ V) (pole : ¬ MemLp V 3 μcell) :
    (∃ v, WeakCellL3 Λ v ∧ Nonempty (BlochFDRep Λ β 0 v W.d) ∧
      MemLp (fun x => v x - W.g x / (4 * W.d x)) 3 μcell) ∧
    ∀ w μ, MemLp w 3 μcell → ¬ Nonempty (BlochFDRep Λ β μ w W.d) := by
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have hd : MemLp (⇑W.d) ∞ μcell := W.d.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨m, hm, hmin⟩ := W.floor
  have target : R1Target Λ 2 W.d :=
    ⟨⟨m, hm, ae_of_all _ hmin⟩, hd, hd.mono_exponent le_top, W.g, W.laplacian,
      by simpa using W.laplacianL2⟩
  obtain ⟨v, _, ⟨B⟩, hb⟩ := inv W.d W.g target W.laplacian W.laplacianL2
  have hr := W.nuclearRemainder hb
  have weak := (weakCellL3_of_memLp Λ hr).sub weakV
  exact ⟨⟨v, by simpa using weak, ⟨B⟩, hb⟩, excludesStrong_of_memLp_two hβ hd (W.memLp_two_of_residual hb) B hr pole⟩

/-- Assemble the warm endpoint using the periodic L² form bound on both sides of the
Gibbs comparison. -/
theorem crystal_boundary_with_residual_of_l2_forms
    (reg : GreenEuclideanRegularity)
    (physics : ∀ Λ M β, 0 < β → GibbsWardPassage Λ M β)
    (inverse : ∀ Λ β, 0 < β → H2ResidualInverse Λ β) : CrystalBoundaryWithResidual := by
  intro Λ M β hβ ν _ hν
  obtain ⟨G,hG,h₂,_⟩ := periodicGreen_exists Λ
  obtain ⟨W⟩ := physics Λ M β hβ ν hν G hG h₂
  obtain ⟨weak,pole⟩ := primitive_motif_nuclear_bounds M reg G hG h₂
  obtain ⟨⟨v,hv,B,res⟩,exclusion⟩ :=
    W.boundary_with_residual_of_l2_forms (M:=M) hβ (inverse Λ β hβ) weak pole
  exact ⟨W.d,W.g,v,W.floor,W.represents,W.mass,W.laplacian,W.laplacianL2,hv,B,res,exclusion⟩

end ThermalCrystals.PhysicalBoundary

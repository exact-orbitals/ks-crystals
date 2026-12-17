import ThermalCrystals.Ground.TwoHoleLiftStatements
import ThermalCrystals.Ground.AngularProjection
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint measurability and the empty-slot product read

The pointwise angular tail integrates a jointly measurable two-column
representative against the fixed sphere measure. Its native mask, weight
and cusp scalar preserve joint measurability. The plateau read can then
pass from iterated almost-everywhere equality to product equality.
-/

noncomputable section

open MeasureTheory Metric Set Filter

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

private theorem stronglyMeasurable_partialWave_prod {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (d : ℕ) (f : Phys × Phys → K) (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun z : Phys × Phys => partialWave d (fun x => f (x,z.2)) z.1) := by
  let Ω : Type := ↥(sphere (0 : Phys) 1)
  have radius : Measurable (fun p : (Phys × Phys) × Ω => ‖p.1.1‖) :=
    measurable_norm.comp (measurable_fst.comp measurable_fst)
  have direction : Measurable (fun p : (Phys × Phys) × Ω => (p.2 : Phys)) :=
    measurable_subtype_coe.comp measurable_snd
  have spectator : Measurable (fun p : (Phys × Phys) × Ω => p.1.2) :=
    measurable_snd.comp measurable_fst
  have args : Measurable (fun p : (Phys × Phys) × Ω =>
      (‖p.1.1‖ • (p.2 : Phys), p.1.2)) :=
    (radius.smul direction).prodMk spectator
  have coeff (j : Fin (2*d+1)) : StronglyMeasurable (fun z : Phys × Phys =>
      angCoeff ⟨d,j⟩ (fun x => f (x,z.2)) ‖z.1‖) := by
    have harm : StronglyMeasurable (fun p : (Phys × Phys) × Ω => Yk ⟨d,j⟩ p.2) :=
      ((continuous_Yk ⟨d,j⟩).comp
        (continuous_subtype_val.comp continuous_snd)).stronglyMeasurable
    have integrand : StronglyMeasurable (fun p : (Phys × Phys) × Ω =>
        Yk ⟨d,j⟩ p.2 • f (‖p.1.1‖ • (p.2 : Phys), p.1.2)) :=
      harm.smul (hf.comp_measurable args)
    change StronglyMeasurable (fun z : Phys × Phys =>
      ∫ ω : Ω, Yk ⟨d,j⟩ ω • f (‖z.1‖ • (ω : Phys), z.2) ∂sphMeasure)
    exact integrand.integral_prod_right'
  unfold partialWave
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  exact (((continuous_Yk ⟨d,j⟩).measurable.comp measurable_unitDir).comp
    measurable_fst).stronglyMeasurable.smul (coeff j)

namespace GroundCell

/-- Measurability of the actual pointwise gauged tail, including the
sphere integrals. No product-space representative is substituted. -/
theorem twoHoleGaugedAngularTail_stronglyMeasurable {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
    (c R : Phys) (ζ : ℝ) (k : ℕ) :
    StronglyMeasurable (Γ.twoHoleGaugedAngularTail hn c R ζ k) := by
  let S := Λ.supercell l hl
  have hargs : Measurable (fun z : Phys × Phys =>
      (cellPoint S (c + z.1), cellPoint S (R + z.2))) :=
    ((measurable_cellPoint S).comp (measurable_const.add measurable_fst)).prodMk
      ((measurable_cellPoint S).comp (measurable_const.add measurable_snd))
  have hcol : StronglyMeasurable (Γ.twoHoleChartColumn hn c R) := by
    have eq : Γ.twoHoleChartColumn hn c R = (Γ.twoColumn hn) ∘
        (fun z : Phys × Phys => (cellPoint S (c + z.1), cellPoint S (R + z.2))) := by
      funext z
      simp only [Function.comp_apply, twoHoleChartColumn, S, cellPoint_add]
    rw [eq]
    exact (Γ.twoColumn_stronglyMeasurable hn).comp_measurable hargs
  have htail : StronglyMeasurable (Γ.twoHoleAngularTail hn c R k) := by
    unfold twoHoleAngularTail
    refine hcol.sub (Finset.stronglyMeasurable_fun_sum _ fun d _ => ?_)
    exact stronglyMeasurable_partialWave_prod d _ hcol
  have hg : Continuous (fun z : Phys × Phys => Real.exp (ζ * ‖z.2‖)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.comp continuous_snd))
  unfold twoHoleGaugedAngularTail
  exact hg.stronglyMeasurable.smul htail

end GroundCell

namespace ColumnEngine

local notation "volX" => (volume : Measure Phys)
local notation "volXY" => (volume : Measure (Phys × Phys))

/-- Join a full-fibre joint read and a nested native plateau read.
Measurability is required of the two actual joint outputs, not of
the pointwise curried representative used to identify them. -/
theorem plateau_product_read_of_nested {K : Type*} [NormedAddCommGroup K]
    {A B : Set Phys} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (raw : Phys → Phys → K) (u v : Phys × Phys → K)
    (hu : AEStronglyMeasurable u volXY) (hv : StronglyMeasurable v)
    (read : ∀ᵐ x ∂volX, raw x =ᵐ[volX] fun y => u (x,y))
    (native : ∀ᵐ x ∂volX, x ∈ A → ∀ᵐ y ∂volX, y ∈ B → raw x y = v (x,y)) :
    ∀ᵐ z ∂volXY, z.1 ∈ A → z.2 ∈ B → u z = v z := by
  let u' := hu.mk u
  have hu' : StronglyMeasurable u' := hu.stronglyMeasurable_mk
  have eq : u =ᵐ[volXY] u' := hu.ae_eq_mk
  have onProd : u =ᵐ[(volX).prod volX] u' := by
    rw [← Measure.volume_eq_prod Phys Phys]
    exact eq
  have slices := Measure.ae_ae_eq_curry_of_prod onProd
  have nested : ∀ᵐ x ∂((volX).restrict A), ∀ᵐ y ∂((volX).restrict B), u' (x,y) = v (x,y) := by
    apply (ae_restrict_iff' hA).2
    filter_upwards [read, native, slices] with x hr hn hm
    intro hx
    apply (ae_restrict_iff' hB).2
    filter_upwards [hr, hn hx, hm] with y hry hny hmy
    intro hy
    exact hmy.symm.trans (hry.symm.trans (hny hy))
  have product : ∀ᵐ z ∂(((volX).restrict A).prod ((volX).restrict B)), u' z = v z :=
    (Measure.ae_prod_iff_ae_ae (hu'.measurableSet_eq_fun hv)).2 nested
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod Phys Phys] at product
  have localRead := (ae_restrict_iff' (hA.prod hB)).1 product
  filter_upwards [eq, localRead] with z hz he
  intro hx hy
  exact hz.trans (he ⟨hx,hy⟩)

end ColumnEngine
end ThermalCrystals.Ground

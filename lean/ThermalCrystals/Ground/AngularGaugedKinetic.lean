module

public import ThermalCrystals.Ground.AngularGaugedFibre
public import ThermalCrystals.Ground.MultiplierSiteCharge
public import ThermalCrystals.Ground.MultiplierWeakGreen

/-! # The transverse gauged kinetic energy against a H¹ test -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
namespace ColumnRegularity
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "μ" => (volume : Measure Phys)

/-- Integration by parts on A H² section, against a compact H¹ test.
All integrals use its specified Hilbert-valued representatives. -/
theorem hessian_test (d : Fin 3 → Phys → K) (dd : Fin 3 → Fin 3 → Phys → K)
    (v : Phys → K) (dv : Fin 3 → Phys → K) (md : ∀ i, MemLp (d i) 2 μ)
    (mdd : ∀ i j, MemLp (dd i j) 2 μ) (wd : ∀ i, HasHilbertWeakGradient (d i) (dd i))
    (mv : MemLp v 2 μ) (mdv : ∀ i, MemLp (dv i) 2 μ) (wv : HasHilbertWeakGradient v dv)
    {s : Set Phys} (cs : IsCompact s) (sv : ∀ᵐ x ∂μ, x∉s → v x=0) :
    (∑ i, ∫ x, ⟪dv i x,d i x⟫_ℂ) = -∫ x, ⟪v x,∑ i, dd i i x⟫_ℂ := by
  let u i := (md i).toLp (d i)
  let g i j := (mdd i j).toLp (dd i j)
  let p : ProductChartGraph 3 K K := ((mv.toLp v),fun i => (mdv i).toLp (dv i))
  have weak := chartWeakGradient_congr_ae wv (Filter.EventuallyEq.symm mv.coeFn_toLp)
    (fun i => Filter.EventuallyEq.symm (mdv i).coeFn_toLp)
  have sup : ∀ᵐ x ∂μ, x∉s → p.1 x=0 := by
    filter_upwards [mv.coeFn_toLp,sv] with x h e
    exact fun b => h.trans (e b)
  have pair {a b : Phys → K} (ma : MemLp a 2 μ) (mb : MemLp b 2 μ) :
      ⟪ma.toLp a,mb.toLp b⟫_ℂ=∫ x, ⟪a x,b x⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ma.coeFn_toLp,mb.coeFn_toLp] with x h e
    rw [h,e]
  have row (i : Fin 3) : (∫ x, ⟪dv i x,d i x⟫_ℂ) = -∫ x, ⟪v x,dd i i x⟫_ℂ := by
    have du := chartWeakGradient_congr_ae (wd i) (Filter.EventuallyEq.symm (md i).coeFn_toLp)
      (fun j => Filter.EventuallyEq.symm (mdd i j).coeFn_toLp)
    have byp := chart_integral_gradient_by_parts (u i) (g i) du p weak cs sup i
    have h := congrArg (starRingEnd ℂ) byp
    simp only [map_neg,inner_conj_symm] at h
    exact (pair (mdv i) (md i)).symm.trans (h.trans (congrArg Neg.neg (pair mv (mdd i i))))
  have I (i : Fin 3) : Integrable (fun x => ⟪v x,dd i i x⟫_ℂ) μ := by
    apply (L2.integrable_inner (𝕜:=ℂ) (mv.toLp v) ((mdd i i).toLp _)).congr
    filter_upwards [mv.coeFn_toLp,(mdd i i).coeFn_toLp] with x h e
    rw [h,e]
  simp_rw [row,inner_sum]
  rw [Finset.sum_neg_distrib,integral_finsetSum _ (fun i _ => I i)]

end ColumnRegularity

open ColumnRegularity Interacting
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "μ" => (volume : Measure Phys)

/-- On a common full-measure set of first-tag displacements, the transverse
kinetic energy of the y-gauged Γ is the pairing of its Hessian
with every compact H¹ transverse test, including tests through the second pole. -/
theorem twoColumn_yGauge_kinetic_test (Γ : GroundCell M l hl) (hn : 2≤N) (T : K →L[ℂ] K)
    (c R : Phys) (ζ : ℝ) (cut : FieldTagCutoffs S) :
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let d := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let dd := Γ.chartYSliceDD hn T R cut.χ cut.η Γ.cell.ψ
    ∀ᵐ x ∂μ, ∀ (v : Phys → K) (dv : Fin 3 → Phys → K),
      MemLp v 2 μ → (∀ i, MemLp (dv i) 2 μ) → HasHilbertWeakGradient v dv →
      ∀ s : Set Phys, IsCompact s → (∀ᵐ y ∂μ, y∉s → v y=0) →
      (∑ i, ∫ y, ⟪dv i y,cuspGaugeD ζ (f (x+c)) (d (x+c)) i y⟫_ℂ) =
        -∫ y, ⟪v y,∑ i, cuspGaugeDD ζ (f (x+c)) (d (x+c)) (dd (x+c)) i i y⟫_ℂ := by
  intro f d dd
  have h := Γ.twoColumn_yGauge_H2 hn T R ζ cut.b cut.d cut.sx cut.sy cut.cx cut.cy cut.ix cut.iy
  filter_upwards [(measurePreserving_add_right μ c).quasiMeasurePreserving.ae h] with x hw
  intro v dv mv mdv wv s cs sv
  exact hessian_test _ _ v dv hw.2.1 hw.2.2.1 hw.2.2.2.2 mv mdv wv cs sv

end GroundCell
end ThermalCrystals.Ground

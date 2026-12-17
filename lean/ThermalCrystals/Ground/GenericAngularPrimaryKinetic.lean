import ThermalCrystals.Ground.GenericMultiplierTagTrace
import ThermalCrystals.Ground.GenericMultiplierTagDerivatives
import ThermalCrystals.Ground.GenericAngularGaugedKinetic

/-! # The primary kinetic energy in the y-gauged ground chart -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
open private ae_section_memLp from ThermalCrystals.Ground.GenericAngularGroundColumn
open private twoTag_cutoff_gradient twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private weak_add from ThermalCrystals.Ground.HilbertSobolevCutoff
open private cd cd_smooth from ThermalCrystals.Ground.GenericAngularGroundGaugeSlice
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "Fam" => ℕ → SpaceSpinL2 S N
local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

private def sectorX (hn : 2≤N) (u : Fam) (i : Fin 3) : Fam :=
  fun k => hardySectorGradient S (u k) (tagSlotFirst (n:=N-2) (by omega)) i

/-- A primary section and its physical first and second derivatives. -/
def chartXSlice (hn : 2≤N) (T : K →L[ℂ] K) (c R : Phys) (χ η : Phys → ℝ) (u : Fam) (y x : Phys) :=
  T (twoTagChartLift S χ η (Γ.twoLevelColumn hn u) (x+c,y+R))

def chartXSliceD (hn : 2≤N) (T : K →L[ℂ] K) (c R : Phys) (χ η : Phys → ℝ) (u : Fam)
    (y : Phys) (i : Fin 3) (x : Phys) :=
  Γ.chartXSlice hn T c R (cd χ i) η u y x + Γ.chartXSlice hn T c R χ η (sectorX hn u i) y x

def chartXSliceDD (hn : 2≤N) (T : K →L[ℂ] K) (c R : Phys) (χ η : Phys → ℝ) (u : Fam)
    (y : Phys) (i j : Fin 3) (x : Phys) :=
  Γ.chartXSliceD hn T c R (cd χ i) η u y j x + Γ.chartXSliceD hn T c R χ η (sectorX hn u i) y j x

private theorem primary_family_weak (hn : 2≤N) (T : K →L[ℂ] K) (c R : Phys) (χ η : Phys → ℝ)
    (u : Fam) (hu : ∀ k, sectorMemH1 S (u k)) (b b' : Fin 3 → ℝ) (sx : ContDiff ℝ ∞ χ) (sy : Continuous η)
    (cx : HasCompactSupport χ) (cy : HasCompactSupport η) (ix : tsupport χ ⊆ hardyChartRegion S b)
    (iy : tsupport η ⊆ hardyChartRegion S b') :
    ∀ᵐ y ∂μ, MemLp (Γ.chartXSlice hn T c R χ η u y) 2 μ ∧
      (∀ i, MemLp (Γ.chartXSliceD hn T c R χ η u y i) 2 μ) ∧
      HasHilbertWeakGradient (Γ.chartXSlice hn T c R χ η u y) (Γ.chartXSliceD hn T c R χ η u y) := by
  let f := twoTagChartLift S χ η (Γ.twoLevelColumn hn u)
  let d i := fun p => twoTagChartLift S (cd χ i) η (Γ.twoLevelColumn hn u) p +
    twoTagChartLift S χ η (Γ.twoLevelColumn hn (sectorX hn u i)) p
  have mf : MemLp f 2 ν := twoTagChartLift_memLp S b b' sx.continuous sy cx cy ix iy (Γ.twoLevelColumn_memLp hn u)
  have md (i : Fin 3) : MemLp (d i) 2 ν := by
    have e := twoTag_cutoff_gradient sx cx i
    exact (twoTagChartLift_memLp S b b' e.1 sy e.2.1 cy (e.2.2.trans ix) iy (Γ.twoLevelColumn_memLp hn u)).add
      (twoTagChartLift_memLp S b b' sx.continuous sy cx cy ix iy (Γ.twoLevelColumn_memLp hn (sectorX hn u i)))
  have swap : MeasurePreserving Prod.swap ν ν := Measure.measurePreserving_swap
  have sw := family_productChart_first Γ hn u hu b b' χ η sx cx ix iy
  have slice : ∀ᵐ y ∂μ, MemLp (fun x => T (f (x,y))) 2 μ ∧
      (∀ i, MemLp (fun x => T (d i (x,y))) 2 μ) ∧ HasHilbertWeakGradient (fun x => T (f (x,y))) (fun i x => T (d i (x,y))) := by
    filter_upwards [sw,ae_section_memLp (mf.comp_measurePreserving swap),
      ae_all_iff.mpr (fun i => ae_section_memLp ((md i).comp_measurePreserving swap))] with y w h e
    exact ⟨T.comp_memLp' h,fun i => T.comp_memLp' (e i),chartWeak_map T h e w⟩
  filter_upwards [(measurePreserving_add_right μ R).quasiMeasurePreserving.ae slice] with y h
  have eqn (i : Fin 3) : (fun x : Phys => T (d i (x+c,y+R)))=Γ.chartXSliceD hn T c R χ η u y i := by
    funext x
    exact map_add ..
  have w := weakGradient_translate c h.2.2
  refine ⟨h.1.comp_measurePreserving (measurePreserving_add_right μ c),fun i => ?_,?_⟩
  · rw [←eqn]
    exact (h.2.1 i).comp_measurePreserving (measurePreserving_add_right μ c)
  · exact chartWeakGradient_congr_ae w .rfl (fun i => .of_forall (congrFun (eqn i)))

private theorem primary_H2 (hn : 2≤N) (T : K →L[ℂ] K) (c R : Phys) (cut : FieldTagCutoffs S) :
    let d := Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ
    let dd := Γ.chartXSliceDD hn T c R cut.χ cut.η Γ.cell.ψ
    ∀ᵐ y ∂μ, (∀ i, MemLp (d y i) 2 μ) ∧ (∀ i j, MemLp (dd y i j) 2 μ) ∧
      ∀ i, HasHilbertWeakGradient (d y i) (dd y i) := by
  intro d dd
  let _ := InnerProductSpace.rclikeToReal ℂ K
  let u := Γ.cell.ψ
  have hu k := (Γ.cell.graph k).memH1
  have hdu (i : Fin 3) (k : ℕ) := graph_gradient_memH1 S (u k) (Γ.cell.graph k) (tagSlotFirst (n:=N-2) (by omega)) i
  have der i := Γ.primary_family_weak hn T c R cut.χ cut.η (sectorX hn u i) (hdu i) cut.b cut.d
    cut.sx cut.sy.continuous cut.cx cut.cy cut.ix cut.iy
  have mask (i : Fin 3) := Γ.primary_family_weak hn T c R (cd cut.χ i) cut.η u hu cut.b cut.d
    (cd_smooth cut.sx i) cut.sy.continuous (twoTag_cutoff_gradient cut.sx cut.cx i).2.1 cut.cy
      ((twoTag_cutoff_gradient cut.sx cut.cx i).2.2.trans cut.ix) cut.iy
  filter_upwards [ae_all_iff.mpr der,ae_all_iff.mpr mask] with y du dm
  have m i : MemLp (d y i) 2 μ := (dm i).1.add (du i).1
  have mm i j : MemLp (dd y i j) 2 μ := ((dm i).2.1 j).add ((du i).2.1 j)
  have sw i : HasHilbertWeakGradient (d y i) (dd y i) :=
    weak_add (dm i).1 (du i).1 (dm i).2.1 (du i).2.1 (dm i).2.2 (du i).2.2
  exact ⟨m,mm,sw⟩

private theorem primary_test_scaled {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (r : ℝ) (d : Fin 3 → Phys → B) (dd : Fin 3 → Fin 3 → Phys → B)
    (h : (∀ i, MemLp (d i) 2 μ) ∧ (∀ i j, MemLp (dd i j) 2 μ) ∧ ∀ i, HasHilbertWeakGradient (d i) (dd i))
    (v : Phys → B) (dv : Fin 3 → Phys → B) (mv : MemLp v 2 μ) (mdv : ∀ i, MemLp (dv i) 2 μ)
    (wv : HasHilbertWeakGradient v dv) (s : Set Phys) (cs : IsCompact s) (supp : ∀ᵐ x ∂μ, x∉s → v x=0) :
    (∑ i, ∫ x, ⟪dv i x,r • d i x⟫_ℂ) = -∫ x, ⟪v x,∑ i, r • dd i i x⟫_ℂ :=
  physical_hessian_test (fun i x => r • d i x) (fun i j x => r • dd i j x)
    v dv (fun i => (h.1 i).const_smul r) (fun i j => (h.2.1 i j).const_smul r)
    (fun i => HasHilbertWeakGradient.real_smul (h.2.2 i) r) mv mdv wv cs supp

/-- In each physical second-tag slice, integration by parts for the first
tag acts on the true sector derivatives. The second-site gauge is a constant
on that slice and costs no primary derivative. -/
theorem twoColumn_yGauge_primary_kinetic_test (hn : 2≤N) (T : K →L[ℂ] K) (c R : Phys) (ζ : ℝ)
    (cut : FieldTagCutoffs S) :
    let d := Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ
    let dd := Γ.chartXSliceDD hn T c R cut.χ cut.η Γ.cell.ψ
    ∀ᵐ y ∂μ, ∀ (v : Phys → K) (dv : Fin 3 → Phys → K),
      MemLp v 2 μ → (∀ i, MemLp (dv i) 2 μ) → HasHilbertWeakGradient v dv →
      ∀ s : Set Phys, IsCompact s → (∀ᵐ x ∂μ, x∉s → v x=0) →
      (∑ i, ∫ x, ⟪dv i x,cuspGauge ζ y • d y i x⟫_ℂ) =
        -∫ x, ⟪v x,∑ i, cuspGauge ζ y • dd y i i x⟫_ℂ := by
  intro d dd
  apply (Γ.primary_H2 hn T c R cut).mono
  intro y hy v dv mv mdv wv s cs supp
  exact primary_test_scaled (cuspGauge ζ y) (d y) (dd y) hy v dv mv mdv wv s cs supp

end GroundCell
end ThermalCrystals.Ground

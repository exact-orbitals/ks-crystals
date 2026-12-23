module

public import ThermalCrystals.Ground.MultiplierTagTrace
public import ThermalCrystals.Ground.MultiplierTagDerivatives
public import ThermalCrystals.Ground.AngularChartTranslation
public import ThermalCrystals.Ground.AngularGroundColumn
public import ThermalCrystals.Ground.MultiplierTagChart
public import ThermalCrystals.Ground.MultiplierGroundChartJet

/-! # Second-tag H² of the gauged original ground column through the nucleus -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground
open Interacting ColumnRegularity
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "Fam" => ℕ → SpaceSpinL2 S N
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure (Phys × Phys))

/-- The sector gradient in a Cartesian direction of the second tag. -/
def secondTagGradient (hN : 2≤N) (u : Fam) (i : Fin 3) : Fam :=
  fun k => hardySectorGradient S (u k) (secondTagIndex (n:=N-2) (by omega)) i

/-- A tagged section in displacement coordinates, with a fixed operator on
spectators and both tag cutoffs. -/
def chartYSlice (hN : 2≤N) (T : K →L[ℂ] K) (R : Phys) (χ η : Phys → ℝ) (u : Fam)
    (x y : Phys) : K := T (twoTagChartLift S χ η (Γ.twoLevelColumn hN u) (x,y+R))

/-- A Cartesian derivative of the cutoff. -/
def gradientComponent (η : Phys → ℝ) (i : Fin 3) (y : Phys) := gradient η y i
theorem gradientComponent_smooth {η : Phys → ℝ} (h : ContDiff ℝ ∞ η) (i : Fin 3) : ContDiff ℝ ∞ (gradientComponent η i) :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Phys →L[ℝ] ℝ).contDiff.comp
    ((InnerProductSpace.toDual ℝ Phys).symm.contDiff.comp (h.fderiv_right (by simp)))

/-- The first derivative of the cutoff section in the second tag coordinate. -/
def chartYSliceD (hN : 2≤N) (T : K →L[ℂ] K) (R : Phys) (χ η : Phys → ℝ) (u : Fam)
    (x : Phys) (i : Fin 3) (y : Phys) : K :=
  Γ.chartYSlice hN T R χ (gradientComponent η i) u x y + Γ.chartYSlice hN T R χ η (secondTagGradient hN u i) x y

/-- The second derivative of the cutoff section in the second tag coordinate. -/
def chartYSliceDD (hN : 2≤N) (T : K →L[ℂ] K) (R : Phys) (χ η : Phys → ℝ) (u : Fam)
    (x : Phys) (i j : Fin 3) (y : Phys) : K :=
  Γ.chartYSliceD hN T R χ (gradientComponent η i) u x j y + Γ.chartYSliceD hN T R χ η (secondTagGradient hN u i) x j y

private theorem family_slice_H1 (hN : 2≤N) (T : K →L[ℂ] K) (R : Phys) (u : Fam)
    (hu : ∀ k, sectorMemH1 S (u k)) (b b' : Fin 3 → ℝ) {χ η : Phys → ℝ}
    (sχ : ContDiff ℝ ∞ χ) (sη : ContDiff ℝ ∞ η) (cχ : HasCompactSupport χ) (cη : HasCompactSupport η)
    (iχ : tsupport χ ⊆ hardyChartRegion S b) (iη : tsupport η ⊆ hardyChartRegion S b') :
    ∀ᵐ x ∂volY, MemLp (Γ.chartYSlice hN T R χ η u x) 2 volY ∧
      (∀ i, MemLp (Γ.chartYSliceD hN T R χ η u x i) 2 volY) ∧
      HasHilbertWeakGradient (Γ.chartYSlice hN T R χ η u x) (Γ.chartYSliceD hN T R χ η u x) := by
  let f := twoTagChartLift S χ η (Γ.twoLevelColumn hN u)
  let d i := fun z => twoTagChartLift S χ (gradientComponent η i) (Γ.twoLevelColumn hN u) z +
    twoTagChartLift S χ η (Γ.twoLevelColumn hN (secondTagGradient hN u i)) z
  obtain ⟨m,_,_⟩ := Γ.twoFamily_jointChart_H1 hN u hu b b' sχ sη cχ cη iχ iη
  have mf : MemLp f 2 volP := by
    simpa only [f,Function.comp_def,jointTagCoords.apply_symm_apply] using m.comp_measurePreserving jointTagCoords_symm_preserving
  have md (i : Fin 3) : MemLp (d i) 2 volP := by
    have de := twoTag_cutoff_gradient sη cη i
    exact (twoTagChartLift_memLp S b b' sχ.continuous de.1 cχ de.2.1 iχ (de.2.2.trans iη)
      (Γ.twoLevelColumn_memLp hN u)).add (twoTagChartLift_memLp S b b' sχ.continuous sη.continuous cχ cη
        iχ iη (Γ.twoLevelColumn_memLp hN (secondTagGradient hN u i)))
  have sw := family_productChart_second Γ hN u hu b b' χ η sη cη iχ iη
  have shift := measurePreserving_add_right volY R
  filter_upwards [ae_section_memLp mf,ae_all_iff.mpr (fun i => ae_section_memLp (md i)),sw] with x h ds w
  let F := Γ.chartYSlice hN T R χ η u x
  let G := Γ.chartYSliceD hN T R χ η u x
  have e (i : Fin 3) : (fun y : Phys => T (d i (x,y+R)))=G i := by funext y; exact map_add ..
  have weak := weakGradient_translate R (chartWeak_map T h ds w)
  refine ⟨(T.comp_memLp' h).comp_measurePreserving shift,fun i => ?_,?_⟩
  · change MemLp (G i) 2 volY
    rw [←e i]
    exact (T.comp_memLp' (ds i)).comp_measurePreserving shift
  · exact chartWeakGradient_congr_ae weak .rfl (fun i => .of_forall (congrFun (e i)))

/-- The cut-off ordered ground column has the two weak transverse
derivative levels required by the Coulomb gauge. The origin is the
second tag centre R, and there is no boundary or singular-integrability input. -/
theorem twoColumn_yGauge_H2 (hN : 2≤N) (T : K →L[ℂ] K) (R : Phys) (ζ : ℝ)
    (b b' : Fin 3 → ℝ) {χ η : Phys → ℝ} (sχ : ContDiff ℝ ∞ χ) (sη : ContDiff ℝ ∞ η)
    (cχ : HasCompactSupport χ) (cη : HasCompactSupport η)
    (iχ : tsupport χ ⊆ hardyChartRegion S b) (iη : tsupport η ⊆ hardyChartRegion S b') :
    let f := Γ.chartYSlice hN T R χ η Γ.cell.ψ
    let d := Γ.chartYSliceD hN T R χ η Γ.cell.ψ
    let dd := Γ.chartYSliceDD hN T R χ η Γ.cell.ψ
    ∀ᵐ x ∂volY,
      let v := fun y => cuspGauge ζ y • f x y
      let g := cuspGaugeD ζ (f x) (d x)
      let h := cuspGaugeDD ζ (f x) (d x) (dd x)
      MemLp v 2 volY ∧ (∀ i, MemLp (g i) 2 volY) ∧ (∀ i j, MemLp (h i j) 2 volY) ∧
      HasHilbertWeakGradient v g ∧ ∀ i, HasHilbertWeakGradient (g i) (h i) := by
  intro f d dd
  let u := Γ.cell.ψ
  have hu k := (Γ.cell.graph k).memH1
  have hdu (i : Fin 3) (k : ℕ) := graph_gradient_memH1 S (u k) (Γ.cell.graph k) (secondTagIndex (n:=N-2) (by omega)) i
  have core := Γ.family_slice_H1 hN T R u hu b b' sχ sη cχ cη iχ iη
  have der (i : Fin 3) := Γ.family_slice_H1 hN T R (secondTagGradient hN u i) (hdu i) b b' sχ sη cχ cη iχ iη
  have mask (i : Fin 3) := Γ.family_slice_H1 hN T R u hu b b' sχ (gradientComponent_smooth sη i) cχ
    (twoTag_cutoff_gradient sη cη i).2.1 iχ ((twoTag_cutoff_gradient sη cη i).2.2.trans iη)
  obtain ⟨B,hB⟩ := cη.isBounded.subset_closedBall R
  have zs (y : Phys) (hy : B<‖y‖) : y+R∉tsupport η := by
    intro e
    have h := Metric.mem_closedBall.mp (hB e)
    simp only [dist_eq_norm,add_sub_cancel_right,not_le.mpr hy] at h
  have zero (t : Phys → ℝ) (sub : tsupport t ⊆ tsupport η) (w : Fam) (x y : Phys) (hy : B<‖y‖) :
      Γ.chartYSlice hN T R χ t w x y=0 := by
    simp [chartYSlice,twoTagChartLift,image_eq_zero_of_notMem_tsupport (fun ht => zs y hy (sub ht))]
  have s₁ (i : Fin 3) : tsupport (gradientComponent η i) ⊆ tsupport η := (twoTag_cutoff_gradient sη cη i).2.2
  have s₂ (i j : Fin 3) : tsupport (gradientComponent (gradientComponent η i) j) ⊆ tsupport η :=
    (twoTag_cutoff_gradient (gradientComponent_smooth sη i) (twoTag_cutoff_gradient sη cη i).2.1 j).2.2.trans (s₁ i)
  filter_upwards [core,ae_all_iff.mpr der,ae_all_iff.mpr mask] with x uc ud um
  let _ := InnerProductSpace.rclikeToReal ℂ K
  have mdd i j : MemLp (dd x i j) 2 volY := ((um i).2.1 j).add ((ud i).2.1 j)
  have wd i : HasHilbertWeakGradient (d x i) (dd x i) :=
    HasHilbertWeakGradientN_add (um i).1 (ud i).1 (um i).2.1 (ud i).2.1 (um i).2.2 (ud i).2.2
  apply cuspGauge_H2 ζ B uc.1 uc.2.1 mdd uc.2.2 wd
  · exact .of_forall fun y hy => zero η (fun _ h => h) u x y hy
  · intro i
    exact .of_forall fun y hy => by simp only [chartYSliceD,zero _ (s₁ i) _ _ _ hy,zero _ (fun _ h => h) _ _ _ hy,add_zero]
  · intro i j
    exact .of_forall fun y hy => by simp only [dd,chartYSliceDD,chartYSliceD,zero _ (s₂ i j) _ _ _ hy,
      zero _ (s₁ i) _ _ _ hy,zero _ (s₁ j) _ _ _ hy,zero _ (fun _ h => h) _ _ _ hy,add_zero]

end GroundCell
end ThermalCrystals.Ground

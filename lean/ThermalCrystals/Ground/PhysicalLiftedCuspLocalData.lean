import ThermalCrystals.Ground.PhysicalLiftedCuspGraph
import ThermalCrystals.Ground.LiftPhysicalEnergyStep

/-! # The gauged state and source rows on the physical chart plateau -/

noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private expCut_mem from ThermalCrystals.Ground.PhysicalLiftedCuspGraph

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A compactly localized radial exponential times a genuine source column. -/
def cuspSourceColumn (κ : ℝ) (χ : Cutoff n) (f : Column n H) : Column n H :=
  (expCut_mem κ χ f).toLp _

theorem cuspSourceColumn_plateau (κ : ℝ) (χ : Cutoff n) (f : Column n H) (U : Set (Space n))
    (plateau : ∀ x∈U, ⇑χ=ᶠ[𝓝 x] fun _ => 1) :
    ∀ᵐ x ∂volume, x∈U → cuspSourceColumn κ χ f x=cuspGauge κ x • f x := by
  filter_upwards [(expCut_mem κ χ f).coeFn_toLp,cutColumn_ae χ f] with x e c
  intro hx
  change ((expCut_mem κ χ f).toLp _) x=_
  simp only [e,c,(plateau x hx).eq_of_nhds,one_smul]

private theorem plateau_column {n : ℕ} {U : Set (Space n)} (χ : Cutoff n)
    (plateau : ∀ x∈U, ⇑χ=ᶠ[𝓝 x] fun _ => 1) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : Column n E) :
      ∀ᵐ x ∂volume, x∈U → cutColumn χ f x=f x := by
    filter_upwards [cutColumn_ae χ f] with x h
    exact fun hx => h.trans (by simp [(plateau x hx).eq_of_nhds])

/-- On the chart one genuine graph has the gauged transverse field, the gauged
ambient field and every signed product-rule derivative of the original graph. -/
theorem exists_cusp_on_plateau (hn : 2≤n) (I : F →L[ℝ] H) (κ : ℝ) (χ : Cutoff n) (w : energyGraph n I)
    (U : Set (Space n)) (plateau : ∀ x∈U, ⇑χ=ᶠ[𝓝 x] fun _ => 1) :
    ∃ v : energyGraph n I, (∀ᵐ x ∂volume, x∈U → energyTransverse I v x=cuspGauge κ x • energyTransverse I w x) ∧
      (∀ᵐ x ∂volume, x∈U → energyValue I v x=cuspGauge κ x • energyValue I w x) ∧
      ∀ i, ∀ᵐ x ∂volume, x∈U → energyGradient I i v x =
        (κ*cuspDirection i x) • (cuspGauge κ x • energyValue I w x)+cuspGauge κ x • energyGradient I i w x := by
  obtain ⟨v,vt,vv,dv⟩ := exists_lifted_cusp_energy hn I κ χ w
  rw [cutEnergy_transverse] at vt
  rw [cutEnergy_value] at vv
  refine ⟨v,?_,?_,?_⟩
  · filter_upwards [vt,plateau_column χ plateau (energyTransverse I w)] with x e h
    intro hx
    exact e.trans (congrArg (cuspGauge κ x • ·) (h hx))
  · filter_upwards [vv,plateau_column χ plateau (energyValue I w)] with x e h
    intro hx
    exact e.trans (congrArg (cuspGauge κ x • ·) (h hx))
  · intro i
    have q := dv i
    rw [cutEnergy_gradient,cutEnergy_value] at q
    filter_upwards [q,plateau_column χ plateau (energyValue I w),plateau_column χ plateau (energyGradient I i w),
      Lp.coeFn_add (cutColumn (cutDeriv i χ) (energyValue I w)) (cutColumn χ (energyGradient I i w)),
      cutColumn_ae (cutDeriv i χ) (energyValue I w)] with x e value grad sum mask
    intro hx
    have dχ : cutDeriv i χ x=0 := by
      change fderiv ℝ (⇑χ) x (EuclideanSpace.single i 1)=0
      rw [(plateau x hx).fderiv_eq]
      simp
    simp only [e,sum,Pi.add_apply,value hx,grad hx,mask,dχ,zero_smul,zero_add]

private theorem drift_mem (κ : ℝ) (i : Fin n) (v : Column n H) :
    MemLp (fun x => liftDriftComponent κ i x • v x) 2 volume := by
  have eq (x : Space n) : liftDriftComponent κ i x=κ*cuspDirection i x := by
    simp only [liftDriftComponent,cuspDirection,div_eq_mul_inv,mul_comm (‖x‖⁻¹) (x i)]
  simp only [eq]
  exact ((cuspDirection_memLp_top i).const_mul κ).smul (r:=2) (Lp.memLp v)

theorem originalDriftForcing_read (I : F →L[ℝ] H) (κ : ℝ) (f : Column n H) (w : energyGraph n I) :
    ⇑(originalDriftForcing I κ (⇑f) w)=ᵐ[volume] fun x =>
      f x - (∑ i, (κ*cuspDirection i x) • energyGradient I i w x)+(κ^2/2) • energyValue I w x := by
  let t := fun i => jetColumn (fun x => liftDriftComponent κ i x • energyGradient I i w x)
  let q := (-1:ℝ) • ∑ i, t i
  let m := (κ^2/2) • energyValue I w
  filter_upwards [Lp.coeFn_add (jetColumn (⇑f)+q) m,Lp.coeFn_add (jetColumn (⇑f)) q,
    Lp.coeFn_smul (-1:ℝ) (∑ i, t i),Lp.coeFn_smul (κ^2/2) (energyValue I w),
    Lp.coeFn_finsetSum Finset.univ t,jetColumn_ae (Lp.memLp f),
    ae_all_iff.mpr (fun i => jetColumn_ae (drift_mem κ i (energyGradient I i w)))] with x a b c d e j cols
  change ((jetColumn (⇑f)+q)+m : Column n H) x=_
  rw [a]
  simp only [Pi.add_apply,b,j]
  have rq : q x=-(∑ i, (κ*cuspDirection i x) • energyGradient I i w x) := by
    change ((-1:ℝ) • ∑ i, t i : Column n H) x=_
    rw [c]
    simp only [Pi.smul_apply,neg_one_smul,e,Finset.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change jetColumn (fun y => liftDriftComponent κ i y • energyGradient I i w y) x=_
    rw [cols i]
    simp [liftDriftComponent,cuspDirection,div_eq_mul_inv,mul_comm]
  have rm : m x=(κ^2/2) • energyValue I w x := d
  rw [rq,rm,sub_eq_add_neg]

end ThermalCrystals.Ground.LiftRegularity

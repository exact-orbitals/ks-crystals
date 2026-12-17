import ThermalCrystals.SharedWardColumnLimits
import ThermalCrystals.SharedWardCollisionChart
import ThermalCrystals.SharedWardRelativeMultiplier
import ThermalCrystals.SharedWardPairProfile
import ThermalCrystals.MeasurableEigen

/-! Full supercell weak force of the actual singular electronic residual,
with no omitted diagonal crossing and without regularity of the Gibbs measure. -/
noncomputable section
open MeasureTheory Set Complex Filter Topology Metric
open scoped ComplexConjugate ENNReal ContDiff
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

/-- Both arguments of the true periodic short kernel enter through their
relative position. The sign keeps track of the moving endpoint. -/
theorem periodic_short_pair_ward (S : Lattice) (b : Fin 3 → ℝ)
    {R : ℝ} {η : Phys → ℝ} (hη : GreenSmear R η) (hN : NewtonEnclosedMassLaw)
    (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b)
    (i j t : Fin N) (ne : j≠i) (e : Fin 3) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    let δ (q : SectorConfig N) := (q i).1-(q j).1
    let D := WardPilot.first S u t e
    let V := periodizedSmear S (shortKernel η)
    let P := periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1))
    (∫ q, (V (δ q):ℂ)*tagMode t k q*(I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q)
      ∂fermionConfigMeasure S N) = -(pairSign i j t:ℂ)*
      (∫ q, (P (δ q):ℂ)*tagMode t k q*(conj (u q)*u q) ∂fermionConfigMeasure S N) := by
  intro δ D V P
  let μ := fermionConfigMeasure S N
  let p := hardyChartPosition S b
  let z q := p (δ q)
  let v := EuclideanSpace.single e (1:ℝ)
  let A q := tagMode t k q*(I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q)
  let B q := tagMode t k q*(conj (u q)*u q)
  have mp := (measurePreserving_hardyChartPosition S b).measurable
  have mδ : Measurable δ := by dsimp only [δ]; fun_prop
  have qm : QuasiMeasurePreserving δ μ μcell := by
    cases N with
    | zero => exact i.elim0
    | succ n =>
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ne
      exact PhysicalBoundary.exterior_centered_tag S i (fun q => (q a).1) (measurable_fst.comp (measurable_pi_apply a))
  have nz : ∀ᵐ q ∂μ, z q≠0 := by
    have off : ∀ᵐ x ∂μcell, x≠(0:Cell) := by simpa only [ae_iff,not_not,ofPred_eq_eq_singleton] using MeasurableEigen.cell_singleton 0
    filter_upwards [qm.ae off] with q hq
    intro zero
    have h := (chart_relative_inverse S b).2 (δ q)
    rw [show hardyChartPosition S b (δ q)=0 from zero] at h
    apply hq
    rw [←h]
    change toCell (S.A⁻¹.mulVec 0)=0
    rw [Matrix.mulVec_zero]
    rfl
  have domain := relative_potential_column S i j ne u hu mp.norm.inv (chart_inverse_distance S b)
  have lim := short_column_pairing_limit S μ hη hN (mp.comp mδ) nz t k e v u D (Lp.memLp u) (Lp.memLp D) domain
  have supp : tsupport (shortKernel η) ⊆ closedBall (0:Phys) (2*R) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! h
    exact hx (shortKernel_zero_outside hN hη h.le)
  have val (f : Phys → ℝ) (s : tsupport f ⊆ closedBall (0:Phys) (2*R)) (x) :
      periodizedSmear S f x = f (p x) := periodized_chart_value S b (s.trans inside) x
  have df (f : Phys → ℝ) (s : tsupport f ⊆ closedBall (0:Phys) (2*R)) :=
    val (fun y => fderiv ℝ f y v) ((tsupport_fderiv_apply_subset (f:=f) ℝ v).trans s)
  have left := lim.1
  have right := lim.2.const_mul (-(pairSign i j t:ℂ))
  have same : (fun r : ℝ => ∫ q, (shortCutoff η r (z q):ℂ)*A q ∂μ) =ᶠ[𝓝[>] 0]
      fun r => -(pairSign i j t:ℂ)*(∫ q, (fderiv ℝ (shortCutoff η r) (z q) v:ℂ)*B q ∂μ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    let f := shortCutoff η r
    have s : tsupport f ⊆ closedBall (0:Phys) (2*R) := tsupport_mul_subset_right.trans supp
    let G := PhysicalBoundary.compactPhysicalProfile S (shortCutoff_smooth hη hr) (isCompact_closedBall (0:Phys) (2*R) |>.of_isClosed_subset (isClosed_tsupport _) s)
    have h := pair_profile_ward S i j t ne e k G u hu
    change (∫ q, (periodizedSmear S f (δ q):ℂ)*tagMode t k q*_ ∂μ) =
      -(∫ q, ((pairSign i j t * periodizedSmear S (fun y => fderiv ℝ f y v) (δ q):ℝ):ℂ)*tagMode t k q*(conj (u q)*u q) ∂μ) at h
    simp only [val f s,df f s,Complex.ofReal_mul,mul_assoc] at h
    rw [integral_const_mul] at h
    simpa only [A,B,z,f,mul_assoc,neg_mul] using h
  have eqn := tendsto_nhds_unique (left.congr' same) right
  simp only [Function.comp_apply] at eqn
  simpa only [V,P,val _ supp,df _ supp,A,B,z,v,mul_assoc] using eqn

end ThermalCrystals.SharedWard

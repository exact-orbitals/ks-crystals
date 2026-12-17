import ThermalCrystals.Ground.NormingExteriorFormPackets
import ThermalCrystals.Ground.GenericTwoTagExteriorRange
import ThermalCrystals.Ground.TwoHoleFormPolarization

/-! # Fixed-system equivalence of the exterior graph and reference physical form -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private twoHole_kinetic_hasSum from ThermalCrystals.Ground.TwoHoleColumnSum
open private column_diag from ThermalCrystals.Ground.TwoHoleFormPolarization

theorem exteriorGraph_norm_sq {S : Lattice} {n : ℕ} {c R : Cell} {δ : ℝ} (w : twoHoleExteriorGraph S n c R δ) :
    ‖w‖^2=‖twoHoleExteriorEmbed S n c R δ w‖^2+2*twoHoleKineticForm (twoHoleExteriorEmbed S n c R δ w) := by
  have kin := (twoHole_kinetic_hasSum (twoHoleExteriorEmbed_domain w)).unique (twoHoleExteriorGraph_kinetic w)
  change ‖w.val‖^2=‖w.val none‖^2+2*twoHoleKineticForm (twoHoleExteriorEmbed S n c R δ w)
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_prod_type,kin]
  ring

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

theorem measurable_reference_potential (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative S Γ.cell.green) (c R : Cell) :
    Measurable (Γ.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) 0 0) := by
  have Gm := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have Cq : Measurable (fun q => twoHoleFrozenCoulomb M l hl hN g.value (c+greenProjection S 0) (R+greenProjection S 0) q) :=
    (coulomb_measurable_of M l hl Gm).comp ((twoTagJoin hN).measurable.comp (measurable_const.prodMk measurable_id))
  exact ((Cq.add_const _).add_const _).sub_const _

/-- The signed half-kinetic lower bound and the absolute insertion upper bound
sum over every physical spin and ensemble slot with fixed-cell constants. -/
theorem exterior_reference_column_bounds (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative S Γ.cell.green)
    (c R : Cell) {δ : ℝ} (hδ : 0<δ) :
    let P := Γ.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) 0 0
    ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ (v : ColumnSpace' S n), TwoHoleFormDomain c R δ v →
      let J := ∫ p : ColumnIndex' n, P p.2.2.2 * ‖v p‖^2 ∂columnMeasure' S n
      Integrable (fun p : ColumnIndex' n => P p.2.2.2 * ‖v p‖^2) (columnMeasure' S n) ∧
      J≤a*twoHoleKineticForm v+b*‖v‖^2 ∧ -(1/2:ℝ)*twoHoleKineticForm v-D*‖v‖^2≤J := by
  intro P
  obtain ⟨a,ha,b,hb,D,hD,all⟩ := Γ.exterior_reference_slice_bounds hN g c R hδ
  refine ⟨a,ha,b,hb,D,hD,?_⟩
  intro v hv J
  let u := twoHoleSlice v
  let K k α β := (sectorKin S (u k α β) (u k α β)).re
  let m k α β := ‖u k α β‖^2
  let F (p : ColumnIndex' n) := P p.2.2.2 * ‖v p‖^2
  let V k α β := ∫ q, F (k,α,β,q) ∂fermionConfigMeasure S n
  have est := all v hv
  have base := twoHole_column_form_lower hv (Γ.measurable_reference_potential hN g c R) D
  have iF : Integrable F (columnMeasure' S n) := (base ⟨a,ha,b,hb,fun k α β => by
    obtain ⟨iP,H1,H2⟩ := est k α β
    exact ⟨iP,H1,by linarith only [H2,(sectorKin_self_nonneg S _ (hv.memH1 k α β)).2]⟩⟩).1
  have sumV := hasSum_twoHole_columnIntegral iF
  have sumK := twoHole_kinetic_hasSum hv
  have sumM := hasSum_norm_sq_twoHoleSlice v
  have bound (k : ℕ) (α β : Fin 2) : V k α β≤a*K k α β+b*m k α β ∧
      -(1/2:ℝ)*K k α β-D*m k α β≤V k α β := by
    obtain ⟨iP,H1,H2⟩ := est k α β
    have eq : (∫ q, P q * ‖u k α β q‖^2 ∂fermionConfigMeasure S n)=V k α β :=
      integral_congr_ae ((twoHoleSlice_ae v k α β).mono fun q e => by simp only [u,F,e])
    refine ⟨eq ▸ ?_,H2.trans_eq eq⟩
    refine le_trans ?_ H1
    have h := integral_mono iP iP.abs (fun q => le_abs_self _)
    simpa only [abs_mul,abs_sq] using h
  refine ⟨iF,hasSum_le (fun k => ?_) sumV ((sumK.mul_left a).add (sumM.mul_left b)),
    hasSum_le (fun k => ?_) ((sumK.mul_left (-(1/2:ℝ))).sub (sumM.mul_left D)) sumV⟩
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun α _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun β _ => (bound k α β).1
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum,V,K,m,u,F,Pi.add_apply] using h
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun α _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun β _ => (bound k α β).2
    simpa only [Finset.sum_sub_distrib,← Finset.mul_sum,V,K,m,u,F,Pi.sub_apply] using h

/-- If the physical reference form dominates the mass, its norm gives the same
complete topology as the known exterior graph. The equivalence constants may depend
on this individual system and on its shift. -/
theorem exterior_reference_graph_bounds (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative S Γ.cell.green)
    (c R : Cell) {δ : ℝ} (hδ : 0<δ) (C : ℝ)
    (mass : ∀ v : ColumnSpace' S n, TwoHoleFormDomain c R δ v →
      ‖v‖^2≤Γ.twoHoleRegularForm hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) 0 0 v+C*‖v‖^2) :
    let ι := twoHoleExteriorEmbed S n c R δ
    let B (w : twoHoleExteriorGraph S n c R δ) := (Γ.twoHoleShiftedFormPair hN g c R C 0 0 (ι w) (ι w)).re
    ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), ∀ w, ‖w‖^2≤a*B w ∧ B w≤b*‖w‖^2 := by
  intro ι B
  obtain ⟨a,ha,b,hb,D,hD,bounds⟩ := Γ.exterior_reference_column_bounds hN g c R hδ
  refine ⟨5+4*(D+|C|),by positivity,1+a+b+|C|,by positivity,?_⟩
  intro w
  let v := ι w
  have dom : TwoHoleFormDomain c R δ v := twoHoleExteriorEmbed_domain w
  obtain ⟨_,upper,lower⟩ := bounds v dom
  have kin := (twoHole_kinetic_hasSum dom).nonneg fun k => Finset.sum_nonneg fun α _ =>
    Finset.sum_nonneg fun β _ => (sectorKin_self_nonneg S _ (dom.memH1 k α β)).2
  have norm := exteriorGraph_norm_sq w
  have q := mass v dom
  let J := ∫ p : ColumnIndex' n, Γ.twoHoleRegularPotential hN g c R (twoHoleSiteCharge M l hl c)
    (twoHoleSiteCharge M l hl R) 0 0 p.2.2.2 * ‖v p‖^2 ∂columnMeasure' S n
  have eq : B w=twoHoleKineticForm v+J+C*‖v‖^2 := column_diag Γ hN g c R C 0 0 v
  change ‖v‖^2≤twoHoleKineticForm v+J+C*‖v‖^2 at q
  change J≤a*twoHoleKineticForm v+b*‖v‖^2 at upper
  change -(1/2:ℝ)*twoHoleKineticForm v-D*‖v‖^2≤J at lower
  change ‖w‖^2=‖v‖^2+2*twoHoleKineticForm v at norm
  have absC := mul_le_mul_of_nonneg_right (neg_abs_le C) (sq_nonneg ‖v‖)
  have absC' := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ‖v‖)
  have maj := mul_le_mul_of_nonneg_left q (show 0≤D+|C| by positivity)
  constructor
  · rw [eq]; nlinarith only [norm,lower,q,maj,absC]
  · rw [eq,norm]
    nlinarith only [upper,absC',mul_nonneg ha kin,mul_nonneg hb kin,mul_nonneg (abs_nonneg C) kin,
      mul_nonneg ha (sq_nonneg ‖v‖),kin,sq_nonneg ‖v‖]

end GroundCell
end ThermalCrystals.Ground

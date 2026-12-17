import Mathlib.Analysis.Normed.Operator.Banach
import ThermalCrystals.Ground.FirstLiftSeedMass
import ThermalCrystals.Ground.NormingExteriorForm

/-! # Preserving the evaluated receiver rows on the prescribed form carrier -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap
open private firstLift_ball_lift from ThermalCrystals.Ground.FirstLiftMixedProjection

/-- Two realizations of exactly the same exterior domain. Only existence
is used here. There is no uniform bound on the change of realization. -/
theorem firstLift_seed_transport {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {D : Set K} {p q : K → K → ℂ}
    (P : NormingFormRealization.{0,0} K D p) (Q : NormingFormRealization.{0,0} K D q) :
    ∃ L : P.Carrier →L[ℂ] Q.Carrier, ∀ x, Q.evaluation (L x) = P.evaluation x := by
  have inj : Function.Injective Q.evaluation := by
    intro x y e
    apply ext_inner_right ℂ
    intro z
    rw [Q.represents,Q.represents,e]
  choose f hf using fun x : P.Carrier =>
    (Q.mem_domain_iff (P.evaluation x)).mp ((P.mem_domain_iff _).mpr ⟨x,rfl⟩)
  let L : P.Carrier →ₗ[ℂ] Q.Carrier := {
    toFun := f
    map_add' := by
      intro x y
      apply inj
      rw [hf,map_add,map_add,hf,hf]
    map_smul' := by
      intro c x
      apply inj
      rw [RingHom.id_apply,hf,map_smul,map_smul,hf] }
  have closed : IsClosed (L.graph : Set (P.Carrier × Q.Carrier)) := by
    have eq : (L.graph : Set (P.Carrier × Q.Carrier)) =
        {z | Q.evaluation z.2 = P.evaluation z.1} := by
      ext z
      change z.2 = f z.1 ↔ Q.evaluation z.2 = P.evaluation z.1
      rw [← hf,inj.eq_iff]
    rw [eq]
    exact isClosed_eq (Q.evaluation.continuous.comp continuous_snd)
      (P.evaluation.continuous.comp continuous_fst)
  exact ⟨⟨L,L.continuous_of_isClosed_graph closed⟩,hf⟩

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {r : ℝ}

private theorem firstLift_seed_normalized (u : Phys × Phys → F) (hu : MemLp u 2 volume)
    (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ) :
    MemLp (fun z : Chart d => ColumnEngine.cuspGauge κ z.1 • degreeLift d a u z)
      2 (volume.restrict (ball 0 r)) := by
  let A := ball (0 : Chart d) r
  let v := hu.aestronglyMeasurable.mk u
  have sv : StronglyMeasurable v := hu.aestronglyMeasurable.stronglyMeasurable_mk
  have mv : MemLp v 2 volume := hu.ae_eq hu.aestronglyMeasurable.ae_eq_mk
  have proj : MemLp (degreeLift d a v) 2 (volume.restrict A) := by
    have meas := aestronglyMeasurable_degreeLift (d := d) a mv.aestronglyMeasurable
    have measA : AEStronglyMeasurable (degreeLift d a v) (volume.restrict A) := meas.restrict
    refine (memLp_two_iff_lintegral measA).mpr ?_
    let C := {x : PartialWaveSpace d | 0 ≤ ‖x‖ ∧ ‖x‖ ≤ r} ×ˢ (Set.univ : Set Phys)
    have sub : A ⊆ C := fun z hz =>
      ⟨⟨norm_nonneg _,(norm_fst_le z).trans (mem_ball_zero_iff.mp hz).le⟩,mem_univ _⟩
    have full := (memLp_two_iff_lintegral mv.aestronglyMeasurable).mp mv
    exact ((lintegral_mono_set sub).trans (firstLift_ball_lift d a r univ sv)).trans_lt
      (ENNReal.mul_lt_top (partialWaveArea_ne_top d).lt_top
        ((setLIntegral_le_lintegral _ _).trans_lt full))
  have raw : MemLp (degreeLift d a u) 2 (volume.restrict A) :=
    proj.ae_eq (ae_restrict_of_ae
      (degreeLift_congr_ae (d := d) a hu.aestronglyMeasurable.ae_eq_mk).symm)
  have mb : Measurable (fun z : Chart d => ColumnEngine.cuspGauge κ z.1) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst.norm)
  have bd : ∀ᵐ z ∂volume.restrict A, ‖ColumnEngine.cuspGauge κ z.1 • degreeLift d a u z‖ ≤
      Real.exp (|κ| * r) * ‖degreeLift d a u z‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [norm_smul,ColumnEngine.cuspGauge,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self κ) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((norm_fst_le z).trans (mem_ball_zero_iff.mp hz).le) (abs_nonneg _)))
  exact raw.of_le_mul (mb.aestronglyMeasurable.smul raw.aestronglyMeasurable) bd

/-- Project the same form preimage as the physical row. The scalar gauge
and normalized angular coefficient pass through the given evaluation. -/
theorem firstLift_seed_projection (I : F →L[ℂ] H)
    {u : Phys × Phys → F} {v : Phys × Phys → H}
    (mu : MemLp u 2 (volume.restrict (ball 0 r)))
    (read : (fun z => I (u z)) =ᵐ[volume.restrict (ball 0 r)] v)
    (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ) :
    ∃ w : Chart d → F, MemLp w 2 (volume.restrict (ball 0 r)) ∧
      (fun z => I (w z)) =ᵐ[volume.restrict (ball 0 r)]
        (fun z => ColumnEngine.cuspGauge κ z.1 • degreeLift d a v z) := by
  let U := ball (0 : Phys × Phys) r
  let f := U.indicator u
  have mf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr mu
  have eq : (fun z => I (f z)) =ᵐ[volume.restrict U] v := by
    filter_upwards [ae_restrict_mem measurableSet_ball,read] with z hz h
    exact (congrArg I (indicator_of_mem hz u)).trans h
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hi : IntegrableOn f U := (mf.restrict U).integrable (by norm_num)
  refine ⟨_,firstLift_seed_normalized f mf d a κ,?_⟩
  filter_upwards [ae_angCoeff_clm (d := d) I ⟨d,a⟩ hi,
    degreeLift_congr_ae_ball (d := d) a eq] with z h e
  dsimp only [degreeLift] at e ⊢
  rw [I.map_smul_of_tower,I.map_smul_of_tower,h,e]

end ThermalCrystals.Ground

import ThermalCrystals.Ground.AuxSplit
import ThermalCrystals.Ground.ShortCoulomb
import ThermalCrystals.Ground.ShortFormJet
import ThermalCrystals.Ground.ShortLiftTrace

/-! The unweighted M2 form jet gives the frozen auxiliary source and its axis. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport JOrigin
set_option maxHeartbeats 900000
attribute [local instance] InnerProductSpace.complexToReal

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
variable {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
variable
  {X Y : Cell} {δ C : ℝ} (Q : E.NormingExteriorForm hn g X Y δ C)

/-- Negative of the unshifted form at the two centres. -/
def auxFunctional (θ : Q.Carrier) : Q.Carrier →L[ℝ] ℂ :=
  ((C : ℂ) • ((innerSL ℂ (Q.evaluation θ)).comp Q.evaluation) -
    innerSL ℂ θ).restrictScalars ℝ

theorem auxFunctional_apply (θ v : Q.Carrier) :
    E.auxFunctional Q θ v =
      (C : ℂ) * inner ℂ (Q.evaluation θ) (Q.evaluation v) - inner ℂ θ v := rfl

theorem auxFunctional_le (θ : Q.Carrier) :
    ‖E.auxFunctional Q θ‖ ≤ (|C|+1) * ‖θ‖ := by
  have ev (v : Q.Carrier) : ‖Q.evaluation v‖ ≤ ‖v‖ :=
    (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  rw [E.auxFunctional_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,add_mul,one_mul,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul (ev θ) (ev v) (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _))
    (norm_inner_le_norm (𝕜 := ℂ) _ _)

/-- The realization and the finite equation may use different Green representatives. -/
theorem auxFunctional_pair (hcR : Y - X ≠ 0)
    (g' : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (θ v : Q.Carrier) (b : ℂ) :
    -E.twoHoleRegularFormPair hn g' X Y (twoHoleSiteCharge M l hl X)
      (twoHoleSiteCharge M l hl Y) 0 0 (Q.evaluation θ) (b • Q.evaluation v) =
        b * E.auxFunctional Q θ v := by
  have h := Q.represents θ v
  rw [E.twoHoleShiftedFormPair_zero_eq hn g g' hcR C] at h
  rw [E.regularFormPair_smul_right,E.auxFunctional_apply,h,twoHoleShiftedFormPair]
  ring

end GroundCell

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Move the actual supported test into the realization used by M2 at s/4. -/
theorem aux_transfer {green : T.TestGreen} {η : NeutralSmear} {r s β C K U B D : ℝ}
    {j : ℕ} {x : T.TestColumn j}
    {P : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
      (green j) (cellPoint S(j) c) (cellPoint S(j) R) (β/(T.seq.size j : ℝ)) C}
    {g : GreenLocalRepresentative S(j) (T.seq.ensemble j).cell.green}
    (hs : 0 < s) (hcR : cellPoint S(j) R - cellPoint S(j) c ≠ 0)
    (lift : T.auxLift green η r s β C K U B j P x)
    (Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
      g (cellPoint S(j) c) (cellPoint S(j) R) (s/4/2/(T.seq.size j : ℝ)) D) :
    ∃ θ : Q.Carrier, Q.evaluation θ = x ∧ ‖θ‖ ≤ Real.sqrt ((1 + max (D-C) 0)*(B*U)^2) := by
  obtain ⟨⟨t,ev,bound⟩,supp⟩ := lift
  have sharp : ∀ᵐ p ∂columnMeasure' S(j) N(j), P.evaluation t p ≠ 0 →
      twoHoleSymbol (cellPoint S(j) c) (cellPoint S(j) R) (16*s/(T.seq.size j : ℝ)) N(j) p = 1 := by
    rw [ev]
    exact supp.mono fun p hp nz => (hp nz).1
  have le : s/4/2/(T.seq.size j : ℝ) ≤ 16*s/(T.seq.size j : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  obtain ⟨θ,hθ,cap⟩ :=
    (T.seq.ensemble j).normingExteriorForm_transfer_symbol hcR le P Q t sharp
  exact ⟨θ,hθ.trans ev,Real.le_sqrt_of_sq_le (cap.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2) (by positivity)))⟩

private theorem aux_undo_gauge {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] (P : V →L[ℂ] V) (κ ζ r t : ℝ) (v : V) :
    P v = (Real.exp (-κ * r - ζ * t) : ℂ) •
      P (Real.exp (κ * r + ζ * t) • v) := by
  rw [ContinuousLinearMap.map_smul_of_tower P (Real.exp (κ * r + ζ * t)) v,
    ← IsScalarTower.algebraMap_smul ℂ (Real.exp (κ * r + ζ * t)) (P v),
    show algebraMap ℝ ℂ (Real.exp (κ * r + ζ * t)) = (Real.exp (κ * r + ζ * t) : ℂ) by rfl, ← mul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
    show -κ * r - ζ * t + (κ * r + ζ * t) = 0 by ring,Real.exp_zero,Complex.ofReal_one,one_smul]

/-- Pair the unweighted form jet before restricting to the axis. The harmonic
column in the volume identity is evaluated at the original receiver point. -/
theorem aux_mixed (green : T.TestGreen) {s L r t D H CT : ℝ} {j d : ℕ} {x : T.TestColumn j}
    {g : GreenLocalRepresentative S(j) (T.seq.ensemble j).cell.green}
    (hcR : cellPoint S(j) R - cellPoint S(j) c ≠ 0) (hr : L ≤ r) (ht : L ≤ t)
    (a : Fin (2*d+1))
    (Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
      g (cellPoint S(j) c) (cellPoint S(j) R) (s/4/2/(T.seq.size j : ℝ)) D)
    (θ : Q.Carrier) (ev : Q.evaluation θ = x) (bound : ‖θ‖ ≤ H)
    {JQ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → Q.Carrier}
    {JK : List (Fin (2*d+3)) → List (Fin 3) → Chart d → T.TestColumn j}
    (reg : IsMixedSobolevJet (d+3) 2 JQ) (cap : mixedJetNormSq JQ (d+3) 2 ≤ CT^2)
    (eval : (fun z => Q.evaluation (JQ [] [] z)) =ᵐ[volume] JK [] [])
    (base : ∀ᵐ z ∂(volume : Measure (Chart d)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 t →
      JK [] [] z = (T.seq.ensemble j).twoHolePhysicalSmoothMask c R (8*(s/4))
        ((T.seq.ensemble j).twoHoleLiftedMode (T.two j) c R Z (M.charge T.p.1) d a z)) :
    let J := fun u v z => (T.seq.ensemble j).auxFunctional Q θ (JQ u v z)
    IsMixedSobolevJet (d+3) 2 J ∧
    mixedJetNormSq J (d+3) 2 ≤ ((|D|+1)*H)^2 * CT^2 ∧
    (T.auxFrozen green s j x d a =ᵐ[volume.restrict (ball 0 L)]
      fun z => formGauge (twoHoleKappa Z d) (M.charge T.p.1) z * J [] [] z) ∧
    ∀ y, mixedPointValue J 0 y = (T.seq.ensemble j).auxFunctional Q θ (mixedPointValue JQ 0 y) := by
  intro J
  let E := T.seq.ensemble j
  let F := E.auxFunctional Q θ
  refine ⟨reg.map_clm F,?_,?_,fun y => mixedPointValue_clm (by omega) (by decide) reg F 0 y⟩
  · have hF : ‖F‖ ≤ (|D|+1)*H :=
      (E.auxFunctional_le Q θ).trans (mul_le_mul_of_nonneg_left bound (by positivity))
    exact (mixedJetNormSq_map_clm_le reg F).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hF 2) cap
        (mixedJetNormSq_nonneg _ _ _) (sq_nonneg _))
  · rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_ball]
    filter_upwards [eval,base] with z hz hb mem
    obtain ⟨hx,hy⟩ := mem_chart_of_mem_ball hr ht mem
    have he : Q.evaluation (JQ [] [] z) = E.twoHolePhysicalSmoothMask c R (2*s)
        (E.twoHoleLiftedMode (T.two j) c R Z (M.charge T.p.1) d a z) := by
      rw [show 2*s = 8*(s/4) by ring]
      exact hz.trans (hb hx hy)
    let b := formGauge (twoHoleKappa Z d) (M.charge T.p.1) z
    have col : E.twoHolePhysicalSmoothMask c R (2*s)
        (E.twoHoleHarmonicCoeff (T.two j) c R d a ‖z.1‖ z.2) = b • Q.evaluation (JQ [] [] z) := by
      rw [he]
      exact aux_undo_gauge (E.twoHolePhysicalSmoothMask c R (2*s)) (twoHoleKappa Z d)
        (M.charge T.p.1) ‖z.1‖ ‖z.2‖ _
    have pair := E.auxFunctional_pair Q hcR (green j) θ (JQ [] [] z) b
    rw [twoHoleSiteCharge_cellPoint_nucleus M _ (T.seq.size_pos j) T.p,
      twoHoleSiteCharge_cellPoint M _ (T.seq.size_pos j) c,ev,← col] at pair
    exact pair

/-- The s/8 jet supplies a continuous inner representative for both s/4
and s. Their readouts agree behind the same outer mask. -/
theorem aux_match {s L r t D B : ℝ} {j d : ℕ}
    {g : GreenLocalRepresentative S(j) (T.seq.ensemble j).cell.green}
    (hs : 0 < s) (hL : 0 < L) (hr : L ≤ r) (ht : L ≤ t)
    (a : Fin (2*d+1))
    (Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
      g (cellPoint S(j) c) (cellPoint S(j) R) (s/4/2/(T.seq.size j : ℝ)) D)
    (θ : Q.Carrier)
    {JI JK : List (Fin (2*d+3)) → List (Fin 3) → Chart d → T.TestColumn j}
    {JQ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → Q.Carrier}
    (innerJet : TopZeroChartJet (d := d) (d+3) B L L (fun z =>
      (T.seq.ensemble j).twoHolePhysicalSmoothMask c R (s/4/2)
        ((T.seq.ensemble j).twoHoleLiftedMode (T.two j) c R Z (M.charge T.p.1) d a z)) JI)
    (hK2 : IsMixedSobolevJet (d+4) 2 JK)
    (reg : IsMixedSobolevJet (d+3) 2 JQ)
    (eval : (fun z => Q.evaluation (JQ [] [] z)) =ᵐ[volume] JK [] [])
    (base : ∀ᵐ z ∂(volume : Measure (Chart d)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 t →
      JK [] [] z = (T.seq.ensemble j).twoHolePhysicalSmoothMask c R (8*(s/4))
        ((T.seq.ensemble j).twoHoleLiftedMode (T.two j) c R Z (M.charge T.p.1) d a z)) :
    let E := T.seq.ensemble j
    let ζ := M.charge T.p.1
    let v := fun y : Phys => Real.exp (-ζ * ‖y‖) • mixedPointValue JQ 0 y
    let J := fun u w z => E.auxFunctional Q θ (JQ u w z)
    Continuous v ∧
    (∀ y ∈ ball (0 : Phys) L, E.twoHolePhysicalSmoothMask c R (8*(s/4))
      (E.twoHoleSecondTrace (T.two j) c R Z ζ (s/4) d a y) = Q.evaluation (v y)) ∧
    (∀ y ∈ ball (0 : Phys) L, Q.evaluation (v y) = E.twoHolePhysicalSmoothMask c R (2*s)
      (E.twoHoleSecondTrace (T.two j) c R Z ζ s d a y)) ∧
    ∀ y ∈ ball (0 : Phys) L, (Real.exp (-ζ * ‖y‖) : ℂ) * mixedPointValue J 0 y =
      (D : ℂ) * inner ℂ (Q.evaluation θ) (Q.evaluation (v y)) - inner ℂ θ (v y) := by
  intro E ζ v J
  let A := E.twoHolePhysicalSmoothMask c R (8*(s/4))
  have outer : ∀ᵐ z ∂(volume : Measure (Chart d)), z.1 ∈ ball 0 L → z.2 ∈ ball 0 L →
      JK [] [] z = A (E.twoHoleLiftedMode (T.two j) c R Z ζ d a z) :=
    base.mono fun _ hz hx hy => hz (ball_subset_ball hr hx) (ball_subset_ball ht hy)
  have both (δ : ℝ) (lo : s/4 ≤ δ) (hi : δ ≤ s) (y : Phys) (hy : y ∈ ball (0 : Phys) L) :
      A (E.twoHoleSecondTrace (T.two j) c R Z ζ δ d a y) = Q.evaluation (v y) := by
    have mask : ∀ w, A (E.twoHolePhysicalSmoothMask c R δ w) = A w :=
      E.twoHolePhysicalSmoothMask_comp_of_two_le c R (by linarith : 0 < δ)
        (by linarith : 2*δ ≤ 8*(s/4))
    have hp := E.twoHoleSecondTrace_map_of_inner_jets (T.two j) c R Z ζ
      (δ := δ) (by positivity : 0 < s/4/2) (by linarith) d a A mask
      (by omega) (by decide) (by omega) (by decide) innerJet.1 hK2 hL innerJet.2.2.2 outer
      (mem_ball_zero_iff.mp hy)
    have ev : mixedPointValue JK 0 y = Q.evaluation (mixedPointValue JQ 0 y) :=
      mixedPointValue_eq_clm reg hK2 Q.evaluation eval ((0,y) : Chart d)
    unfold v
    rw [hp,ev,ContinuousLinearMap.map_smul_of_tower Q.evaluation (Real.exp (-ζ * ‖y‖)) (mixedPointValue JQ 0 y)]
  refine ⟨?_,both (s/4) le_rfl (by linarith),?_,?_⟩
  · obtain ⟨_,_,pt⟩ := mixed_pointValue.{0} (2*d+3) 3 (d+3) 2 (by omega) (by decide)
    have inner : Continuous (fun y : Phys => ((0 : PartialWaveSpace d),y)) :=
      continuous_const.prodMk continuous_id
    have ct := (pt Q.Carrier JQ reg).1.comp inner
    have cg : Continuous (fun y : Phys => Real.exp (-ζ * ‖y‖)) :=
      (continuous_const.mul continuous_id.norm).rexp
    exact cg.smul ct
  · intro y hy
    rw [show 2*s = 8*(s/4) by ring]
    exact (both s (by linarith) le_rfl y hy).symm
  · intro y _
    change _ = E.auxFunctional Q θ (Real.exp (-ζ * ‖y‖) • mixedPointValue JQ 0 y)
    have pt : mixedPointValue J 0 y = E.auxFunctional Q θ (mixedPointValue JQ 0 y) :=
      mixedPointValue_clm (by omega) (by decide) reg (E.auxFunctional Q θ) 0 y
    rw [map_smul,Complex.real_smul,pt]

end CFinalGDRetained
end ThermalCrystals.Ground

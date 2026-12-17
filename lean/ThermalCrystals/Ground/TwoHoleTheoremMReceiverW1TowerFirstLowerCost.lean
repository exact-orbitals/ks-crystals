import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerFirstLower

/-! # Pay the three projected predecessors at the original inner cutoff -/

noncomputable section
open MeasureTheory Filter Set
namespace ThermalCrystals.Ground.LiftRegularity
open private m1_box_ae from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
variable {n p a a' : ℕ} {H Q : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
local notation "Sheet" => List (Fin n) → List (Fin 3) → Space n × Phys → H

set_option maxHeartbeats 1000000 in
private theorem window_lower_map (χ₀ χ : Cutoff n) (η : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ₀), χ x = 1)
    {O : Set (Space n × Phys)} (ho : IsOpen O) (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (P K : H →L[ℝ] H) {X Y : Sheet}
    (unit : IsMixedSobolevJet a 2 X) (field : IsMixedSobolevJet a' 2 Y)
    (base : (fun z => P (X [] [] z)) =ᵐ[volume.restrict O] fun z => K (Y [] [] z))
    (e : List (Fin 3)) (he : e.length ≤ 1) :
    cutColumn χ₀ ((P.compLpL 2 (volume : Measure Phys)).compLpL 2 volume
      (m1_box χ η (X [] e))) =
      (K.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (m1_box χ₀ η (Y [] e)) := by
  have h₂ : e.length ≤ 2 := by omega
  have eq : (fun z => P (X [] e z)) =ᵐ[volume.restrict O] fun z => K (Y [] e z) :=
    topZero_chart_words (unit.map_clm P) (field.map_clm K) ho base [] e (by simp) (by simp) h₂ h₂
  rw [EventuallyEq,ae_restrict_iff' ho.measurableSet,Measure.volume_eq_prod] at eq
  let A := m1_box χ η (X [] e)
  let B := m1_box χ₀ η (Y [] e)
  let Z := (P.compLpL 2 (volume : Measure Phys)).compLpL 2 volume A
  apply Lp.ext
  filter_upwards [cutColumn_ae χ₀ Z,topZero_double_map_ae P A,topZero_double_map_ae K B,
    m1_box_ae χ η (unit.memLp [] e (by simp) h₂),
    m1_box_ae χ₀ η (field.memLp [] e (by simp) h₂),Measure.ae_ae_of_ae_prod eq]
    with x h r s mx my ex
  change cutColumn χ₀ Z x = _
  rw [h]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (χ₀ x) (Z x),r,s,mx,my,ex] with y c u v m l t
  change Z x y = P (A x y) at u
  change A x y = _ at m
  change B x y = _ at l
  rw [c,Pi.smul_apply,u,v,m,l,map_smul,map_smul,map_smul,map_smul]
  by_cases hx : x ∈ tsupport (⇑χ₀)
  · have into : x ∈ tsupport (⇑χ) := by
      by_contra no
      exact one_ne_zero ((flat x hx).symm.trans (image_eq_zero_of_notMem_tsupport no))
    by_cases hy : y ∈ tsupport (⇑η)
    · have hit : P (X [] e (x,y)) = K (Y [] e (x,y)) := t (sub ⟨into,hy⟩)
      rw [flat x hx,one_smul,hit,smul_comm]
    · simp only [image_eq_zero_of_notMem_tsupport hy,zero_smul,smul_zero]
  · simp only [image_eq_zero_of_notMem_tsupport hx,zero_smul,smul_zero]

/-- Feed the evaluated unit column from m1_window_lower_read and the
lower word's terminal estimate. K contracts the wide field by the 2δ
mask. Neither its preimage nor a graph derivative is chosen afresh. -/
theorem m1_window_lower_cost (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (χ₀ χ : Cutoff n) (η : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ₀), χ x = 1)
    {O : Set (Space n × Phys)} (ho : IsOpen O) (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (P K : H →L[ℝ] H) (Lq : Q →L[ℝ] Q) (act : I.comp Lq = P.comp I)
    {X Y : Sheet} (unit : IsMixedSobolevJet a 2 X) (field : IsMixedSobolevJet a' 2 Y)
    (base : (fun z => P (X [] [] z)) =ᵐ[volume.restrict O] fun z => K (Y [] [] z))
    (e : List (Fin 3)) (he : e.length ≤ 1) (u : Column n (Column 3 Q)) {C : ℝ} :
    let I₃ := I.compLpL 2 (volume : Measure Phys)
    let L₁ := Lq.compLpL 2 (volume : Measure Phys)
    let K₃ := K.compLpL 2 (volume : Measure Phys)
    I₃.compLpL 2 volume u = m1_box χ η (X [] e) →
    M1TowerTerminal I p C (K₃.compLpL 2 volume (m1_box χ₀ η (Y [] e))) →
    TopZeroHasRows p (cutColumn χ₀ (L₁.compLpL 2 volume u)) (fun _ => C) := by
  intro I₃ L₁ K₃ read paid
  let P₃ := P.compLpL 2 (volume : Measure Phys)
  have action : I₃.comp L₁ = P₃.comp I₃ := by
    apply ContinuousLinearMap.ext
    intro x
    change I.compLpL 2 volume (Lq.compLpL 2 volume x) =
      P.compLpL 2 volume (I.compLpL 2 volume x)
    rw [fiber_comp,act,fiber_comp]
  have pass : I₃.compLpL 2 volume (L₁.compLpL 2 volume u) =
      P₃.compLpL 2 volume (m1_box χ η (X [] e)) :=
    (fiber_comp L₁ I₃ u).trans ((congrArg
      (fun T : Column 3 Q →L[ℝ] Column 3 H => T.compLpL 2 volume u) action).trans
      ((fiber_comp I₃ P₃ u).symm.trans (congrArg (fun w => P₃.compLpL 2 volume w) read)))
  exact m1_window_lower_rows I inj paid _
    ((cutColumn_compLp I₃ χ₀ (L₁.compLpL 2 volume u)).trans
      ((congrArg (fun w => cutColumn χ₀ w) pass).trans
        (window_lower_map χ₀ χ η flat ho sub P K unit field base e he)))

end ThermalCrystals.Ground.LiftRegularity

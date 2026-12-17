import ThermalCrystals.Ground.LiftSecondTagVaryingForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedDifference
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedFiber

/-! # Realize the fibre coefficient as a receiver field with the same cap -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {X Q : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private def fieldPush (P : X →L[ℝ] Q) : (Q →L[ℝ] Q) →L[ℝ] (X →L[ℝ] X) :=
  (ContinuousLinearMap.compL ℝ X Q X P.adjoint).comp
    ((ContinuousLinearMap.compL ℝ X Q Q).flip P)

private def mapReceiverField {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : U →L[ℝ] W)
    (s : Lp U ∞ (volume : Measure (Space n))) : Lp W ∞ (volume : Measure (Space n)) :=
  T.compLpL ∞ volume s

private theorem mapReceiverField_ae {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : U →L[ℝ] W)
    (s : Lp U ∞ (volume : Measure (Space n))) : ⇑(mapReceiverField T s) =ᵐ[volume] fun y => T (s y) :=
  T.coeFn_compLpL s

def constReceiverField {U : Type*} [NormedAddCommGroup U] (c : U) :
    Lp U ∞ (volume : Measure (Space n)) :=
  (memLp_top_const c).toLp (fun _ => c)

theorem constReceiverField_ae {U : Type*} [NormedAddCommGroup U] (c : U) :
    ⇑(constReceiverField (n := n) c) =ᵐ[volume] fun _ => c :=
  (memLp_top_const c).coeFn_toLp

/-- Keep the X kinetic term while transporting the true receiver coefficient
into the reference X-energy fibre. -/
def receiverSeedFiberField (P : X →L[ℝ] Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n))) :
    Lp (X →L[ℝ] X) ∞ (volume : Measure (Space n)) :=
  constReceiverField (ContinuousLinearMap.id ℝ X) +
    mapReceiverField (fieldPush P) (B - constReceiverField (ContinuousLinearMap.id ℝ Q))

set_option maxHeartbeats 350000 in
theorem receiverSeedFiberField_ae (P : X →L[ℝ] Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n))) :
    ⇑(receiverSeedFiberField P B) =ᵐ[volume] (fun y => receiverSeedFiberOp P (B y)) := by
  let iX : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  let iQ : Q →L[ℝ] Q := ContinuousLinearMap.id ℝ Q
  let CX : Lp (X →L[ℝ] X) ∞ (volume : Measure (Space n)) := constReceiverField iX
  let CQ : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n)) := constReceiverField iQ
  let b := B - CQ
  let v := mapReceiverField (fieldPush P) b
  change ⇑(CX + v) =ᵐ[volume] _
  have cx : ⇑CX =ᵐ[volume] fun _ => iX := constReceiverField_ae iX
  have cq : ⇑CQ =ᵐ[volume] fun _ => iQ := constReceiverField_ae iQ
  filter_upwards [Lp.coeFn_add CX v, mapReceiverField_ae (fieldPush P) b, Lp.coeFn_sub B CQ, cx, cq]
    with y h0 h1 h2 h3 h4
  change (CX + v) y = CX y + v y at h0
  change v y = fieldPush P (b y) at h1
  change b y = B y - CQ y at h2
  rw [h0, h1, h2, h3, h4]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
/-- The same finite coefficient is used on the lifted receiver graph.
The mask crossing transfers on the entire receiver variable; the cap
may be restricted to where the actual translated predecessor is nonzero. -/
theorem receiver_seed_fiber_field_step (P : X →L[ℝ] Q) (hP : ‖P‖ ≤ 1)
    (A : X →L[ℝ] X) (R : Q →L[ℝ] Q) (read : P.comp A = R.comp P)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n)))
    (e : Space n) (h L : ℝ) (active : Space n → Prop) :
    let C := receiverMatrixDifference B e h
    let V := receiverMatrixDifference (receiverSeedFiberField P B) e h
    (∀ᵐ y ∂volume, ∀ u v : Q, inner ℝ (C y u) (R v) = inner ℝ (C y (R u)) v) →
    (∀ᵐ y ∂volume, active y → ‖C y‖ ≤ L) →
    (∀ᵐ y ∂volume, ∀ x z : X, inner ℝ (V y x) (A z) = inner ℝ (V y (A x)) z) ∧
    (∀ᵐ y ∂volume, active y → ‖V y‖ ≤ L) := by
  intro C V cross cap
  have base := receiverSeedFiberField_ae P B
  have shifted := (measurePreserving_add_right (volume : Measure (Space n)) (h • e)).quasiMeasurePreserving.ae_eq_comp base
  have eq : ∀ᵐ y ∂(volume : Measure (Space n)),
      V y = h⁻¹ • (receiverSeedFiberOp P (B (y + h • e)) - receiverSeedFiberOp P (B y)) := by
    filter_upwards [receiverMatrixDifference_ae (receiverSeedFiberField P B) e h, base, shifted] with y h0 h1 h2
    change receiverSeedFiberField P B (y + h • e) = receiverSeedFiberOp P (B (y + h • e)) at h2
    exact h0.trans (by rw [h1, h2])
  constructor
  · filter_upwards [eq, receiverMatrixDifference_ae B e h, cross] with y hv hc hx
    intro x z
    rw [hv]
    exact receiver_seed_fiber_difference_cross P A R read (B (y + h • e)) (B y) h
      (by simpa only [← hc] using hx) x z
  · filter_upwards [eq, receiverMatrixDifference_ae B e h, cap] with y hv hc hx
    intro ha
    rw [hv]
    exact receiver_seed_fiber_difference_norm P hP (B (y + h • e)) (B y) h L
      (by simpa only [← hc] using hx ha)

section XField
variable {m : ℕ}

private def receiverSeedColumnOperator (m : ℕ) :
    (Q →L[ℝ] Q) →L[ℝ] (Column m Q →L[ℝ] Column m Q) :=
  (ContinuousLinearMap.id ℝ (Q →L[ℝ] Q)).compLpL₂ 2 (volume : Measure (Space m))

private def receiverSeedColumnField
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n))) :
    Lp (Column m Q →L[ℝ] Column m Q) ∞ (volume : Measure (Space n)) :=
  mapReceiverField (U := Q →L[ℝ] Q) (W := Column m Q →L[ℝ] Column m Q)
    (receiverSeedColumnOperator (Q := Q) m) B

omit [CompleteSpace Q] in
set_option maxHeartbeats 850000 in
private theorem receiverSeedColumnField_ae
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n))) :
    ⇑(receiverSeedColumnField (m := m) B) =ᵐ[volume] fun y =>
      receiverSeedColumnOperator m (B y) := by
  let T := receiverSeedColumnOperator (Q := Q) m
  have h := ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
    (σ := RingHom.id ℝ) (E := Q →L[ℝ] Q) (F := Column m Q →L[ℝ] Column m Q) T B
  filter_upwards [h] with y hy
  exact hy

/-- The varying coefficient on a reference energy fibre whose spectator
readout is the X column. The physical readout is `energyTransverse I`. -/
def receiverSeedXField (P : X →L[ℝ] Column m Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n))) :
    Lp (X →L[ℝ] X) ∞ (volume : Measure (Space n)) :=
  receiverSeedFiberField P (receiverSeedColumnField B)

theorem receiverSeedXField_ae (P : X →L[ℝ] Column m Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n))) :
    ⇑(receiverSeedXField P B) =ᵐ[volume] fun y =>
      receiverSeedFiberOp P ((B y).compLpL 2 (volume : Measure (Space m))) := by
  let C := receiverSeedColumnField (m := m) B
  filter_upwards [receiverSeedFiberField_ae P C, receiverSeedColumnField_ae (m := m) B] with y h0 h1
  change receiverSeedXField P B y = _ at h0
  change C y = _ at h1
  have hb : C y = (B y).compLpL 2 (volume : Measure (Space m)) := h1
  exact h0.trans (congrArg (receiverSeedFiberOp P) hb)

omit [CompleteSpace Q] in
private theorem receiver_seed_column_cross (A D : Q →L[ℝ] Q)
    (cross : ∀ u v, inner ℝ (D u) (A v) = inner ℝ (D (A u)) v) (u v : Column m Q) :
    inner ℝ (D.compLpL 2 volume u) (A.compLpL 2 volume v) =
      inner ℝ (D.compLpL 2 volume (A.compLpL 2 volume u)) v := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.coeFn_compLpL u, A.coeFn_compLpL v,
    D.coeFn_compLpL (A.compLpL 2 volume u), A.coeFn_compLpL u] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact cross _ _

omit [CompleteSpace Q] in
set_option maxHeartbeats 650000 in
private theorem receiverSeedColumnField_difference_ae
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n))) (e : Space n) (h : ℝ) :
    ⇑(receiverMatrixDifference (receiverSeedColumnField (m := m) B) e h) =ᵐ[volume]
      fun y => (receiverMatrixDifference B e h y).compLpL 2 (volume : Measure (Space m)) := by
  let C := receiverSeedColumnField (m := m) B
  have base := receiverSeedColumnField_ae (m := m) B
  have moved := (measurePreserving_add_right (volume : Measure (Space n)) (h • e)).quasiMeasurePreserving.ae_eq_comp base
  filter_upwards [receiverMatrixDifference_ae C e h, receiverMatrixDifference_ae B e h, base, moved]
    with y h0 h1 h2 h3
  change C (y + h • e) = (B (y + h • e)).compLpL 2 (volume : Measure (Space m)) at h3
  change C y = (B y).compLpL 2 (volume : Measure (Space m)) at h2
  rw [h0, h1, h2, h3]
  let T : (Q →L[ℝ] Q) →L[ℝ] (Column m Q →L[ℝ] Column m Q) :=
    (ContinuousLinearMap.id ℝ (Q →L[ℝ] Q)).compLpL₂ 2 (volume : Measure (Space m))
  change h⁻¹ • (T (B (y + h • e)) - T (B y)) = T (h⁻¹ • (B (y + h • e) - B y))
  rw [map_smul, map_sub]

/-- The finite coefficient crosses the same gate and keeps its physical
norm cap after promoting the spectators to an X column and energy fibre. -/
theorem receiver_seed_x_field_step (P : X →L[ℝ] Column m Q) (hP : ‖P‖ ≤ 1)
    (A : X →L[ℝ] X) (R : Q →L[ℝ] Q)
    (read : P.comp A = (R.compLpL 2 volume).comp P)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n)))
    (e : Space n) (h L : ℝ) (active : Space n → Prop) :
    let C := receiverMatrixDifference B e h
    let V := receiverMatrixDifference (receiverSeedXField P B) e h
    (∀ᵐ y ∂volume, ∀ u v : Q, inner ℝ (C y u) (R v) = inner ℝ (C y (R u)) v) →
    (∀ᵐ y ∂volume, active y → ‖C y‖ ≤ L) →
    (∀ᵐ y ∂volume, ∀ x z : X, inner ℝ (V y x) (A z) = inner ℝ (V y (A x)) z) ∧
    (∀ᵐ y ∂volume, active y → ‖V y‖ ≤ L) := by
  intro C V cross cap
  let B' := receiverSeedColumnField (m := m) B
  let C' := receiverMatrixDifference B' e h
  let R' := R.compLpL 2 (volume : Measure (Space m))
  have eq : ⇑C' =ᵐ[volume] fun y => (C y).compLpL 2 (volume : Measure (Space m)) :=
    receiverSeedColumnField_difference_ae (m := m) B e h
  have cross' : ∀ᵐ y ∂volume, ∀ u v : Column m Q, inner ℝ (C' y u) (R' v) =
      inner ℝ (C' y (R' u)) v := by
    filter_upwards [cross, eq] with y hx he
    intro u v
    rw [he]
    exact receiver_seed_column_cross R (C y) hx u v
  have cap' : ∀ᵐ y ∂volume, active y → ‖C' y‖ ≤ L := by
    filter_upwards [cap, eq] with y hx he
    intro hy
    rw [he]
    exact ((C y).norm_compLpL_le (p := 2) (μ := (volume : Measure (Space m)))).trans (hx hy)
  exact receiver_seed_fiber_field_step P hP A R' read B' e h L active cross' cap'

omit [CompleteSpace Q] in
private theorem receiver_seed_column_comparison (B : Q →L[ℝ] Q) {a b : ℝ}
    (hB : ∀ v : Q, a * ‖v‖ ^ 2 ≤ inner ℝ (B v) v ∧ inner ℝ (B v) v ≤ b * ‖v‖ ^ 2)
    (v : Column m Q) :
    a * ‖v‖ ^ 2 ≤ inner ℝ (B.compLpL 2 volume v) v ∧
      inner ℝ (B.compLpL 2 volume v) v ≤ b * ‖v‖ ^ 2 := by
  let W := B.compLpL 2 (volume : Measure (Space m)) v
  have hv := L2.integrable_inner (𝕜 := ℝ) v v
  have hw := L2.integrable_inner (𝕜 := ℝ) W v
  change a * ‖v‖ ^ 2 ≤ inner ℝ W v ∧ inner ℝ W v ≤ b * ‖v‖ ^ 2
  rw [← real_inner_self_eq_norm_sq v]
  simp only [L2.inner_def, ← integral_const_mul]
  constructor
  · apply integral_mono_ae (hv.const_mul a) hw
    filter_upwards [B.coeFn_compLpL v] with x h
    simpa only [W, h, real_inner_self_eq_norm_sq] using (hB (v x)).1
  · apply integral_mono_ae hw (hv.const_mul b)
    filter_upwards [B.coeFn_compLpL v] with x h
    simpa only [W, h, real_inner_self_eq_norm_sq] using (hB (v x)).2

/-- Coercivity on the y-outer energy uses the same constants as the
physical spectator form, with the original X kinetic energy included. -/
theorem receiver_seed_x_field_comparison (P : X →L[ℝ] Column m Q) (hP : ‖P‖ ≤ 1)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n)))
    {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b)
    (coerc : ∀ᵐ y ∂volume, ∀ v : Q,
      a * ‖v‖ ^ 2 ≤ inner ℝ (B y v) v ∧ inner ℝ (B y v) v ≤ b * ‖v‖ ^ 2) :
    ∀ᵐ y ∂volume, ∀ w : X, a * ‖w‖ ^ 2 ≤ inner ℝ (receiverSeedXField P B y w) w ∧
        inner ℝ (receiverSeedXField P B y w) w ≤ b * ‖w‖ ^ 2 := by
  filter_upwards [receiverSeedXField_ae P B, coerc] with y hy hc
  intro w
  rw [hy]
  exact receiver_seed_fiber_comparison P hP _ ha hb (receiver_seed_column_comparison (B y) hc) w

/-- Embed the once-weighted Q column into the X-energy dual. -/
def m1StepFlux (P : X →L[ℝ] Column m Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) (u : Column 3 (Column m Q)) : Column 3 X :=
  P.adjoint.compLpL 2 volume (secondTagFormAction (receiverSeedColumnField B) u)

end XField

end ThermalCrystals.Ground.LiftRegularity

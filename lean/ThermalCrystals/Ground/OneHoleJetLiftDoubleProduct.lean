import ThermalCrystals.Ground.OneHoleJetLiftDoubleEnergy

/-! # Two steps of a signed physical multiplier

The undifferentiated operator stays at the original point. Only the
lower columns are translated in the three commutator terms. All
identities are on the physical tag, before angular projection.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def oneHoleOpStep (e : Space n) (h : ℝ) (M : Space n → H →L[ℝ] H)
    (x : Space n) : H →L[ℝ] H :=
  h⁻¹ • (M (x + h • e) - M x)

private theorem step_value (e : Space n) (h : ℝ) (w : Column n H) :
    ⇑(difference e h w) =ᵐ[volume] fun x => h⁻¹ • (w (x + h • e) - w x) := by
  let a := h • e
  filter_upwards [Lp.coeFn_smul h⁻¹ (translate a w - w),Lp.coeFn_sub (translate a w) w,
    translate_ae a w] with x b c d
  change (difference e h w) x = _ at b
  rw [b,Pi.smul_apply,c,Pi.sub_apply,d]

private theorem op_split (M N : H →L[ℝ] H) (h : ℝ) (u v : H) :
    h⁻¹ • (N v - M u) = M (h⁻¹ • (v-u)) + (h⁻¹ • (N-M)) v := by
  rw [map_smul,map_sub,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,← smul_add]
  congr 1
  abel

private theorem first_product (e : Space n) (h : ℝ) (M : Space n → H →L[ℝ] H)
    (u f : Column n H) (val : ∀ᵐ x ∂volume, f x = M x (u x)) :
    ∀ᵐ x ∂volume, difference e h f x = M x (difference e h u x) +
      oneHoleOpStep e h M x (u (x + h • e)) := by
  have shift := (measurePreserving_add_right (volume : Measure (Space n))
    (h • e)).quasiMeasurePreserving.ae_eq val
  filter_upwards [step_value e h f,step_value e h u,val,shift] with x a b r s
  change f (x + h • e) = M (x + h • e) (u (x + h • e)) at s
  rw [a,b,r,s]
  exact op_split _ _ _ _ _

def OneHoleDoubleProduct (M : Space n → H →L[ℝ] H) (u f : Column n H) : Prop :=
  ∀ (c k : Fin n) (t h : ℝ),
    let d := EuclideanSpace.single c (1:ℝ)
    let e := EuclideanSpace.single k (1:ℝ)
    ∀ᵐ x ∂volume, oneHoleDouble c k t h f x =
      (M x (oneHoleDouble c k t h u x) +
        oneHoleOpStep e h M x (difference d t u (x + h • e))) +
      (oneHoleOpStep d t M x (difference e h u (x + t • d)) +
        oneHoleOpStep e h (oneHoleOpStep d t M) x (u (x + h • e + t • d)))

/-- The same identity applies to the signed increment itself and to
the principal product of its coefficient with a physical Hessian. -/
theorem oneHole_double_product_ae (M : Space n → H →L[ℝ] H) (u f : Column n H)
    (val : ∀ᵐ x ∂volume, f x = M x (u x)) : OneHoleDoubleProduct M u f := by
  intro c k t h d e
  have fst := first_product d t M u f val
  have left := (measurePreserving_add_right (volume : Measure (Space n))
    (h • e)).quasiMeasurePreserving.ae fst
  have right := (measurePreserving_add_right (volume : Measure (Space n))
    (t • d)).quasiMeasurePreserving.ae_eq (step_value e h u)
  filter_upwards [step_value e h (difference d t f),step_value e h (difference d t u),
    fst,left,right] with x a b r s v
  change difference d t f (x + h • e) = M (x + h • e) (difference d t u (x + h • e)) +
    oneHoleOpStep d t M (x + h • e) (u (x + h • e + t • d)) at s
  change difference e h u (x + t • d) =
    h⁻¹ • (u (x + t • d + h • e) - u (x + t • d)) at v
  rw [add_right_comm x (t • d) (h • e)] at v
  change difference e h (difference d t f) x =
    (M x (difference e h (difference d t u) x) + _) + _
  rw [a,b,v,s,r,add_sub_add_comm,smul_add]
  exact congrArg₂ (· + ·)
    (op_split (M x) (M (x + h • e)) h (difference d t u x) (difference d t u (x + h • e)))
    (op_split (oneHoleOpStep d t M x) (oneHoleOpStep d t M (x + h • e)) h
      (u (x + t • d)) (u (x + h • e + t • d)))

end ThermalCrystals.Ground.LiftRegularity

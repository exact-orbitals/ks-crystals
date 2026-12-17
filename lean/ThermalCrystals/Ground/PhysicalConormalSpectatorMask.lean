import ThermalCrystals.Ground.PhysicalJointPotential
import ThermalCrystals.Ground.GenericAngularGaugedPlateau
import ThermalCrystals.Ground.GenericTwoTagExteriorGate

/-! # Physical spectator identities at every point of the moving complex form -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic
open private columnForm_conj column_diag from ThermalCrystals.Ground.TwoHoleFormPolarization
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C b : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "S" => Λ.supercell l hl
local notation "P" => Phys × Phys

private theorem complex_form_conj (z : P) (u v : Q.Carrier) :
    conj (referenceChartPair Q u v z)=referenceChartPair Q v u z :=
  columnForm_conj _ _ _ _

private theorem column_mult_plateau {a b : Rep n} (fix : ∀ q, a q*b q=b q) (v : ColumnSpace' S n) :
    twoHoleColumnMult S a (twoHoleColumnMult S b v)=twoHoleColumnMult S b v := by
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae a (twoHoleColumnMult S b v),twoHoleColumnMult_ae b v] with p ha hb
  rw [ha,hb,←mul_assoc,←Complex.ofReal_mul,fix]

/-- Exact mixed form stabilization of nested spectator multipliers throughout the x/y
chart, including its physical mass shift. The outer derivative is absent on the
inner test by the native complex kinetic plateau identity. -/
theorem referenceChartPair_plateau {a b : Rep n} (A : FirstDerivatives S a) (B : FirstDerivatives S b)
    (fix : ∀ q, a q*b q=b q) (T J : Q.Carrier →L[ℂ] Q.Carrier)
    (outer : ∀ u, Q.evaluation (T u)=twoHoleColumnMult S a (Q.evaluation u))
    (inn : ∀ u, Q.evaluation (J u)=twoHoleColumnMult S b (Q.evaluation u))
    (z : P) (u v : Q.Carrier) :
    referenceChartPair Q (J (J u)) (T v) z=referenceChartPair Q (J (J u)) v z := by
  rw [←complex_form_conj z (T v),←complex_form_conj z v]
  apply congrArg
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  have du : TwoHoleFormDomain X Y δ (Q.evaluation u) := (Q.mem_domain_iff _).mpr ⟨_,rfl⟩
  have dv : TwoHoleFormDomain X Y δ (Q.evaluation v) := (Q.mem_domain_iff _).mpr ⟨_,rfl⟩
  have phy := Γ.twoHoleRegularFormPair_squared_plateau hN gr X Y Z ζ z.1 z.2 A B fix dv.memH1 du.memH1
  simp only [referenceChartPair,twoHoleShiftedFormPair,outer,inn]
  rw [phy]
  congr 2
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_twoHoleColumnMult S a)
  exact (sym _ _).trans (congrArg (inner ℂ (Q.evaluation v)) (column_mult_plateau fix _))

/-- The exact complex shifted form has the native spectator IMS loss, in the same
kinetic normalization as the Cartesian angular chart. -/
theorem referenceChartPair_ims {a : Rep n} (A : FirstDerivatives S a)
    (symm : ∀ (π : Equiv.Perm (Fin n)) q, a (q ∘ π)=a q)
    (T : Q.Carrier →L[ℂ] Q.Carrier) (act : ∀ u, Q.evaluation (T u)=twoHoleColumnMult S a (Q.evaluation u))
    (z : P) (u : Q.Carrier) :
    (referenceChartPair Q (T u) (T u) z).re = (referenceChartPair Q (T (T u)) u z).re+
      (∑ i, ∑ j, ‖twoHoleColumnMult S (A.d i j) (Q.evaluation u)‖^2)/2 := by
  rw [←complex_form_conj z u,Complex.conj_re]
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  have du : TwoHoleFormDomain X Y δ (Q.evaluation u) := (Q.mem_domain_iff _).mpr ⟨_,rfl⟩
  have h := Γ.twoHoleRegularForm_ims hN gr Z ζ z.1 z.2 du A symm
  rw [referenceChartPair,column_diag,act]
  unfold referenceChartPair twoHoleShiftedFormPair
  simp only [act,Complex.add_re,Complex.re_ofReal_mul]
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_twoHoleColumnMult S a)
  have innerEq := congrArg Complex.re (sym (Q.evaluation u) (twoHoleColumnMult S a (Q.evaluation u)))
  change (inner ℂ (twoHoleColumnMult S a (Q.evaluation u)) _).re=_ at innerEq
  rw [show (inner ℂ (twoHoleColumnMult S a (Q.evaluation u)) _).re=‖twoHoleColumnMult S a (Q.evaluation u)‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at innerEq
  dsimp only at h
  dsimp only [Z,ζ] at h
  change ‖twoHoleColumnMult S a (Q.evaluation u)‖^2 = (inner ℂ (Q.evaluation u) (twoHoleColumnMult S a (twoHoleColumnMult S a (Q.evaluation u)))).re at innerEq
  rw [h,innerEq]
  ring

/-- The true x-dependent increment commutes with the spectator multiplier. Its
kinetic part and the physical mass shift cancel at the same second-tag position. -/
theorem JointPotentialMatrix.increment_mask_move (D : JointPotentialMatrix Q b) {z : P} (hz : ‖z‖≤b)
    {a : Rep n} (T : Q.Carrier →L[ℂ] Q.Carrier) (act : ∀ u, Q.evaluation (T u)=twoHoleColumnMult S a (Q.evaluation u))
    (u v : Q.Carrier) :
    frozenXForm Q (T (T u)) v z=frozenXForm Q (T u) (T v) z := by
  have comm (w : P) (hw : ‖w‖≤b) : referenceChartPair Q (T (T u)) v w-referenceChartPair Q (T u) (T v) w =
      inner ℂ (T (T u)) v-inner ℂ (T u) (T v) := by
    let val := fun p : ColumnIndex' n => (iteratedFDeriv ℝ 0 (fun w => Γ.twoHolePotentialIncrement hN gr X Y w p.2.2.2) w Fin.elim0 : ℂ)
    let op := twoHoleColumnMult S a
    let F (u v : Q.Carrier) (p : ColumnIndex' n) := val p * (conj (Q.evaluation u p)*Q.evaluation v p)
    have left := (D.jets 0 Fin.elim0 w hw (T (T u)) v).2.1 rfl
    have right := (D.jets 0 Fin.elim0 w hw (T u) (T v)).2.1 rfl
    have eq : (∫ p, F (T (T u)) v p ∂columnMeasure' S n) = ∫ p, F (T u) (T v) p ∂columnMeasure' S n := by
      apply integral_congr_ae
      filter_upwards [twoHoleColumnMult_ae a (Q.evaluation (T u)),twoHoleColumnMult_ae a (Q.evaluation v)]
        with p hx hy
      dsimp only [F]
      rw [act (T u),act v,hx,hy,map_mul,Complex.conj_ofReal]
      ring
    change _ = ∫ p, F (T (T u)) v p ∂columnMeasure' S n at left
    change _ = ∫ p, F (T u) (T v) p ∂columnMeasure' S n at right
    rw [←left,←right] at eq
    linear_combination eq
  have hz' : ‖((0:Phys),z.2)‖≤b := (show ‖((0:Phys),z.2)‖≤‖z‖ by simp [Prod.norm_def]).trans hz
  unfold frozenXForm
  linear_combination comm z hz - comm (0,z.2) hz'

end ThermalCrystals.Ground.GroundCell

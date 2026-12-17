import ThermalCrystals.Ground.PhysicalConormalTransverseIMS
/-! # Transport of the physical x-field through squared transverse masks -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic LiftRegularity ColumnEngine TransverseDomain
open private reference_pair_smul from ThermalCrystals.Ground.PhysicalConormalFormAction
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "volY" => (volume : Measure Phys)
local notation "L" => Λ.supercell l hl
variable {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
local notation "S" => supported Q.Carrier mY

private theorem reference_pair_real_smul (s t : ℝ) (u v : Q.Carrier) (z : Phys × Phys) :
    referenceChartPair Q (s • u) (t • v) z = (s*t) • referenceChartPair Q u v z := by
  rw [←Complex.coe_smul,←Complex.coe_smul,reference_pair_smul,←Complex.coe_smul]
  simp [smul_eq_mul]

private theorem frozen_real_smul (s t : ℝ) (u v : Q.Carrier) (z : Phys × Phys) :
    frozenXForm Q (s • u) (t • v) z=(s*t) • frozenXForm Q u v z := by
  simp only [frozenXForm,reference_pair_real_smul,smul_sub]

private theorem mask_square_ae (T : Q.Carrier →L[ℂ] Q.Carrier) (η : Phys → ℝ) (J : S →L[ℂ] S)
    (jm : ∀ u, ⇑((J u).val) =ᵐ[volY] fun y => η y • T (u.val y)) (u : S) :
    ⇑((J (J u)).val) =ᵐ[volY] fun y => (η y*η y) • T (T (u.val y)) := by
  filter_upwards [jm u,jm (J u)] with y e ee
  exact ee.trans ((congrArg (fun w => η y • T w) e).trans (by rw [T.map_smul_of_tower,smul_smul]))

/-- The integral increment of the original Γ spectator form commutes with the
physical mask. Both tags and the true selected pair are still present. -/
theorem PhysicalSecondTagFields.supported_increment_move (F : PhysicalSecondTagFields Q a D K)
    (G : FullSpectatorFields Q b K) (data : JointPotentialMatrix Q b) (ba : b≤a) (cap : Y₀⊆ball 0 b)
    {x : Phys} (hx : ‖x‖<b) {g : Rep n} (T : Q.Carrier →L[ℂ] Q.Carrier)
    (act : ∀ u, Q.evaluation (T u)=twoHoleColumnMult L g (Q.evaluation u))
    (η : Phys → ℝ) (J : S →L[ℂ] S) (jm : ∀ u, ⇑((J u).val) =ᵐ[volY] fun y => η y • T (u.val y))
    (A : Phys → S →L⋆[ℂ] S →L[ℂ] ℂ) (am : ∀ z, ‖z‖<b → ∀ u v, A z u v=∫ y in Y₀, referenceChartPair Q (u.val y) (v.val y) (z,y))
    (u v : S) :
    A x (J (J u)) v-A 0 (J (J u)) v=A x (J u) (J v)-A 0 (J u) (J v) := by
  have h0 : ‖(0:Phys)‖<b := by simpa only [norm_zero] using (norm_nonneg x).trans_lt hx
  have delta (u v : S) : A x u v-A 0 u v=∫ y in Y₀, frozenXForm Q (u.val y) (v.val y) (x,y) := by
    apply (congrArg₂ (fun z w : ℂ => z-w) (am x hx u v) (am 0 h0 u v)).trans
    exact (integral_sub (F.reference_pair_integrable G ba mY cap hx u.val v.val)
      (F.reference_pair_integrable G ba mY cap h0 u.val v.val)).symm
  apply (delta (J (J u)) v).trans
  apply Eq.trans _ (delta (J u) (J v)).symm
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem mY,ae_restrict_of_ae (mask_square_ae mY T η J jm u),
    ae_restrict_of_ae (jm u),ae_restrict_of_ae (jm v)] with y hy sq ju jv
  have hz : ‖(x,y)‖≤b := by simpa only [Prod.norm_def,max_le_iff] using And.intro hx.le (mem_ball_zero_iff.mp (cap hy)).le
  let z := (x,y)
  let r := η y
  let f := u.val y
  let h := v.val y
  have left : frozenXForm Q ((J (J u)).val y) h z=frozenXForm Q ((r*r) • T (T f)) h z :=
    congrArg (fun w => frozenXForm Q w h z) sq
  have right : frozenXForm Q ((J u).val y) ((J v).val y) z=frozenXForm Q (r • T f) (r • T h) z :=
    congrArg₂ (fun v w => frozenXForm Q v w z) ju jv
  have f₁ := frozen_real_smul (Q:=Q) (r*r) 1 (T (T f)) h z
  rw [one_smul,mul_one] at f₁
  exact left.trans (f₁.trans ((congrArg ((r*r) • ·) (data.increment_mask_move hz T act f h)).trans
    ((frozen_real_smul r r (T f) (T h) z).symm.trans right.symm)))

end ThermalCrystals.Ground.GroundCell

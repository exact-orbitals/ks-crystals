import ThermalCrystals.Ground.PhysicalSecondTagMask
import ThermalCrystals.Ground.GenericAngularSpectatorMultiplier
import ThermalCrystals.Ground.GenericAngularTransverseVelocity
import ThermalCrystals.Ground.PhysicalConormalTransverseIMS
/-! # The normalized physical H¹ fibre and its native exterior mask -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain LiftRegularity
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "L" => Λ.supercell l hl
local notation "volY" => (volume : Measure Phys)

/-- Kinetic evaluation corresponding to multiplication of the full physical energy by α. -/
def conormalEvaluation (α : ℝ) : Q.Carrier →L[ℂ] ColumnSpace' L n :=
  Real.sqrt α • Q.evaluation

theorem conormalEvaluation_injective {α : ℝ} (ha : 0<α) : Function.Injective (conormalEvaluation Q α) := by
  intro u v eq
  apply physicalEvaluation_injective Q
  change Real.sqrt α • Q.evaluation u=Real.sqrt α • Q.evaluation v at eq
  exact (smul_right_injective _ (Real.sqrt_pos.mpr ha).ne') eq

/-- A physical transverse graph with the consistently normalized embedding. -/
abbrev conormalTransverseChart {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) :=
  supportedChart (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY

/-- The spectral spectator action on the actual norming carrier. Existence follows
from preservation of the native H¹ exterior domain. -/
def conormalSpectatorMap {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q) :
    Q.Carrier →L[ℂ] Q.Carrier :=
  (lift_twoHole_spectator Q.evaluation (physicalEvaluation_injective Q) Q.mem_domain_iff d sg).choose

theorem conormalSpectatorMap_act {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (u : Q.Carrier) : Q.evaluation (conormalSpectatorMap Q d sg u)=twoHoleColumnMult L g (Q.evaluation u) :=
  (lift_twoHole_spectator Q.evaluation (physicalEvaluation_injective Q) Q.mem_domain_iff d sg).choose_spec u

private theorem map_scaled {α : ℝ} {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (u : Q.Carrier) : conormalEvaluation Q α (conormalSpectatorMap Q d sg u)=twoHoleColumnMult L g (conormalEvaluation Q α u) := by
  change Real.sqrt α • Q.evaluation (conormalSpectatorMap Q d sg u)=twoHoleColumnMult L g (Real.sqrt α • Q.evaluation u)
  rw [conormalSpectatorMap_act,ContinuousLinearMap.map_smul_of_tower]

/-- The physical mask used by the conormal chart. The transverse derivatives act
by the Cartesian derivatives of the real cutoff. -/
def conormalGate {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) : (conormalTransverseChart Q ha mY).Mask :=
  mask (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY (conormalSpectatorMap Q d sg) (twoHoleColumnMult L g)
    (map_scaled Q d sg) (isSelfAdjoint_twoHoleColumnMult L g).adjoint_eq η sm comp

theorem conormalGate_form_ae {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) (u : supported Q.Carrier mY) :
    ⇑(((conormalGate Q ha mY d sg η sm comp).form u).val) =ᵐ[volY] fun y => η y • conormalSpectatorMap Q d sg (u.val y) :=
  mask_form_ae ..

/-- The transverse first-order drift on this original supported graph is the true
physical radial direction at the origin of the displacement chart. -/
def conormalVelocity {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {g : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) :
    (conormalGate Q ha mY d sg η sm comp).Velocity :=
  velocityOfAction _ 0 (twoHoleColumnMult L g) η (fun _ => mask_value_ae ..)

/-- The normalized spectator derivative acts on the original kinetic value. Its
fixed-system operator bound, needed for interior difference quotients, never
asks the input state for a second spectator derivative. -/
theorem conormalDerivative_kinetic_bound {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (g : Rep n) (η : Phys → ℝ) (hη : MemLp η ⊤ volY) :
    ∃ c : ℝ, 0≤c ∧ ∀ u : supported Q.Carrier mY,
      ‖Real.sqrt α • conormalSpectatorDerivative (Q:=Q) mY g η hη u‖≤c*‖(conormalTransverseChart Q ha mY).embed u‖ := by
  let D := observe (twoHoleColumnMult L g) η hη
  refine ⟨‖D‖,norm_nonneg _,?_⟩
  intro u
  let z := (conormalTransverseChart Q ha mY).embed u
  have e : Real.sqrt α • conormalSpectatorDerivative (Q:=Q) mY g η hη u=D z := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (Real.sqrt α) (conormalSpectatorDerivative (Q:=Q) mY g η hη u),
      conormalSpectatorDerivative_ae (Q:=Q) mY g η hη u,observe_ae (twoHoleColumnMult L g) η hη z,
      embed_ae (conormalEvaluation Q α) mY u] with y es ed eo ez
    change z y=Real.sqrt α • Q.evaluation (u.val y) at ez
    change D z y=η y • (twoHoleColumnMult L g) (z y) at eo
    let T := twoHoleColumnMult L g
    let w := Q.evaluation (u.val y)
    have eq₁ : Real.sqrt α • (conormalSpectatorDerivative (Q:=Q) mY g η hη u) y=Real.sqrt α • (η y • T w) :=
      congrArg ((Real.sqrt α) • ·) ed
    have eq₂ : D z y=η y • T (Real.sqrt α • w) := eo.trans (congrArg (fun t => η y • T t) ez)
    have rearrange : Real.sqrt α • (η y • T w)=η y • T (Real.sqrt α • w) := by
      rw [T.map_smul_of_tower,smul_comm (Real.sqrt α)]
    exact es.trans (eq₁.trans (rearrange.trans eq₂.symm))
  exact (congrArg norm e).trans_le (D.le_opNorm z)

end ThermalCrystals.Ground.GroundCell

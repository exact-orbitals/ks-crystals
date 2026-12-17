import ThermalCrystals.Ground.PhysicalConormalTower
import ThermalCrystals.Ground.PhysicalConormalFixedRadii
import ThermalCrystals.Ground.PhysicalConormalFixedMasks

/-! # Reading the original column throughout a common conormal core -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep
variable {F Q K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "μ" => (volume : Measure Phys)
local notation "H" => Lp K 2 μ


/-- Agreement of a fixed physical spectator observation on two fixed tag
regions. This relation can be composed through a sequence of native crops. -/
def CoreAgreement (G : AngularChartDomain F Q H 3) (T : K →L[ℂ] K) (X Y : Set Phys)
    (v w : Lp F 2 μ) : Prop :=
  ∀ᵐ x ∂μ, x∈X → ∀ᵐ y ∂μ, y∈Y → T (G.kinetic (v x) y)=T (G.kinetic (w x) y)

omit [CompleteSpace F] [CompleteSpace Q] in
theorem crop_core_agreement {G : AngularChartDomain F Q (Lp K 2 μ) 3} (s : ConormalInteriorStep G) (T : K →L[ℂ] K) (X Y : Set Phys)
    (fixedX : ∀ x∈X, s.χ ‖x‖=1)
    (fixedY : ∀ v : H, ∀ᵐ y ∂μ, y∈Y → T (s.J.value v y)=T (v y)) (w : Lp F 2 μ) :
    CoreAgreement (F:=F) (Q:=Q) (K:=K) G T X Y (crop (G:=G) s w) w := by
  filter_upwards [s.crop_ae w] with x crop hx
  rw [crop,fixedX x hx,one_smul,s.J.kinetic]
  exact fixedY _

omit [CompleteSpace F] [CompleteSpace Q] in
theorem foldl_core_agreement {G : AngularChartDomain F Q (Lp K 2 μ) 3} (s : ℕ → ConormalInteriorStep G) (T : K →L[ℂ] K) (X Y : Set Phys)
    (single : ∀ (j : ℕ) (w : Lp F 2 μ), CoreAgreement (F:=F) (Q:=Q) (K:=K) G T X Y (crop (G:=G) (s j) w) w) (steps : List ℕ) (w : Lp F 2 μ) :
    CoreAgreement (F:=F) (Q:=Q) (K:=K) G T X Y (steps.foldl (fun (v : Lp F 2 μ) (j : ℕ) => crop (G:=G) (s j) v) w) w := by
  induction steps generalizing w with
  | nil => exact .of_forall fun _ _ => .of_forall fun _ _ => rfl
  | cons j steps ih =>
    filter_upwards [ih (crop (G:=G) (s j) w),single j w] with x hx sx bx
    filter_upwards [hx bx,sx bx] with y hy sy by'
    exact (hy by').trans (sy by')

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
open private map_scaled from ThermalCrystals.Ground.PhysicalConormalGate
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C D b : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "S" => Λ.supercell l hl
local notation "μ" => (volume : Measure Phys)
private theorem column_right_plateau {a b : Rep n} (fix : ∀ q, a q*b q=b q) (v : ColumnSpace' S n) :
    twoHoleColumnMult S b (twoHoleColumnMult S a v)=twoHoleColumnMult S b v := by
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae b (twoHoleColumnMult S a v),twoHoleColumnMult_ae a v,twoHoleColumnMult_ae b v] with p outer inner base
  rw [outer,inner,base,←mul_assoc,←Complex.ofReal_mul,mul_comm (b _) (a _),fix]

/-- An eightfold physical spectator observation of the true y-gated value equals
the ungated observation on the common transverse ball, at every index. -/
theorem conormalFixedGate_value_core (hD : 1≤D) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (hd : 0<δ) (hb : 0<b) (j : ℕ) (v : Lp (ColumnSpace' S n) 2 μ) :
    let d := conormalFixedMaskFirst S n X Y δ j
    let sg := conormalFixedMask_perm n X Y δ j
    let η := conormalFixedYCut b j
    let h := conormalFixedYCut_spec hb j
    let J := conormalGate Q (conormalAlpha_pos hD) mY d sg η h.1 h.2.1
    let T := twoHoleColumnMult S (twoHoleSmoothRep n X Y (2*(2*(2*δ))))
    ∀ᵐ y ∂μ, y∈closedBall 0 (b/4) → T (J.value v y)=T (v y) := by
  intro d sg η h J T
  have eq := mask_value_ae (conormalEvaluation Q (2*D)) (conormalEvaluation_injective Q (conormalAlpha_pos hD)) mY
    (conormalSpectatorMap Q d sg) (twoHoleColumnMult S (conormalFixedMask n X Y δ j)) (map_scaled Q d sg)
    (isSelfAdjoint_twoHoleColumnMult S _).adjoint_eq η h.1 h.2.1 v
  filter_upwards [eq] with y hy by'
  change J.value v y=η y • _ at hy
  have one : η y=1 := h.2.2.2 y by'
  rw [hy,one,one_smul]
  exact column_right_plateau (conormalFixedMask_core n X Y hd j) (v y)

end ThermalCrystals.Ground.GroundCell

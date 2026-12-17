import ThermalCrystals.Ground.PhysicalConormalFormAction
import ThermalCrystals.Ground.PhysicalConormalNormalization

/-! # The actual complex two-hole chart on the supported transverse form space -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary LiftRegularity ColumnEngine TransverseDomain
open private sqrt_integral_sq_lp from ThermalCrystals.Ground.GenericConormalFormTransport
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "volY" => (volume : Measure Phys)

private theorem supported_mass {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (u : supported B mY) :
    ∫ y in Y₀, ‖u.val y‖^2 = ‖u‖^2 := by
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · have non : 0≤∫ y, ‖u.val y‖^2 := integral_nonneg fun _ => sq_nonneg _
    rw [← Real.sq_sqrt non,sqrt_integral_sq_lp]
    rfl
  · filter_upwards [(mem_supported_iff mY u.val).mp u.property] with y hy hout
    simp [hy hout]

/-- The complex spectator chart acts on the same supported Hilbert fibre for
every x and every ensemble state. Coercivity is uniform on the explicit smaller
x ball and the full Taylor bounds keep the physical constants. -/
theorem PhysicalSecondTagFields.exists_supported_action (F : PhysicalSecondTagFields Q a D K)
    (G : FullSpectatorFields Q b K) (ba : b≤a) (nn : ∀ i, 0≤K i) (hD : 1≤D)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀ ⊆ ball 0 b) :
    let S := supported Q.Carrier mY
    ∃ A : Phys → S →L⋆[ℂ] S →L[ℂ] ℂ,
      (∀ x, ‖x‖<b → ∀ u v, A x u v=∫ y in Y₀, referenceChartPair Q (u.val y) (v.val y) (x,y)) ∧
      (∀ u v, ContDiffOn ℝ ∞ (fun x => A x u v) (ball 0 b)) ∧
      (∀ i x, ‖x‖<b → ∀ u v, ‖iteratedFDeriv ℝ i (fun y => A y u v) x‖≤K i*(‖u‖*‖v‖)) ∧
      ∀ x, ‖x‖<b → K 1*‖x‖≤1/(2*D) → ∀ u, ‖u‖^2 ≤ (2*D)*(A x u u).re := by
  intro S
  let B0 := PhysicalSecondTagFields.exists_integrated_action (Q:=Q) F G ba nn mY cap
  let B := B0.choose
  have exactB := B0.choose_spec.1
  let A (x : Phys) : S →L⋆[ℂ] S →L[ℂ] ℂ := (B x).bilinearComp S.subtypeL S.subtypeL
  refine ⟨A,?_,?_,?_,?_⟩
  · intro x hx u v
    change B x u.val v.val=_
    exact exactB x hx u.val v.val
  · intro u v
    change ContDiffOn ℝ ∞ (fun x => B x u.val v.val) _
    exact B0.choose_spec.2.1 u.val v.val
  · intro i x hx u v
    change ‖iteratedFDeriv ℝ i (fun x => B x u.val v.val) x‖ ≤ K i*(‖u.val‖*‖v.val‖)
    exact B0.choose_spec.2.2 i x hx u.val v.val
  intro x hx small u
  let f (y : Phys) := referenceChartPair Q (u.val y) (u.val y) (x,y)
  have hi : IntegrableOn f Y₀ volY := F.reference_pair_integrable G ba mY cap hx u.val u.val
  have eq : (A x u u).re = ∫ y in Y₀, (f y).re := by
    change ((B x) u.val u.val).re = _
    rw [exactB x hx]
    exact (integral_re hi).symm
  rw [eq, ←integral_const_mul,←supported_mass mY u]
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm (Lp.memLp u.val).aestronglyMeasurable).mp (Lp.memLp u.val)).restrict (hi.re.const_mul _)
  exact ae_restrict_of_forall_mem mY (fun y hy => F.conormal_coercivity hD (hx.le.trans ba) ((mem_ball_zero_iff.mp (cap hy)).le.trans ba) small (u.val y))

end ThermalCrystals.Ground.GroundCell

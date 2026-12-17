import ThermalCrystals.Ground.PhysicalConormalInteriorForm
import ThermalCrystals.QuotientBallCutoff

/-! # The interior conormal step on the original ground form and exterior gate -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C b r D : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C} {K B : ℕ → ℝ}
local notation "L" => Λ.supercell l hl

/-- The scalar profile of the physical radial cutoff. Its ambient realization is
the original compact radial bump, including at the origin. -/
def conormalRadialCut (t : ℝ) (s : ℝ) := Real.smoothTransition (((3*t/4+t/2)/2-s)/((3*t/4-t/2)/2))

private theorem radialCut_eq (t : ℝ) (x : Phys) : conormalRadialCut t ‖x‖=Interior.radialCutoff 0 (t/2) (3*t/4) x := by
  simp [conormalRadialCut,Interior.radialCutoff,dist_zero_right]

private theorem radialCut_smooth (t : ℝ) : ContDiff ℝ ∞ (conormalRadialCut t) := by
  unfold conormalRadialCut
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)


/-- Given the physical chart family, every strictly interior scale and transverse
cutoff give a native conormal step. Its full smooth form on the graph is the
original shifted Γ action and its mass shift removes both C and the gauge square. -/
theorem HasPhysicalConormalCharts.interiorStep_with_velocity (hD : 1≤D) (charts : HasPhysicalConormalCharts Q b r D hD K B)
    (rb : r≤b) (hC : 0≤C) (hK : ∀ j, 0≤K j) (hB : ∀ j, 0≤B j) {t : ℝ} (ht : 0<t) (small : t<r)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀⊆ball 0 b)
    {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (comp : HasCompactSupport η) :
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) mY
    let J := conormalGate Q (conormalAlpha_pos hD) mY d sg η sm comp
    let ζ := twoHoleSiteCharge M l hl Y
    ∃ s : ConormalInteriorStep G,
      s.vel.row=radialVelocity (K:=ColumnSpace' L n) 0 ∧
      s.J=J ∧ s.U=ball 0 r ∧ s.O=ball 0 t ∧ s.χ=conormalRadialCut t ∧
      s.Z=twoHoleSiteCharge M l hl X ∧ s.ζ=ζ ∧ s.κ=C+ζ^2/2 ∧ s.σ=0 ∧
      (∀ p, 0≤p → p≤t/2 → s.χ p=1) ∧
      (∀ x∈s.U, ∀ f h, s.F₀.val x f h=(2*D) • ∫ y in Y₀, referenceChartPair Q
        ((G.spectator f).val y) ((G.spectator h).val y) (x,y)) := by
  classical
  intro G J ζ
  let T₁ k := (2*D)*(2*conormalJetCap K k+conormalJetCap B k)
  let T₂ k := (2*D)*conormalJetCap B k
  let get k := charts k mY cap d sg η sm comp
  let A (k : ℕ) : J.ChartForm (ball 0 r) k (n*3) 0 (T₁ k) (T₂ k) := (get k).choose
  have read (k : ℕ) (x : Phys) (hx : x∈ball 0 r) (f h) :
      (A k).full x f h=(2*D) • ∫ y in Y₀, referenceChartPair Q ((G.spectator f).val y) ((G.spectator h).val y) (x,y) :=
    (get k).choose_spec.1 x ((mem_ball_zero_iff.mp hx).trans_le rb) _ _
  have eq (k : ℕ) (x : Phys) (hx : x∈ball 0 r) : (A k).full x=(A 0).full x := by
    ext f h
    exact (read k x hx f h).trans (read 0 x hx f h).symm
  let F := AngularChartDomain.Mask.ChartForm.commonFull isOpen_ball A eq
  have capK : 0≤conormalJetCap K 0 := Finset.sum_nonneg (fun i _ => hK i)
  have capB : 0≤conormalJetCap B 0 := Finset.sum_nonneg (fun i _ => hB i)
  have cut := Interior.radialCutoff_spec (0:Phys) (show 0<t/2 by linarith) (show t/2<3*t/4 by linarith)
  have sameCut : (fun x : Phys => conormalRadialCut t ‖x‖)=Interior.radialCutoff 0 (t/2) (3*t/4) := funext (radialCut_eq t)
  let A₀ := (A 0).restrict (ball_subset_ball small.le)
  have cost : ∀ i, ∃ c : ℝ, 0≤c ∧ ∀ f, ‖A₀.derivative i f‖≤c*‖G.embed f‖ := by
    intro i
    have e := (get 0).choose_spec.2.2 i
    let hη : MemLp η ⊤ (volume : Measure Phys) := sm.continuous.memLp_top_of_hasCompactSupport comp volume
    let dᵢ : Rep n := d.d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    have bound₀ := @conormalDerivative_kinetic_bound Λ M l n hl Γ hN gr X Y δ C Q (2*D) (conormalAlpha_pos hD) Y₀ mY dᵢ η hη
    obtain ⟨c,hc,bound⟩ := bound₀
    refine ⟨c,hc,fun f => ?_⟩
    exact (congrArg (fun T : supported Q.Carrier mY →L[ℂ] Lp (ColumnSpace' L n) 2 (volume : Measure Phys) => ‖T f‖) e).trans_le (bound f)
  let s : ConormalInteriorStep G := {
    J := J, vel := conormalVelocity Q (conormalAlpha_pos hD) mY d sg η sm comp
    U := ball 0 r, O := ball 0 t, openU := isOpen_ball, convex := convex_ball .., openO := isOpen_ball
    R := (r+t)/2, r := 3*t/4, b := t, hR := by linarith, hr := by linarith, gap := by linarith
    padded := ball_subset_closedBall, outer := closedBall_subset_ball (by linarith), inner := closedBall_subset_ball (by linarith)
    radius := r, bounded := fun _ hx => (mem_ball_zero_iff.mp hx).le
    Z := twoHoleSiteCharge M l hl X, ζ := ζ, κ := C+ζ^2/2, σ := 0, C₁ := T₁ 0, C₂ := T₂ 0
    hZ := twoHoleSiteCharge_nonneg .., hζ := twoHoleSiteCharge_nonneg .., hκ := by positivity, hσ := le_rfl
    h₁ := by dsimp [T₁]; positivity
    h₂ := by dsimp [T₂]; positivity
    m := n*3, A := A₀, F₀ := F, same := fun _ _ => rfl, cost := cost
    χ := conormalRadialCut t, smooth := sameCut ▸ cut.1.1, compact := sameCut ▸ cut.1.2.1
    outside := by
      intro p hp
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    diff := fun _ _ => (radialCut_smooth t).differentiable (by simp) _ }
  refine ⟨s,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,read 0⟩
  intro p _ hp
  exact Real.smoothTransition.one_of_one_le ((one_le_div (show 0<(3*t/4-t/2)/2 by linarith)).mpr (by linarith))

end ThermalCrystals.Ground.GroundCell

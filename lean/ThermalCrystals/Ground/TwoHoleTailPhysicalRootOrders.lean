import ThermalCrystals.Ground.TwoHoleTailPhysicalWiderRoot
import ThermalCrystals.Ground.TwoHoleTailPadFamilies
import ThermalCrystals.Ground.GenericConormalInteriorStep

/-! Assemble the fixed-order root data from native interior rows. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- The x cutoffs are shared by the root payments and the quotient tests. -/
structure PhysicalRootCutoffs (top : ℕ) (t c : ℝ) (χ : ℕ → ℝ → ℝ) where
  radius : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ radius j
  inside : ∀ j ≤ top, radius j < t
  smooth : ∀ j, ContDiff ℝ ∞ (fun x : Phys => χ j ‖x‖)
  compact : ∀ j, HasCompactSupport (fun x : Phys => χ j ‖x‖)
  vanish : ∀ j, ∀ r > radius j, χ j r = 0
  diff : ∀ j, ∀ r > 0, DifferentiableAt ℝ (χ j) r
  meas : ∀ j, Measurable (χ j)
  pos : ∀ j r, 0 ≤ χ j r
  unit : ∀ j r, χ j r ≤ 1
  nest : ∀ j r, |χ j r| ≤ χ (j+1) r
  derivative : ∀ j ≤ top, ∀ x i, |fderiv ℝ (fun z : Phys => χ j ‖z‖) x (EuclideanSpace.single i 1)| ≤
    c * χ (j+1) ‖x‖
  core : ∀ j r, r ≤ t/(2*((top:ℝ)+2)) → χ j r = 1

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ} {G : AngularChartDomain F Q H n}

private theorem root_row_at_gate (s : ConormalInteriorStep G) (J : G.Mask) (v : J.Velocity)
    (gate : s.J = J) (hv : s.vel.row = v.row) {Z ζ κ : ℝ}
    (hZ : s.Z = Z) (hζ : s.ζ = ζ) (hκ : s.κ = κ)
    (u : Lp F 2 μ) (row : s.Row u) :
    ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s.U → ∀ f,
      tagFormRow G.kinetic Z (s.F₀.addConstant s.openU
        (angularTransverseForm G.kinetic G.dy v.derivative ζ κ)).val u φ (J.full (J.full f)) = 0 := by
  have hd : s.vel.derivative = v.derivative := by
    change s.vel.row.comp (ContinuousLinearMap.pi G.dy) = v.row.comp (ContinuousLinearMap.pi G.dy)
    rw [hv]
  intro φ hs hc hu f
  have eq := row φ hs hc hu f
  unfold ConormalInteriorStep.fullForm at eq
  rw [hd, hZ, hζ, hκ, gate] at eq
  exact eq

/-- Assemble only the physical data. The already proved fixed-order
induction consumes this record without any choice of a new gate or cutoff. -/
def physical_order_root_data {Ncol K₂ top m : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol)
    {Z ζ κ Zmax ζmax κmax C₁ C₂ r t B c : ℝ}
    (hZ : 0 ≤ Z ∧ Z ≤ Zmax) (hζ : 0 ≤ ζ ∧ ζ ≤ ζmax) (hκ : 0 ≤ κ ∧ κ ≤ κmax)
    (norming : ∀ f, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i, ‖G.dy i f‖^2)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    {χ : ℕ → ℝ → ℝ} (cuts : PhysicalRootCutoffs top t c χ) (tr : t ≤ r) (small : t ≤ 1)
    (s : ℕ → ConormalInteriorStep G)
    (steps : ∀ j ≤ top, (s j).J = J j ∧ (s j).vel.row = (vel j).row ∧
      (s j).U = ball 0 r ∧ (s j).Z = Z ∧ (s j).ζ = ζ ∧ (s j).κ = κ ∧
      (∀ x ∈ ball (0 : Phys) t, ∀ f h, (s j).F₀.val x f h =
        (A j).action x (G.spectator f) (G.spectator h)) ∧ (s j).Row (Cr.column []))
    (form : ∀ j ≤ top, ∀ f, (∑ i, ‖(A j).derivative i f‖^2) ≤ B * ‖(J (j+1)).value (G.embed f)‖^2)
    (der : ∀ j ≤ top, ∀ i h, ‖(J j).derivative i h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (val : ∀ j ≤ top, ∀ h, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2) :
    XPadDataOrders G Cr K₂ top Zmax ζmax κmax 0 C₁ C₂ r B c where
  Z := Z
  ζ := ζ
  κ := κ
  hZ := hZ
  hζ := hζ
  hκ := hκ
  norming := norming
  J := J
  vel := vel
  U j := (s j).U
  O _ := ball 0 t
  V _ := ball 0 r
  radius := cuts.radius
  χ := χ
  m₂ _ := m
  σ₂ _ := 0
  A₂ := A
  F₀ j := (s j).F₀
  openU j := (s j).openU
  geom j hj := by
    have hU := (steps j hj).2.2.1
    rw [hU]
    exact ⟨isOpen_ball, convex_ball .., ball_subset_ball tr, ball_subset_ball tr,
      fun _ hx => (mem_ball_zero_iff.mp hx).le, cuts.nonneg j, (cuts.inside j hj).le.trans tr,
      closedBall_subset_ball (cuts.inside j hj)⟩
  σ_le _ _ := ⟨le_rfl, le_rfl⟩
  same j hj x hx := by
    ext f h
    exact (steps j hj).2.2.2.2.2.2.1 x hx f h
  smooth j _ := cuts.smooth j
  compact j _ := cuts.compact j
  vanish j _ := cuts.vanish j
  diff j _ := cuts.diff j
  meas j _ := cuts.meas j
  nonneg j _ := cuts.pos j
  supp j hj a ha :=
    (le_of_not_gt (fun h => ha (cuts.vanish j a h))).trans ((cuts.inside j hj).le.trans small)
  nest j _ := cuts.nest j
  cut_der := cuts.derivative
  dom_form := form
  dom_der := der
  dom_val := val
  row j hj := by
    obtain ⟨gate, hv, _, hz, hy, hk, _, row⟩ := steps j hj
    exact root_row_at_gate (s j) (J j) (vel j) gate hv hz hy hk (Cr.column []) row

end ThermalCrystals.Ground.ColumnEngine

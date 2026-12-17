import ThermalCrystals.Ground.TwoHoleTailRootRow
import ThermalCrystals.Ground.TwoHoleTailPhysicalCropRows

/-! Read all inner rows before specializing the graph and its outer tower. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {F P K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F P (Lp K 2 μ) 3)

/-- Forget the unused cutoff fields while the carrier and form are abstract.
The readout and row still use the very same step. -/
private theorem native_rung_readout (J : G.Mask) (w : Lp F 2 μ)
    (r t Z ζ C : ℝ) (act : Phys → P → P → ℂ)
    (raw : ∃ s : ConormalInteriorStep G,
      s.J = J ∧ s.vel.row = radialVelocity 0 ∧ s.U = ball 0 r ∧
      s.O = ball 0 t ∧ s.χ = conormalRadialCut t ∧
      s.Z = Z ∧ s.ζ = ζ ∧ s.κ = C + ζ^2/2 ∧ s.σ = 0 ∧
      (∀ p, 0 ≤ p → p ≤ t/2 → s.χ p = 1) ∧
      (∀ x ∈ s.U, ∀ f h, s.F₀.val x f h = act x (G.spectator f) (G.spectator h)) ∧
      s.Row w) :
    ∃ s : ConormalInteriorStep G, s.PhysicalReadout J (ball 0 r) s.χ Z ζ C act ∧ s.Row w := by
  obtain ⟨s, gate, vel, reg, _, _, z, y, shift, _, _, action, row⟩ := raw
  exact ⟨s, ⟨gate, reg, rfl, vel, z, y, shift, action⟩, row⟩

/-- Apply the native row constructor to a family supported on the smaller ball.
The argument w is fixed before choosing the gate or the cutoff. -/
theorem physical_native_rungs (w : Lp F 2 μ)
    (r Z ζ C : ℝ) (act : Phys → P → P → ℂ) {b : ℝ} (hb : 0 < b)
    {L : Lattice} {n : ℕ}
    (gate : ∀ v : Rep n, FirstDerivatives L v →
      (∀ (π : Equiv.Perm (Fin n)) q, v (q ∘ π) = v q) →
      ∀ a : Phys → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → G.Mask)
    (plateau : Rep n → Prop)
    (raw : ∀ {v : Rep n} (dv : FirstDerivatives L v)
      (pv : ∀ (π : Equiv.Perm (Fin n)) q, v (q ∘ π) = v q) (_keep : plateau v)
      (a : Phys → ℝ) (sa : ContDiff ℝ ∞ a) (ca : HasCompactSupport a)
      (_support : tsupport a ⊆ ball (0 : Phys) (3*b/4)) {t : ℝ} (_ht : 0 < t) (_small : t < r),
      ∃ s : ConormalInteriorStep G,
        s.J = gate v dv pv a sa ca ∧ s.vel.row = radialVelocity 0 ∧ s.U = ball 0 r ∧
        s.O = ball 0 t ∧ s.χ = conormalRadialCut t ∧
        s.Z = Z ∧ s.ζ = ζ ∧ s.κ = C + ζ^2/2 ∧ s.σ = 0 ∧
        (∀ p, 0 ≤ p → p ≤ t/2 → s.χ p = 1) ∧
        (∀ x ∈ s.U, ∀ f h, s.F₀.val x f h = act x (G.spectator f) (G.spectator h)) ∧
        s.Row w)
    (top : ℕ) (g : ℕ → Rep n) (d : ∀ j, FirstDerivatives L (g j))
    (sg : ∀ j (π : Equiv.Perm (Fin n)) q, g j (q ∘ π) = g j q)
    (η : ℕ → Phys → ℝ) (sm : ∀ j, ContDiff ℝ ∞ (η j)) (cp : ∀ j, HasCompactSupport (η j))
    (supp : ∀ j ≤ top, tsupport (η j) ⊆ closedBall (0 : Phys) (b/4))
    (keep : ∀ j ≤ top, plateau (g j)) {t : ℝ} (ht : 0 < t) (small : t < r) :
    ∀ j ≤ top, ∃ s : ConormalInteriorStep G,
      s.PhysicalReadout (gate (g j) (d j) (sg j) (η j) (sm j) (cp j)) (ball 0 r) s.χ Z ζ C act ∧
      s.Row w := by
  have room : closedBall (0 : Phys) (b/4) ⊆ ball 0 (3*b/4) :=
    closedBall_subset_ball (by linarith only [hb])
  intro j hj
  have one := raw (d j) (sg j) (keep j hj) (η j) (sm j) (cp j) ((supp j hj).trans room) ht small
  exact native_rung_readout G (gate (g j) (d j) (sg j) (η j) (sm j) (cp j))
    w r t Z ζ C act one

end ThermalCrystals.Ground.GroundCell

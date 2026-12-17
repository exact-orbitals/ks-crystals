import ThermalCrystals.Ground.TwoHoleTailPhysicalFixedRoot

/-! Apply the fixed crop rule using only an inner readout and support. -/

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

/-- Every admissible inner readout is nested in each fixed outer step.
No selected column or native row witness is needed for this implication. -/
theorem physical_native_nest (O : ℕ → G.Mask) (ψ : ℕ → ℝ → ℝ)
    (b r Z ζ C : ℝ) (act : Phys → P → P → ℂ)
    {L : Lattice} {n : ℕ}
    (gate : ∀ v : Rep n, FirstDerivatives L v →
      (∀ (π : Equiv.Perm (Fin n)) q, v (q ∘ π) = v q) →
      ∀ a : Phys → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → G.Mask)
    (core : Rep n → Prop)
    (build : ∀ (k : ℕ) (o s : ConormalInteriorStep G), o.J = O k → o.χ = ψ k →
      ∀ {v : Rep n} (dv : FirstDerivatives L v)
        (pv : ∀ (π : Equiv.Perm (Fin n)) q, v (q ∘ π) = v q) (_core : core v)
        (a : Phys → ℝ) (sa : ContDiff ℝ ∞ a) (ca : HasCompactSupport a),
        (∀ y, a y ≠ 0 → y ∈ closedBall (0 : Phys) (b/4)) →
        s.J = gate v dv pv a sa ca → s.U ⊆ closedBall (0 : Phys) (r/8) →
        (∀ x ∈ s.U, ∀ f h, s.F₀.val x f h = act x (G.spectator f) (G.spectator h)) →
        o.Nested s)
    (top : ℕ) (g : ℕ → Rep n) (d : ∀ j, FirstDerivatives L (g j))
    (sg : ∀ j (π : Equiv.Perm (Fin n)) q, g j (q ∘ π) = g j q)
    (η : ℕ → Phys → ℝ) (sm : ∀ j, ContDiff ℝ ∞ (η j)) (cp : ∀ j, HasCompactSupport (η j))
    (supp : ∀ j ≤ top, tsupport (η j) ⊆ closedBall (0 : Phys) (b/4))
    (keep : ∀ j ≤ top, core (g j)) :
    ∀ j ≤ top, ∀ k (o s : ConormalInteriorStep G), o.J = O k → o.χ = ψ k →
      s.PhysicalReadout (gate (g j) (d j) (sg j) (η j) (sm j) (cp j))
        (ball 0 (r/8)) s.χ Z ζ C act → o.Nested s := by
  intro j hj k o s mask cut step
  have off : ∀ y, η j y ≠ 0 → y ∈ closedBall (0 : Phys) (b/4) :=
    fun _ hnz => supp j hj (subset_tsupport _ hnz)
  have inside : s.U ⊆ closedBall (0 : Phys) (r/8) := by
    rw [step.region]
    exact ball_subset_closedBall
  exact build k o s mask cut (d j) (sg j) (keep j hj) (η j) (sm j) (cp j)
    off step.mask inside step.action

end ThermalCrystals.Ground.GroundCell

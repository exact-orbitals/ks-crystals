import ThermalCrystals.Ground.PhysicalConormalGroundFinite
import ThermalCrystals.Ground.TwoHoleTailStepCosts

/-! The finite x-family has a cropped root. Inner rows and base payments
survive the entire list of outer crops on their common plateau. -/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

open TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : AngularChartDomain F Q H 3}

private theorem Nested.reverse_value {s t : ConormalInteriorStep G} (h : s.Nested t) (v : H) :
    t.J.value (s.J.value v) = t.J.value v := by
  apply ext_inner_left ℂ
  intro z
  rw [← ContinuousLinearMap.adjoint_inner_left, t.J.selfAdjoint,
    ← ContinuousLinearMap.adjoint_inner_left, s.J.selfAdjoint, h.mask,
    ← ContinuousLinearMap.adjoint_inner_left, t.J.selfAdjoint]

theorem Nested.pays_crop {s t : ConormalInteriorStep G} (h : s.Nested t)
    (u : Lp F 2 μ) (χ : ℝ → ℝ) (supp : ∀ x : Phys, χ ‖x‖ ≠ 0 → x ∈ t.U)
    {X : ℝ} (paid : Pays χ t.J.value (angularTail 0 (G.kinetic.compLp u)) X) :
    Pays χ t.J.value (angularTail 0 (G.kinetic.compLp (s.crop u))) X := by
  have zero (v : Lp H 2 μ) : angularTail 0 v = v := by simp [angularTail]
  rw [zero] at paid ⊢
  intro f B hB h0 hf bound
  apply paid f B hB h0 hf
  filter_upwards [bound, G.kinetic.coeFn_compLp (s.crop u), G.kinetic.coeFn_compLp u,
    s.crop_ae u] with x hx hc hu he
  by_cases hh : χ ‖x‖ = 0
  · simpa only [hh, zero_pow (by decide : 2 ≠ 0), zero_mul] using hx
  · rw [hc, he, h.scalar x (supp x hh), one_smul, s.J.kinetic, h.reverse_value] at hx
    rwa [hu]

/-- Keep the exact fold and the column it paid for. The caller can use
the same family against every gate inside this common plateau. -/
theorem physical_root_crop_transfer (s : ℕ → ConormalInteriorStep G) (t : ConormalInteriorStep G)
    (nested : ∀ i, (s i).Nested t) (indices : List ℕ) (u : Lp F 2 μ) (row : t.Row u)
    (χ : ℝ → ℝ) (supp : ∀ x : Phys, χ ‖x‖ ≠ 0 → x ∈ t.U) {X : ℝ}
    (paid : Pays χ t.J.value (angularTail 0 (G.kinetic.compLp u)) X) :
    let v := indices.foldl (fun w i => (s i).crop w) u
    t.Row v ∧ Pays χ t.J.value (angularTail 0 (G.kinetic.compLp v)) X := by
  induction indices generalizing u with
  | nil => exact ⟨row, paid⟩
  | cons i tail ih =>
    exact ih ((s i).crop u) (row_crop (nested i) u row) ((nested i).pays_crop u χ supp paid)

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

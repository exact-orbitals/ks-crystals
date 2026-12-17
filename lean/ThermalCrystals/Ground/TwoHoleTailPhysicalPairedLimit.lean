import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleLimit

/-! Close the two indices independently. The inner limit keeps the
outer shift fixed. For the outer limit, replace the cut quotient only
inside the output mask, retaining the form and its energy bound. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- Each point of the grid may use its own representative. -/
def PhysicalPaidValue {H Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (A : AngularEnergyFibre H Q 3) (k : ℕ) (a δ : ℝ) (J : H →L[ℂ] H)
    (χ : ℝ → ℝ) (u : Lp H 2 μ) (C : ℝ) : Prop :=
  ∃ f : Phys → Q, (secEnergySet A k a δ u J χ f).Nonempty ∧ secEnergy A k a δ u J χ f ≤ C

/-- The comparison with the actual second quotient is local. Only
the representative s converges globally. Its payments remain available
for transfer to the statement carrier at the same cost. -/
def PhysicalPairedRead {H Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (A : AngularEnergyFibre H Q 3) (k : ℕ) (a δ : ℝ) (J : H →L[ℂ] H)
    (χ : ℝ → ℝ) (raw s : ℕ → Lp H 2 μ) (target : Lp H 2 μ) (C : ℝ) : Prop :=
  WeakTo s target ∧
  (∀ n, ∀ᵐ x ∂μ, χ ‖x‖ • J (raw n x) = χ ‖x‖ • J (s n x)) ∧
  (∃ form : ℕ → Phys → Q, ∀ n, (secEnergySet A k a δ (s n) J χ (form n)).Nonempty ∧
    secEnergy A k a δ (s n) J χ (form n) ≤ 5 * (C + 1)) ∧
  ∃ d : AngularEnergySection A k a δ,
    d.u = target ∧ d.J = J ∧ d.χ = χ ∧ d.energy ≤ 5 * (5 * (C + 1) + 1)

namespace TransverseDomain

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

local notation "H₀" => Lp K 2 μ

theorem physical_paired_limit {E : Q →L[ℂ] H₀} (inj : Function.Injective E)
    (U Z : Lp (graph E) 2 μ) (i j : Fin 3) (step : ℕ → ℝ) (nz : ∀ m, step m ≠ 0)
    (small : ∀ m, |step m| ≤ 1) (lim : Tendsto step atTop (𝓝 0))
    (J W B : H₀ →L[ℂ] H₀) (A L : ℕ → H₀ →L[ℂ] H₀)
    (first : ∀ m u, W (A m u) = W (yQuot i (step m) u))
    (gate : ∀ n u, J (L n u) = J (B (yQuot j (step n) (W u))))
    (χ ψ : ℝ → ℝ) (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1)
    (nest : ∀ r, ψ r * χ r = χ r)
    (localRead : ∀ᵐ x ∂μ, ((chart E inj).kinetic.compLp Z) x =
      ψ ‖x‖ • W ((((chart E inj).dy i).compLp U) x))
    {k : ℕ} {a δ C : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (paid : ∀ m n, PhysicalPaidValue (physicalProjectedFibre E inj) k a δ J χ
      ((L n).compLp ((A m).compLp ((chart E inj).kinetic.compLp U))) C) :
    PhysicalPairedRead (physicalProjectedFibre E inj) k a δ J χ
      (fun n => (L n).compLp (((chart E inj).dy i).compLp U))
      (fun n => B.compLp ((yQuot j (step n)).compLp ((chart E inj).kinetic.compLp Z)))
      (B.compLp (((chart E inj).dy j).compLp Z)) C := by
  let v := ((chart E inj).dy i).compLp U
  have fixed (n : ℕ) : PhysicalPaidValue (physicalProjectedFibre E inj) k a δ J χ
      ((L n).compLp v) (5 * (C + 1)) := by
    let form := fun m => Classical.choose (paid m n)
    exact physical_double_limit inj U i step nz small lim J W B (yQuot j (step n)) (L n) A
      first (gate n) χ meas unit (k := k) ha hδ (form := form)
      (fun m => Classical.choose_spec (paid m n))
  let form := fun n => Classical.choose (fixed n)
  have lifted := physical_second_paid_transport inj Z v J W B χ ψ meas unit nest localRead
    L j step nz small lim gate (k := k) (a := a) (δ := δ) (K₂ := 5 * (C + 1))
    (form := form) (fun n => Classical.choose_spec (fixed n))
  refine ⟨lifted.1, ?_, ⟨form, lifted.2⟩, ?_⟩
  · exact fun n => physical_second_local_identity J W B (L n) (yQuot j (step n)) (gate n)
      χ ψ nest v _ localRead
  · exact physical_projected_infima E inj ha hδ J χ meas unit _ lifted.1 (form := form) lifted.2

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine

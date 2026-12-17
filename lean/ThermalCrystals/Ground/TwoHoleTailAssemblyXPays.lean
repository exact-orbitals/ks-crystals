import ThermalCrystals.Ground.TwoHoleTailAssemblyBaseSucc

/-!
# Payments by per-pad infima: base slots

The mass of the base slot is at most the per-pad infimum when the cutoff stays in the unit ball
(`baseMass_le_secEnergy`), and the base payment of a successor word passes to the per-pad
infima of the shorter word at the next two pads (`pays_secEnergy_successor`).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ}
  {A : AngularEnergyFibre H Q ny}

/-- The base mass is at most the per-pad energy of the base slot. -/
theorem baseMass_le_secEnergy {δ : ℝ} {u : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ} {form : Phys → Q}
    (ne : (secEnergySet A 0 0 δ u J χ form).Nonempty) (hδ : 0 < δ) (supp : ∀ r, χ r ≠ 0 → r ≤ 1) :
    baseMass δ u J χ ≤ secEnergy A 0 0 δ u J χ form := by
  refine le_csInf ne ?_
  rintro _ ⟨D, hu, hJ, hχ, -, rfl⟩
  subst hu hJ hχ
  exact mass_le_energy_of_supp D le_rfl hδ supp

/-- **The successor base payment by per-pad infima.** -/
theorem pays_secEnergy_successor {δ : ℝ} (V : ConormalGenerator) {u u' : Lp H 2 μ} {g : Fin 3 → Lp H 2 μ}
    (hg : HasHilbertWeakGradient u (fun j => g j))
    (succ : ⇑u' =ᵐ[μ] V.ofGradient (fun j => g j))
    {T T₂ : H →L[ℂ] H} {ψ ψ₂ : ℝ → ℝ} {form form₂ : Phys → Q}
    (ne : (secEnergySet A 0 0 δ u T ψ form).Nonempty) (ne₂ : (secEnergySet A 0 0 δ u T₂ ψ₂ form₂).Nonempty)
    (hδ : 0 < δ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => ψ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => ψ ‖x‖))
    (supp : ∀ r, ψ r ≠ 0 → r ≤ 1) (supp₂ : ∀ r, ψ₂ r ≠ 0 → r ≤ 1)
    {c₀ B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (hder : ∀ x j, |fderiv ℝ (fun z : Phys => ψ ‖z‖) x (EuclideanSpace.single j 1)| ≤ c₀ * |ψ₂ ‖x‖|)
    (hval : ∀ h, ‖T h‖^2 ≤ B₂ * ‖T₂ h‖^2) :
    Pays (fun r => ψ r * angularWeight 0 δ r) T (angularTail 0 u')
      (2 * secEnergy A 0 0 δ u T ψ form + 6 * (c₀^2 * B₂) * secEnergy A 0 0 δ u T₂ ψ₂ form₂) := by
  set c := 6 * (c₀^2 * B₂)
  have hc : 0 ≤ c := by positivity
  refine pays_of_forall_pos fun η hη => ?_
  have hη' : 0 < η / (2 + c) := by positivity
  obtain ⟨D, hu, hJ, hχ, -, hlt⟩ := exists_secEnergy_lt ne hη'
  obtain ⟨D₂, hu₂, hJ₂, hχ₂, -, hlt₂⟩ := exists_secEnergy_lt ne₂ hη'
  have P := pays_base_successor V hg succ D D₂ hu hu₂ hJ hJ₂ hχ hχ₂ smooth compact supp hder hval
  refine P.mono ?_
  have m₂ := mass_le_energy_of_supp D₂ le_rfl hδ (hχ₂ ▸ supp₂)
  have x₁ := xEnergy_le_energy D
  have e : 2 * (η / (2 + c)) + c * (η / (2 + c)) = η := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left (m₂.trans hlt₂.le) hc]

end ThermalCrystals.Ground.ColumnEngine

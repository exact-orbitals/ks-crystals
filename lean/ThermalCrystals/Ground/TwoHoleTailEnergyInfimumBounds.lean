module

public import ThermalCrystals.Ground.TwoHoleTailPadEnergy
public import ThermalCrystals.Ground.TwoHoleTailStepCosts

/-! The weighted angular integrals are bounded by the infimum of the energies of the preceding
angular degree, with an additional base mass at the first degree. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.ColumnRegularity

local notation "μ" => (volume : Measure Phys)

section core
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bound is monotone in its controlling constant. -/
theorem WeightedIntegralBound.mono {wide : ℝ → ℝ} {T : H →L[ℂ] H} {v : Lp H 2 μ} {X Y : ℝ}
    (h : WeightedIntegralBound wide T v X) (hXY : X ≤ Y) : WeightedIntegralBound wide T v Y := by
  intro f B hB f0 fm bound
  exact (h f B hB f0 fm bound).trans (mul_le_mul_of_nonneg_left hXY hB)

/-- The bound persists under decreasing limits of its controlling constants. -/
theorem weightedBound_of_forall_pos {wide : ℝ → ℝ} {T : H →L[ℂ] H} {v : Lp H 2 μ} {X : ℝ}
    (h : ∀ η : ℝ, 0 < η → WeightedIntegralBound wide T v (X + η)) : WeightedIntegralBound wide T v X := by
  intro f B hB f0 fm bound
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h (ε / (B + 1)) (by positivity) f B hB f0 fm bound
  have h2 : B * (ε / (B + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith [show B * (X + ε / (B + 1)) = B * X + B * (ε / (B + 1)) by ring]

end core

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ}
  {A : AngularEnergyFibre H Q ny}

omit [TopologicalSpace.SeparableSpace H] in
theorem invEnergy_le_energy {k : ℕ} {a δ : ℝ} (D : AngularEnergySection A k a δ) :
    D.invEnergy ≤ D.energy := by
  have h1 : 0 ≤ D.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ D.formEnergy := integral_nonneg fun _ => sq_nonneg _
  unfold AngularEnergySection.energy; linarith

/-- The energy infimum of the preceding angular degree bounds the weighted integral. -/
theorem weightedBound_secEnergy_previous {k : ℕ} {ε δ : ℝ} {u : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ}
    {form : Phys → Q}
    (ne : (secEnergySet A k (angularExponent k ε) δ u J χ form).Nonempty)
    (hδ : 0 < δ) (hχ : Measurable χ) (pos : ∀ r, 0 ≤ χ r) :
    WeightedIntegralBound (fun r => χ r * angularWeight (angularExponent (k+1) ε) δ r) J (angularTail (k+1) u)
      (secEnergy A k (angularExponent k ε) δ u J χ form) := by
  refine weightedBound_of_forall_pos fun η hη => ?_
  obtain ⟨D, hu, hJ, hχ', -, hlt⟩ := exists_secEnergy_lt ne hη
  subst hu hJ hχ'
  exact (D.weightedBound_previous_inv hδ hχ pos).mono ((invEnergy_le_energy D).trans hlt.le)

/-- The unweighted mass, determined by the column, mask and radial cutoff. -/
def baseMass (δ : ℝ) (u : Lp H 2 μ) (J : H →L[ℂ] H) (χ : ℝ → ℝ) : ℝ :=
  ∫ x, ‖localizedTail 0 u J (fun r => angularWeight 0 δ r * χ r) x‖^2

/-- The base energy infimum and mass bound the first weighted degree. -/
theorem weightedBound_secEnergy_base {ε δ : ℝ} {u : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ}
    {form : Phys → Q}
    (ne : (secEnergySet A 0 0 δ u J χ form).Nonempty)
    (hδ : 0 < δ) (hε : 0 < ε) (he : ε < 1/4) (hχ : Measurable χ) :
    WeightedIntegralBound (fun r => χ r * angularWeight (angularExponent 0 ε) δ r) J (angularTail 0 u)
      (baseMass δ u J χ + secEnergy A 0 0 δ u J χ form) := by
  refine weightedBound_of_forall_pos fun η hη => ?_
  obtain ⟨D, hu, hJ, hχ', -, hlt⟩ := exists_secEnergy_lt ne hη
  subst hu hJ hχ'
  refine (D.weightedBound_base hδ hε he hχ).mono ?_
  have : D.mass = baseMass δ D.u D.J D.χ := rfl
  linarith [invEnergy_le_energy D]

omit [TopologicalSpace.SeparableSpace H] in
/-- The outer mass and radial cutoff derivative of a source column are bounded
by its weighted tail mass under a dominating mask and cutoff. -/
theorem budgetExtra_le_of_weightedBound {k : ℕ} {a δ : ℝ} (D : AngularEnergySection A k a δ)
    {u : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ} (hu : D.u = u) (hJ : D.J = J) (hχ' : D.χ = χ)
    (T : H →L[ℂ] H) {wide : ℝ → ℝ} {K B c X : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hδ : 0 < δ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (hval : ∀ h, ‖J h‖^2 ≤ B * ‖T h‖^2) (cut : ∀ r, 0 ≤ r → (χ r)^2 ≤ K * (wide r)^2)
    (hder : ∀ x j, |angularWeight a δ ‖x‖ * fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1)|
      ≤ c * |wide ‖x‖|)
    (pay : WeightedIntegralBound wide T (angularTail k u) X) :
    energyRemainder k a δ u J χ ≤ (K * B + 3 * (c^2 * B)) * X := by
  subst hu hJ hχ'
  have h1 := D.outerMass_le_of_weightedBound T hK hB hval cut pay 1
  have h2 := transition_le_of_weightedBound D.J T (angularTail k D.u) hδ D.χ smooth hB hval hder pay
  have e : energyRemainder k a δ D.u D.J D.χ = D.outerMass 1 +
      radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ D.χ := rfl
  rw [e]; linarith

omit [TopologicalSpace.SeparableSpace H] in
/-- The sums of the source section-energy infima and the outer mass and cutoff
derivative contributions are bounded using `Xs c` at degree `k` and `Xsl c d`
at lower degrees. -/
theorem exists_uniform_energy_bound {k : ℕ} {a ε δ : ℝ} {G : Type*} (J : H →L[ℂ] H) (χ : ℝ → ℝ)
    (uc : G → Lp H 2 μ) (formP : G → Phys → Q) (formPl : G → Fin k → Phys → Q) (srcs : List G)
    {Kp : ℝ} (Xs : G → ℝ) (Xsl : G → Fin k → ℝ)
    (bud : ∀ c ∈ srcs, energyRemainder k a δ (uc c) J χ ≤ Kp * Xs c)
    (budl : ∀ c ∈ srcs, ∀ d : Fin k, energyRemainder d (angularExponent d ε) δ (uc c) J χ ≤ Kp * Xsl c d) :
    (srcs.map fun c => (secEnergy A k a δ (uc c) J χ (formP c)+energyRemainder k a δ (uc c) J χ)+
        ∑ d : Fin k, (secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d)+
          energyRemainder d (angularExponent d ε) δ (uc c) J χ)).sum ≤
    (srcs.map fun c => (secEnergy A k a δ (uc c) J χ (formP c)+Kp * Xs c)+
        ∑ d : Fin k, (secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d)+Kp * Xsl c d)).sum := by
  refine List.sum_le_sum fun c hc => ?_
  exact add_le_add (add_le_add le_rfl (bud c hc))
    (Finset.sum_le_sum fun d _ => add_le_add le_rfl (budl c hc d))

end ThermalCrystals.Ground.ColumnRegularity

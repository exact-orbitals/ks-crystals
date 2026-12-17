import ThermalCrystals.Ground.TwoHoleTailPadEnergy
import ThermalCrystals.Ground.TwoHoleTailStepCosts

/-!
# Payments by per-pad infima

The paid Lemma E at the weighted slot `k + 1` needs a payment `Pays wide J (E_{k+1} u) X`. Every
section `D` of slot `k` pays with `X = D.invEnergy ≤ D.energy` (`pays_previous_inv`). `Pays` is
monotone in `X` and closed under limits from above, so the per-pad infimum `secEnergy` of slot `k`
pays as well (`pays_secEnergy_previous`). At the first weighted slot the base section pays with
`X = D.mass + D.invEnergy`, and the mass depends only on the column, mask and cutoff
(`baseMass`), so `baseMass + secEnergy` pays (`pays_secEnergy_base`).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

section core
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `Pays` is monotone in the payment. -/
theorem Pays.mono {wide : ℝ → ℝ} {T : H →L[ℂ] H} {v : Lp H 2 μ} {X Y : ℝ}
    (h : Pays wide T v X) (hXY : X ≤ Y) : Pays wide T v Y := by
  intro f B hB f0 fm bound
  exact (h f B hB f0 fm bound).trans (mul_le_mul_of_nonneg_left hXY hB)

/-- `Pays` passes to limits from above. -/
theorem pays_of_forall_pos {wide : ℝ → ℝ} {T : H →L[ℂ] H} {v : Lp H 2 μ} {X : ℝ}
    (h : ∀ η : ℝ, 0 < η → Pays wide T v (X + η)) : Pays wide T v X := by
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

/-- **The previous slot's per-pad energy pays.** -/
theorem pays_secEnergy_previous {k : ℕ} {ε δ : ℝ} {u : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ}
    {form : Phys → Q}
    (ne : (secEnergySet A k (angularExponent k ε) δ u J χ form).Nonempty)
    (hδ : 0 < δ) (hχ : Measurable χ) (pos : ∀ r, 0 ≤ χ r) :
    Pays (fun r => χ r * angularWeight (angularExponent (k+1) ε) δ r) J (angularTail (k+1) u)
      (secEnergy A k (angularExponent k ε) δ u J χ form) := by
  refine pays_of_forall_pos fun η hη => ?_
  obtain ⟨D, hu, hJ, hχ', -, hlt⟩ := exists_secEnergy_lt ne hη
  subst hu hJ hχ'
  exact (D.pays_previous_inv hδ hχ pos).mono ((invEnergy_le_energy D).trans hlt.le)

/-- The mass of the base slot: it depends only on the column, mask and cutoff. -/
def baseMass (δ : ℝ) (u : Lp H 2 μ) (J : H →L[ℂ] H) (χ : ℝ → ℝ) : ℝ :=
  ∫ x, ‖localizedTail 0 u J (fun r => angularWeight 0 δ r * χ r) x‖^2

/-- **The base slot's per-pad energy and mass pay the first weighted slot.** -/
theorem pays_secEnergy_base {ε δ : ℝ} {u : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ}
    {form : Phys → Q}
    (ne : (secEnergySet A 0 0 δ u J χ form).Nonempty)
    (hδ : 0 < δ) (hε : 0 < ε) (he : ε < 1/4) (hχ : Measurable χ) :
    Pays (fun r => χ r * angularWeight (angularExponent 0 ε) δ r) J (angularTail 0 u)
      (baseMass δ u J χ + secEnergy A 0 0 δ u J χ form) := by
  refine pays_of_forall_pos fun η hη => ?_
  obtain ⟨D, hu, hJ, hχ', -, hlt⟩ := exists_secEnergy_lt ne hη
  subst hu hJ hχ'
  refine (D.pays_base hδ hε he hχ).mono ?_
  have : D.mass = baseMass δ D.u D.J D.χ := rfl
  linarith [invEnergy_le_energy D]

omit [TopologicalSpace.SeparableSpace H] in
/-- **Column-only budget terms are paid.** The outer mass and the radial transition of a source
column (`budgetExtra`) are paid like the target, given any one section of that column. -/
theorem budgetExtra_le_of_pays {k : ℕ} {a δ : ℝ} (D : AngularEnergySection A k a δ)
    {u : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ} (hu : D.u = u) (hJ : D.J = J) (hχ' : D.χ = χ)
    (T : H →L[ℂ] H) {wide : ℝ → ℝ} {K B c X : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hδ : 0 < δ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (hval : ∀ h, ‖J h‖^2 ≤ B * ‖T h‖^2) (cut : ∀ r, 0 ≤ r → (χ r)^2 ≤ K * (wide r)^2)
    (hder : ∀ x j, |angularWeight a δ ‖x‖ * fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1)|
      ≤ c * |wide ‖x‖|)
    (pay : Pays wide T (angularTail k u) X) :
    budgetExtra k a δ u J χ ≤ (K * B + 3 * (c^2 * B)) * X := by
  subst hu hJ hχ'
  have h1 := D.outerMass_le_of_pays T hK hB hval cut pay 1
  have h2 := transition_le_of_pays D.J T (angularTail k D.u) hδ D.χ smooth hB hval hder pay
  have e : budgetExtra k a δ D.u D.J D.χ = D.outerMass 1 +
      radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ D.χ := rfl
  rw [e]; linarith

omit [TopologicalSpace.SeparableSpace H] in
/-- **Budgets paid at the next pad.** The column-only budget terms of `inf_word_step`'s bound are
replaced by payments `Xs c` (slot `k`) and `Xsl c d` (lower slots) of the source columns. -/
theorem inf_bound_of_budgets {k : ℕ} {a ε δ : ℝ} {G : Type*} (J : H →L[ℂ] H) (χ : ℝ → ℝ)
    (uc : G → Lp H 2 μ) (formP : G → Phys → Q) (formPl : G → Fin k → Phys → Q) (srcs : List G)
    {Kp : ℝ} (Xs : G → ℝ) (Xsl : G → Fin k → ℝ)
    (bud : ∀ c ∈ srcs, budgetExtra k a δ (uc c) J χ ≤ Kp * Xs c)
    (budl : ∀ c ∈ srcs, ∀ d : Fin k, budgetExtra d (angularExponent d ε) δ (uc c) J χ ≤ Kp * Xsl c d) :
    (srcs.map fun c => (secEnergy A k a δ (uc c) J χ (formP c)+budgetExtra k a δ (uc c) J χ)+
        ∑ d : Fin k, (secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d)+
          budgetExtra d (angularExponent d ε) δ (uc c) J χ)).sum ≤
    (srcs.map fun c => (secEnergy A k a δ (uc c) J χ (formP c)+Kp * Xs c)+
        ∑ d : Fin k, (secEnergy A d (angularExponent d ε) δ (uc c) J χ (formPl c d)+Kp * Xsl c d)).sum := by
  refine List.sum_le_sum fun c hc => ?_
  exact add_le_add (add_le_add le_rfl (bud c hc))
    (Finset.sum_le_sum fun d _ => add_le_add le_rfl (budl c hc d))

end ThermalCrystals.Ground.ColumnEngine

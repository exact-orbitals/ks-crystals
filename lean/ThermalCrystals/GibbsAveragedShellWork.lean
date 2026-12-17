import ThermalCrystals.GibbsAveragedCollar
import ThermalCrystals.GibbsHamiltonianShell

/-! # Squared Hamiltonian work on translated physical count shells -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
open WardShell

def GibbsCell.countShellWork {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (a : Fin 3 → ℝ) (R h₀ : ℝ)
    (z : ℕ → Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys) : ℝ≥0∞ :=
  let A := CountShell.event (N := M.q*l^3) (patch (Λ.supercell l hl) (toCell a) R h₀)
  let h := CountShell.width h₀
  ∑' j, ENNReal.ofReal ((CountShell.scale j)^2) *
    ∫⁻ x in A j, ENNReal.ofReal (B.hamiltonianWork η a R (h j) (z j) x) ∂B.configurationLaw

/-- Every gate is defined from its own translated patch. Anchors may
depend on the translate and need only satisfy the support requirement
on that patch's active shell. The full per-cell field mass pays for
the average squared work with no invariance assumption on the Gibbs law. -/
theorem averaged_gibbs_hamiltonian_work (Λ : Lattice) (η : NeutralSmear) {O : Set Phys}
    (hO : IsCompact O) :
    ∃ C ≥ (0:ℝ), ∃ K : ℕ, ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (a : Fin 3 → ℝ) (R h₀ : ℝ)
      (z : (Fin 3 → Fin l) → ℕ → Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys),
      let S := Λ.supercell l hl
      let b (j : Fin 3 → Fin l) := a + fun i => ((j i : ℕ) : ℝ)/l
      let h := CountShell.width h₀
      let A j := CountShell.event (N := M.q*l^3) (patch S (toCell (b j)) R h₀)
      0 < h₀ →
      (∀ k, ∀ c ∈ labels R (h k), ∀ v ∈ Metric.closedBall (center (h k) c) (4*h k),
        ∀ t ∈ tsupport η.profile, v-t ∈ O) →
      (∀ j k, ∀ x ∈ A j k, ∀ c ∈ labels R (h k), ∀ i, theta S (toCell (b j)) (h k) c (x i).1 ≠ 0 →
        z j k c x i ∈ Metric.closedBall (center (h k) c) (4*h k)) →
      (∀ j, B.countShellWork η (b j) R h₀ (z j) ≠ ⊤) ∧
      (∑ j, (B.countShellWork η (b j) R h₀ (z j)).toReal) / (l:ℝ)^3 ≤
        (32000*h₀^2*smearMass η.profile) * (K:ℝ) *
          ((∫ θ, B.expectedFieldSquare η θ ∂cellMeasure S)/(l:ℝ)^3) + 250*C*h₀^4 := by
  obtain ⟨C,hC,work⟩ := sum_gibbs_hamiltonian_work Λ η
  obtain ⟨K,collar⟩ := averaged_ward_collar_energy Λ hO
  refine ⟨C,hC,K,fun M l hl β B a R h₀ z => ?_⟩
  intro S b h A h₀pos support anchor
  let D (j : Fin 3 → Fin l) := ∫⁻ x, ENNReal.ofReal (fieldEnergy O (fullSmearChart B η x (b j)))
    ∂B.configurationLaw
  let W j := B.countShellWork η (b j) R h₀ (z j)
  let p := 32000*h₀^2*smearMass η.profile
  let d := 250*C*h₀^4
  have hp : 0 ≤ p := mul_nonneg (by positivity) (integral_nonneg fun t => sq_nonneg _)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have finite (j) : D j ≠ ⊤ := by
    dsimp only [D]
    rw [B.collar_expectedFieldSquare η (b j) hO]
    exact ENNReal.ofReal_ne_top
  have hw (j) : W j ≤ ENNReal.ofReal p * D j + ENNReal.ofReal d :=
    work M l hl β B (b j) R h₀ O (z j) hO h₀pos support (anchor j)
  have rhs (j) : ENNReal.ofReal p * D j + ENNReal.ofReal d ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite j), ENNReal.ofReal_ne_top⟩
  refine ⟨fun j => ne_top_of_le_ne_top (rhs j) (hw j), ?_⟩
  have real_bound (j) : (W j).toReal ≤ p*(D j).toReal+d := by
    simpa only [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite j))
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hd]
      using ENNReal.toReal_mono (rhs j) (hw j)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => real_bound j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at sum
  have lpos : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hc : (∑ j, (D j).toReal)/(l:ℝ)^3 ≤
      (K:ℝ)*((∫ θ, B.expectedFieldSquare η θ ∂cellMeasure S)/(l:ℝ)^3) := collar M l hl β B η a
  change (∑ j, (W j).toReal)/(l:ℝ)^3 ≤ _
  calc
    _ ≤ (p*(∑ j, (D j).toReal)+(l:ℝ)^3*d)/(l:ℝ)^3 := by gcongr
    _ = p*((∑ j, (D j).toReal)/(l:ℝ)^3)+d := by field_simp
    _ ≤ _ := by
      change _ ≤ (p*(K:ℝ))*_ + d
      exact (add_le_add_left (mul_le_mul_of_nonneg_left hc hp) d).trans_eq
        (congrArg (fun y => y+d) (mul_assoc p (K:ℝ) _).symm)

end ThermalCrystals.PhysicalBoundary

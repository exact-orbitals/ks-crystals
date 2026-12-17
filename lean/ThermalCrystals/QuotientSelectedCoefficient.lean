import ThermalCrystals.QuotientSelectedOscillation
import ThermalCrystals.QuotientOscillationHolderCoefficient

/-! Uniform Hölder control of the coefficient of the actual quotient equation,
on the same selected ground and the same finite-temperature grid witness. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient QuotientThermal GridMinimizer

/-- No coefficient regularity is assumed. The thermal denominator uses the
continuous representatives of these particular divided orbitals. All constants,
including the contraction, precede the target density, potential and mesh. -/
theorem l2_selected_holder_coefficient_of_continuous (L : Lattice) {β m M K : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ q ∈ Ioo (0:ℝ) 1, ∃ F ≥ (0:ℝ),
    ∃ α > (0:ℝ), α ≤ 1/4 ∧ ∃ C ≥ (0:ℝ), ∃ B ≥ (0:ℝ), ∃ Q ≥ (0:ℝ),
    ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (R : GridFDRep L β 0 v ρ G), 0 < G →
      MemLp v 2 μcell → Continuous ρ → IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      ∃ i₀ g, IsCanonicalGridGround R i₀ g ∧ (∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) ∧
        |(R.E 0).ε i₀| ≤ B ∧ (∀ j, Summable fun n => fd β 0 (energy R j n)^(3/4:ℝ)) ∧
        occupationPower R (3/4) ≤ Q ∧ GridOscillationReduction R g i₀ (1/4) q F ∧
        ∃ χ : (Fin 3 → Fin G) → ℕ → Cell → ℂ,
          (∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n) ∧ (∀ j n, Continuous (χ j n)) ∧
          let S := quotientDensity R χ
          let a := fun x => L.vol*ρ x/S x
          (∀ x, L.vol*m/b ≤ S x ∧ S x ≤ L.vol*M/d) ∧
          a =ᵐ[μcell] (fun x => g x^2) ∧ ∀ x y, |a x-a y| ≤ C*dist x y^α := by
  have hstrict := l2_strict_ground_and_thermal_moments L (M := M) (K := K)
    hβ hm (by norm_num : (3/2:ℝ)<2)
  obtain ⟨d,hd,b,hb,q,hq,F,hF,H⟩ := selected_grid_oscillation L
    (selected_ground_box_of_strict L hβ hstrict)
  obtain ⟨_,_,B,hB,Q,hQ,_,_,HT⟩ := hstrict
  obtain ⟨α,ha,ha4,C,hC,Hc⟩ := thermal_coefficient_of_oscillation_of_continuous L
    (M := M) (K := K) hβ hm hd hb hB hQ (by norm_num : (0:ℝ)<1/4)
    (by norm_num) hq.1.le hq.2 hF
  refine ⟨d,hd,b,hb,q,hq,F,hF,α,ha,ha4,C,hC,B,hB,Q,hQ,?_⟩
  intro v ρ lap G R hG hv hsm hΔ hρ hK
  have hK' : eLpNorm lap (ENNReal.ofReal 2) μcell ≤ ENNReal.ofReal K := by simpa using hK
  obtain ⟨i₀,g,hg,hbox,hred⟩ := H ρ lap hΔ hρ hK' hG v hv R
  obtain ⟨i₁,_,hg₁,_,he₁,hocc,_⟩ := HT ρ lap hΔ hρ hK' hG v hv R
  have he : |(R.E 0).ε i₀| ≤ B := by
    rwa [le_antisymm (hg.2.2.2.2.1 i₁) (hg₁.2.2.2.2.1 i₀)]
  exact ⟨i₀,g,hg,hbox,he,hocc.1,hocc.2,hred,Hc R hG hsm hΔ hρ hK hg hbox he hocc.1 hocc.2 hred⟩

end ThermalCrystals.Interior

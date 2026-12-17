import ThermalCrystals.QuotientEigenTests
import ThermalCrystals.GridOrbitalBounds
import ThermalCrystals.QuotientCovProducts
import ThermalCrystals.QuotientInverse
import ThermalCrystals.Uniqueness.Forms

/-!
# The weak ground-state transform in a Bloch fibre

For a real positive Γ eigenfunction g and a fibre eigenfunction φ, the
potential cancels from the two weak equations. The derived divergence form
has coefficient g², spectral gap ε−ε₀ and the same Bloch connection on the
unknown φ/g and on its test. All cell integrals use probability Haar measure.
-/
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

private theorem grad_congr {f g : Cell → ℂ} (L : Lattice) (κ : Fin 3 → ℝ)
    (hf : MemH1 f) (hg : MemH1 g) (he : f =ᵐ[μcell] g) (i : Fin 3) :
    covGrad L κ hf i = covGrad L κ hg i := by
  apply covGrad_eq_of_coeff
  intro n
  rw [coeff_covGrad, coeff_congr_ae he n]

/-- The fixed-cell weighted eigen-equation after division by the Γ orbital.
Bounded H¹ tests include the periodic smooth tests used for localization. -/
theorem weak_quotient_equation {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    {g : Cell → ℝ} {φ : Cell → ℂ} {ε₀ ε m : ℝ}
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀) (hφ : IsWeakEigen L v κ φ ε)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (hφB : MemLp φ ∞ μcell)
    (hm : 0 < m) (hfloor : ∀ᵐ x ∂μcell, m ≤ g x) :
    let χ := fun x => φ x / (g x : ℂ)
    ∃ hχ : MemH1 χ, ∀ (η : Cell → ℂ) (hη : MemH1 η), MemLp η ∞ μcell →
      (∑ i, ∫ x, ((g x : ℂ)^2) * (conj (covGrad L κ hχ i x) * covGrad L κ hη i x) ∂μcell) =
        (2 * ((ε - ε₀ : ℝ) : ℂ)) * ∫ x, (g x : ℂ)^2 * (conj (χ x) * η x) ∂μcell := by
  let u : Cell → ℂ := fun x => (g x : ℂ)
  let r : Cell → ℂ := fun x => (g x : ℂ)⁻¹
  let χ : Cell → ℂ := fun x => φ x / (g x : ℂ)
  have hu : MemH1 u := hg.1.1
  have hr : MemH1 r := by simpa [r] using memH1_inv_of_floor hu hm hfloor
  have hrB : MemLp r ∞ μcell := memLp_top_inv_of_floor hu hm hfloor
  have hχ : MemH1 χ := by
    simpa only [χ, r, div_eq_mul_inv] using memH1_mul hφ.1.1 hr hφB hrB
  have hχB : MemLp χ ∞ μcell := by
    simpa only [χ,r,div_eq_mul_inv] using hφB.fun_mul (r := ∞) hrB
  have hrec : (fun x => u x * χ x) =ᵐ[μcell] φ := by
    filter_upwards [hfloor] with x hx
    have hn : (g x : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le hx).ne'
    dsimp [u,χ]
    field_simp
  refine ⟨hχ, fun η hη hηB ↦ ?_⟩
  have hE := hφ.1.1
  have hA := memH1_mul hu hη hgB hηB
  have hB := memH1_mul (memH1_conj hE) hη hφB.star hηB
  have he := kinetic_cross_test hφ hg hηB hA hB
  rw [kinForm_eq_covGrad L κ hE hA,kinForm_eq_covGrad L 0 hu hB] at he
  have hv (i : Fin 3) :
      inner2 (covGrad L κ hE i) (covGrad L κ hA i) -
      inner2 (covGrad L 0 hu i) (covGrad L 0 hB i) =
        ∫ x, (g x : ℂ)^2 * (conj (covGrad L κ hχ i x) * covGrad L κ hη i x) ∂μcell := by
    have h₁ := covGrad_mul_add L 0 κ hu hη hgB hηB i
    have h₂ := covGrad_mul_add L (-κ) κ (memH1_conj hE) hη hφB.star hηB i
    have h₃ := covGrad_mul_add L 0 κ hu hχ hgB hχB i
    rw [zero_add] at h₁ h₃
    rw [neg_add_cancel] at h₂
    rw [grad_congr L κ _ hE hrec i] at h₃
    have hreal := covGrad_zero_conj_ae L hu (.of_forall fun x => Complex.conj_ofReal _) i
    unfold inner2
    rw [← integral_sub (Uniqueness.inner2_pair_integrable (Lp.memLp _) (Lp.memLp _))
      (Uniqueness.inner2_pair_integrable (Lp.memLp _) (Lp.memLp _))]
    apply integral_congr_ae
    filter_upwards [h₁,h₂,h₃,covGrad_conj L κ hE i,hreal,hrec] with x h1 h2 h3 hc hrx hfx
    change u x * χ x = φ x at hfx
    simp only [h1,h2,hc,h3,← hfx,map_add,map_mul,hrx,u,Complex.conj_ofReal]
    ring
  have hit : inner2 φ (fun x => u x * η x) =
      ∫ x, (g x : ℂ)^2 * (conj (χ x) * η x) ∂μcell := by
    apply integral_congr_ae
    filter_upwards [hrec] with x hx
    change u x * χ x = φ x at hx
    simp only [← hx,map_mul,u,Complex.conj_ofReal]
    ring
  change (1/2:ℂ) * _ - (1/2:ℂ) * _ = _ * inner2 φ (fun x => u x * η x) at he
  rw [hit] at he
  simp only [← hv, Finset.sum_sub_distrib]
  linear_combination 2 * he

end ThermalCrystals.Quotient

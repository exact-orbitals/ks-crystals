import ThermalCrystals.Ground.PositiveTargetInverse
import ThermalCrystals.Ground.CoolingQuotientBounds
import ThermalCrystals.Ground.FibreQuotientCampanato

/-!
# Quotient gradients from a Hölder ground weight

Once `a = g²` is uniformly Hölder, the
quotient equation `-div(a∇χ) = 2λaχ` has gradient bounds polynomial in the energy. In Lean the
gradient step is the proved interior Campanato estimate (`fibre_campanato_gradient`, the fibre
form of the warm `Interior.canonicalCampanatoGradient`). It gives essential, not only L⁶,
gradient bounds, so no frozen-coefficient L⁶ multiplier step is needed and no
harmonic-analysis input enters.

* `CoolingHolderBounds A n`: beyond some inverse temperature, every exact zero-gauge
  representation of `n` has a positive weak bottom eigenfunction `g` at `κ = 0` with a box
  `d ≤ g² ≤ b`, an L⁶ bound on `∇g`, and a representative of `g²` with one Hölder modulus
  `H dist^α` (`0 < α ≤ 1/4`). All constants are independent of β and of the potential.
* `coolingGroundBounds_of_holder_bounds`: `CoolingHolderBounds A n` implies
  `CoolingGroundBounds A n`.
-/

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.Ground
open ContinuumTarget ForwardRegularity ThermalCrystals.Quotient

local notation "V" => Lp ℝ 2 μcell

/-- Cooling-uniform ground box, ground gradient and Hölder modulus of the ground weight. -/
def CoolingHolderBounds (A : Lattice) (n : Cell → ℝ) : Prop :=
  ∃ β₀ > (0:ℝ), ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ W ≥ (0:ℝ), ∃ α > (0:ℝ), α ≤ 1/4 ∧ ∃ H ≥ (0:ℝ),
    ∀ {β : ℝ}, β₀ ≤ β → ∀ (v : V) (B : BlochFDRep A β 0 v n),
    ∃ (i₀ : ℕ) (g : Cell → ℝ) (hg : MemH1 (fun x => (g x : ℂ))),
      IsWeakEigen A v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i₀) ∧
      (∀ κ ∈ BZ, ∀ i, (B.E 0).ε i₀ ≤ (B.E κ).ε i) ∧ (∀ x, 0 ≤ g x) ∧
      (∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) ∧
      (∀ a, eLpNorm (covGrad A 0 hg a : Cell → ℂ) 6 μcell ≤ ENNReal.ofReal W) ∧
      ∃ w : Cell → ℝ, w =ᵐ[μcell] (fun x => g x^2) ∧ ∀ x y, |w x - w y| ≤ H * dist x y^α

/-- **Quotient gradients from the Hölder ground weight.** -/
theorem coolingGroundBounds_of_holder_bounds (A : Lattice) {n : Cell → ℝ}
    (hh : CoolingHolderBounds A n) : CoolingGroundBounds A n := by
  obtain ⟨β₀,hβ₀,d,hd,b,hb,W,hW,α,hα,hα4,H,hH,Hb⟩ := hh
  obtain ⟨P,hP,k,camp⟩ := fibre_campanato_gradient A hd hb hα hα4 hH
  refine ⟨β₀,hβ₀,d,hd,b,hb,W,hW,P,hP,k,fun {β} hβ v B => ?_⟩
  obtain ⟨i₀,g,hg,heig,hdiam,hpos,hbox,hgrad,w,hw,hhold⟩ := Hb hβ v B
  refine ⟨i₀,g,hg,heig,hdiam,hpos,hbox,hgrad,fun κ hκ i χ hr hχ a => ?_⟩
  let E := B.E κ
  have hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell := by
    refine memLp_top_of_bound hg.1.aestronglyMeasurable (Real.sqrt b) ?_
    filter_upwards [hbox] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (hpos x)]
    exact Real.le_sqrt_of_sq_le hx.2
  obtain ⟨Cv,_,hCv⟩ := eigenbasis_uniform_bound A (Lp.memLp v)
  have hφB : MemLp (E.φ i) ∞ μcell :=
    memLp_top_of_bound (E.memL2 i).aestronglyMeasurable _ (hCv ⟨κ,hκ⟩ E i)
  have hctrl := camp (E.eigen i) hφB (Uniqueness.eigenbasis_integral_norm_sq E i) heig hpos hgB
    (hdiam κ hκ i) hbox hw hhold hr hχ
  have hgap : 0 ≤ (B.E κ).ε i - (B.E 0).ε i₀ := sub_nonneg.mpr (hdiam κ hκ i)
  have h := Interior.cell_gradient_bound_of_physical_balls A κ _
    (QuotientRegularity.energyRadius_bounds A _).1 (hctrl a)
  filter_upwards [h] with x hx
  rwa [abs_of_nonneg hgap] at hx

end ThermalCrystals.Ground

import ThermalCrystals.Ground.ShortOneBand
import ThermalCrystals.Ground.OriginDataLocal
import ThermalCrystals.Ground.TheoremJRowSplitCoupling

/-! Extract the first Taylor order using the contracted physical profiles.
The coupling is positive here. Row six is subtracted in the scalar source. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace ThermalCrystals.Ground
open AxisBootstrap JOrigin

namespace JOrigin
variable {d : ℕ} {ζ L : ℝ}

/-- After order one has been evaluated, the higher modes supply exactly
the second-power lower harmonics and the higher-order remainder. -/
def HigherModes.remainder (H : HigherModes d L) (z : Chart d) : ℂ :=
  -((∑ i : Fin H.n₂, (‖z.1‖ ^ H.q₂ i : ℝ) * H.h₂ i z) + H.f₅ z)

def contracted (b : Fin (2*d+1)) (j : Fin 3)
    (v : Fin (2*(d+1)+1) → ℂ) : ℂ :=
  ∑ a, (theoremJ_gradCoeff d a b j : ℂ) * v a

/-- The two contractions can converge even if no individual harmonic limit
is known. The first-tag test already contains its physical multiplier. -/
theorem one_limit (b : Fin (2*d+1)) (Z : ℝ) (A : TailCoefficients d ζ L)
    (E : Fin 3 → Phys → ℝ) (z : Chart d) (Φ : ℕ → ModeValues)
    (u : Option (Fin 3) → ℕ → Fin (2*(d+1)+1) → ℂ) (p : ℕ → Fin 3 → ℝ)
    (read : ∀ᶠ n in atTop, ∀ j a, Φ n 1 (fun _ => j) (d+1) a =
      u (some j) n a + (p n j : ℂ) * u none n a)
    (pair : ∀ j, Tendsto (fun n => p n j) atTop (𝓝 (E j z.2)))
    (base : ∀ j, Tendsto (fun n => contracted b j (u none n)) atTop
      (𝓝 ((Real.exp (-((Z/((d:ℝ)+2)) * ‖z.1‖)) : ℂ) * (A.ψ j z.2 + A.ρψ j z))))
    (tag : ∀ j, Tendsto (fun n => contracted b j (u (some j) n)) atTop
      (𝓝 ((Real.exp (-((Z/((d:ℝ)+2)) * ‖z.1‖)) : ℂ) * (A.φ j z.2 + A.ρφ j z)))) :
    Tendsto (fun n => oneBand d b ‖z.1‖ (Φ n)) atTop (𝓝 (-A.sixth Z E z)) := by
  let c : ℂ := ((‖z.1‖^2 * (2*(d:ℝ)+3)⁻¹ : ℝ) : ℂ)
  have limit := (tendsto_finsetSum Finset.univ fun j _ =>
    (tag j).add ((Complex.continuous_ofReal.continuousAt.tendsto.comp (pair j)).mul
      (base j))).const_mul c
  let g : ℂ := Real.exp (-((Z/((d:ℝ)+2)) * ‖z.1‖))
  have sign : -A.sixth Z E z = c * ∑ j, (g * (A.φ j z.2 + A.ρφ j z) +
      (E j z.2 : ℂ) * (g * (A.ψ j z.2 + A.ρψ j z))) := by
    unfold TailCoefficients.sixth
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, g, neg_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [sign]
  refine limit.congr' ?_
  filter_upwards [read] with n hn
  unfold oneBand
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, contracted, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hn, theoremJ_coupling_one_eq_gradCoeff]
  simp only [c, Complex.ofReal_mul]
  ring

end JOrigin

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)

/-- The Taylor orders beyond one and the measured Taylor defect. -/
def remainingB (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  positiveModes T.q b ‖z.1‖ (T.q+8)
    (fun t ι e i => if t = 1 then 0 else T.measuredModes green j ξ z t ι e i) +
  T.measuredDefect green s j ξ b z

theorem highB_split (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) :
    T.highB green s j ξ b z =
      oneBand T.q b ‖z.1‖ (T.measuredModes green j ξ z) + T.remainingB green s j ξ b z := by
  unfold highB remainingB
  rw [positive_split, add_assoc]

end CFinalGDRetained
end ThermalCrystals.Ground

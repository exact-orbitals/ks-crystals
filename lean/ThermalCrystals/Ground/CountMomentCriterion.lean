module

public import ThermalCrystals.Ground.GroundColumn
public import ThermalCrystals.CountWindowMoments
public import ThermalCrystals.CountReplacement
public import ThermalCrystals.CountRestrictedTransfer

/-!
# Local count moments of a ground ensemble

In a large supercell, a ball of radius `r` rarely holds `K` electrons unless a larger ball is
overfull. The larger ball is covered by balls of radius `r`, one of which then holds at least `2 K`
electrons. Iteration gives the tail `exp (-c K^(5/4))` and the exponential moment of the count.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Finset Filter
open scoped Classical ENNReal
namespace ThermalCrystals.Ground
open Interacting RadialCountCutoff

variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- In large supercells there is a cutoff for crowded configurations that keeps enough mass, has a
bounded gradient, and satisfies the localization inequality with the energy saved by spreading the
electrons. -/
def GroundCutoffInequalities (M : NeutralMotif Λ) (W c₂ Ak Dk : ℝ) : Prop :=
  ∀ A > (0:ℝ), ∃ C₁ ≥ (0:ℝ), ∀ r > (0:ℝ), ∃ C₂ ≥ (0:ℝ), ∃ L₀ : ℕ,
      ∀ {l : ℕ} {hl : 1 ≤ l}, L₀ ≤ l → ∀ (B : GroundCell M l hl) (z : Phys) (K : ℝ), 4 ≤ K →
        2*((2*W+2)*r+3*r) < greenInjectivityRadius (Λ.supercell l hl) →
        RestrictedTransfer (Λ.supercell l hl) B.configurationLaw z W r K (A*K) 0 c₂ C₁ C₂ Ak Dk

/-- The inequality without entropy implies the one with the entropy term `p log (1 / p)`, which is
nonnegative for `p ≤ 1`. For `p > 1` the cutoff is divided by `p^(1/2)`. -/
private theorem restricted_of_zero {S : Lattice} {N : ℕ} {ν : Measure (SectorConfig N)}
    [IsProbabilityMeasure ν] {z : Phys} {W r K b c₂ C₁ C₂ Ak Dk : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hc₂ : 0 ≤ c₂) (hAk : 0 ≤ Ak) (hDk : 0 ≤ Dk)
    (raw : RestrictedTransfer S ν z W r K b 0 c₂ C₁ C₂ Ak Dk) :
    RestrictedTransfer S ν z W r K b 1 c₂ C₁ C₂ Ak Dk := by
  obtain ⟨f, J, retain, kin, tr⟩ := raw
  let p := ∫ x, (f x)^2 ∂ν
  let T := ∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν
  let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
  let a := (2*W+2)*r+3*r
  let H := {x : SectorConfig N | K ≤ electronCount (torusBall S z r) x ∧
    electronCount (torusBall S z (2*a)) x ≤ b}
  let tail := {x : SectorConfig N | b ≤ electronCount (torusBall S z (2*a)) x}
  let leak := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))
  let d := (K^(1/4:ℝ))^2*(Dk/r^2)*(2*b)+4*Ak*(Dk/ℓ^2)
  let q := 3*(Ak*(Dk/r^2)/b)*ν.real tail
  let loss := C₁*K^2/r^2 + C₂*K^(3/2:ℝ)
  let g := c₂*K^2/r
  have p0 : 0 ≤ p := integral_nonneg fun _ => sq_nonneg _
  have lk0 : 0 ≤ leak := (Real.exp_pos _).le
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  change T ≤ 4*(d*(p+leak)) + q at kin
  change c₂*K^2*(p-leak)/r - p*loss ≤ 0*Real.negMulLog p + T/2 at tr
  have gain : g*(p-leak) - p*loss ≤ T/2 := by
    calc _ = c₂*K^2*(p-leak)/r - p*loss := by dsimp only [g]; ring
         _ ≤ T/2 := by simpa only [zero_mul, zero_add] using tr
  by_cases hp : p ≤ 1
  · refine ⟨f, J, retain, kin, ?_⟩
    change c₂*K^2*(p-leak)/r - p*loss ≤ 1*Real.negMulLog p + T/2
    linarith only [tr, Real.negMulLog_nonneg p0 hp]
  have hp1 : 1 < p := lt_of_not_ge hp
  let u := (Real.sqrt p)⁻¹
  have u2p : u^2*p = 1 := by
    dsimp only [u]
    rw [inv_pow, Real.sq_sqrt p0, inv_mul_cancel₀ (by linarith)]
  have hu2 : u^2 ≤ 1 := by nlinarith only [u2p, hp1, sq_nonneg u]
  let J' : SmoothMultiplier.Derivatives S (u • f) :=
    { d := fun i j => u • J.d i j, dd := fun i j => u • J.dd i j
      first := fun i j x t => (J.first i j x t).const_mul u
      second := fun i j x t => (J.second i j x t).const_mul u }
  have en (v : SmoothMultiplier.Rep N) :
      (∫ x, ((u • v) x)^2 ∂ν) = u^2*(∫ x, (v x)^2 ∂ν) := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  have mass : (∫ x, ((u • f) x)^2 ∂ν) = 1 := (en f).trans u2p
  have cost : (∑ i, ∑ j, ∫ x, (J'.d i j x)^2 ∂ν) = u^2*T := by
    dsimp only [J', T]
    simp_rw [en, ← Finset.mul_sum]
  refine ⟨u • f, J', ?_, ?_, ?_⟩
  · change (3/4)*ν.real H ≤ (∫ x, ((u • f) x)^2 ∂ν) + leak
    rw [mass]
    linarith only [measureReal_le_one (μ := ν) (s := H), lk0]
  · change _ ≤ 4*(d*((∫ x, ((u • f) x)^2 ∂ν) + leak)) + q
    rw [mass, cost]
    have h1 := mul_le_mul_of_nonneg_left kin (sq_nonneg u)
    have h2 := mul_le_mul_of_nonneg_right hu2 (mul_nonneg hd lk0)
    have h3 := mul_le_mul_of_nonneg_right hu2 hq
    nlinarith only [h1, h2, h3, congrArg (fun v => d*v) u2p]
  · change c₂*K^2*((∫ x, ((u • f) x)^2 ∂ν)-leak)/r -
        (∫ x, ((u • f) x)^2 ∂ν)*loss ≤ 1*Real.negMulLog _ + _
    rw [mass, cost, Real.negMulLog_one]
    have h1 := mul_le_mul_of_nonneg_left gain (sq_nonneg u)
    have h2 := mul_le_mul_of_nonneg_right hu2 (mul_nonneg hg lk0)
    have h3 := congrArg (fun v => g*v) u2p
    have h4 := congrArg (fun v => loss*v) u2p
    rw [show c₂*K^2*(1-leak)/r = g*(1-leak) by dsimp only [g]; ring]
    nlinarith only [h1, h2, h3, h4]

/-- The localization inequality for crowded configurations gives a uniform exponential moment of the
counts. -/
theorem groundCountExpMoment_of_restricted {W c₂ Ak Dk : ℝ} (hW : 0 < W) (hc₂ : 0 < c₂)
    (hAk : 0 ≤ Ak) (hDk : 0 ≤ Dk) (law : GroundCutoffInequalities M W c₂ Ak Dk) :
    CountExpMoment (groundStates M) := by
  suffices upper : UpperTransition
      (fun l hl (state : GroundCell M l hl) => state.configurationLaw) W by
    obtain ⟨r, hr, c, hc, D, hD, bound⟩ := count_exp_moment_of_upper _ hW upper
    refine countExpMoment_of_radius hr hc hD ?_
    rintro l hl _ ⟨E, rfl⟩
    exact bound E
  intro A hA
  obtain ⟨C₁, hC₁, trans⟩ := law A hA
  obtain ⟨r₀, hr₀, absorb⟩ := upper_transition_of_restricted hc₂ hA hC₁ (τ := 1) one_pos hAk hDk
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  have rpos := hr₀.trans_le hr
  obtain ⟨C₂, hC₂, L₀, trR⟩ := trans r rpos
  obtain ⟨Cu, hCu, Bu, hBu, cu, hcu, K₁, _, main⟩ := absorb r hr C₂ hC₂
  obtain ⟨Bc, hBc, all⟩ := capped_count_of_large (W := W) (A := A) (L₀ := L₀)
    (fun l hl (state : GroundCell M l hl) => state.configurationLaw)
    hCu hBu hcu (by
      intro l hl Γ z K big hKK hK fit
      exact main _ Γ.configurationLaw z K hKK (restricted_of_zero rpos (by positivity) hc₂.le hAk hDk
        (trR big Γ z K hK fit)))
  exact ⟨Cu, hCu, Bc, hBc, cu, hcu, all⟩

end ThermalCrystals.Ground

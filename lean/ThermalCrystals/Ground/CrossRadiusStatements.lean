import ThermalCrystals.Ground.SlotHarmonicAssembly
import ThermalCrystals.Ground.ContactDegree
import ThermalCrystals.Ground.SphericalHarmonicComplete
import ThermalCrystals.Ground.OneHoleMask
import ThermalCrystals.Ground.DensityCeiling
import ThermalCrystals.Ground.GroundLocalBudgetCount

/-!
# Statements for S1c.2: cross-radius estimates and mask selection

The angular tests are `η(|ξ|)Y_a(ξ)`, where `Y_a` is the restriction of the
solid harmonic `sphHarm m a` to the unit sphere. All item statements share
`CrossRadiusPremises`. The chart scale is called `ρ`; harmonic indices are
called `a`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

variable {Λ : Lattice}

/-- The spherical harmonic `Y_a`, extended by radial constancy away from zero. -/
def crossRadiusY (m : ℕ) (a : Fin (2 * m + 1)) (x : Phys) : ℝ :=
  sphHarm m a (‖x‖⁻¹ • x)

/-- The compactly supported angular test `ψ_a(ξ) = η(|ξ|)Y_a(ξ)`. -/
def crossRadiusTest (m : ℕ) (η : ℝ → ℝ) (a : Fin (2 * m + 1)) (x : Phys) : ℂ :=
  ((η ‖x‖ * crossRadiusY m a x : ℝ) : ℂ)

/-- `U_{j,a}(r) = r⁻ᵐ ∫ ψ_a(ξ)F_j(rξ)dξ` in the member column space. -/
def GroundSequence.crossRadiusMoment {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (m : ℕ) (η : ℝ → ℝ) (j : ℕ) (a : Fin (2 * m + 1)) (r : ℝ) :
    ColumnSpace (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j)) :=
  (((r ^ m)⁻¹ : ℝ) : ℂ) •
    ∫ x, crossRadiusTest m η a x • (G.ensemble j).chartColumn c (r • x)

/-- The annular moment placed in slot `j` of the common column Hilbert space. -/
def GroundSequence.crossRadiusU {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (m : ℕ) (η : ℝ → ℝ) (j : ℕ) (a : Fin (2 * m + 1)) (r : ℝ) : G.ColumnHilbert :=
  lp.single 2 j (G.crossRadiusMoment c m η j a r)

/-- The finite-volume normalized mass `A_j(r) = M_j(r)/r^(3+2m)`. -/
def GroundSequence.crossRadiusA {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (m : ℕ) (j : ℕ) (r : ℝ) : ℝ :=
  G.mass c j r / r ^ (3 + 2 * m)

/-- The normalized mass of the limit density. -/
def crossRadiusLimitA (Λ : Lattice) (n : Cell → ℝ) (c : Phys) (m : ℕ) (r : ℝ) : ℝ :=
  densityGaussMass Λ n c r / r ^ (3 + 2 * m)

/-- `H_j(r) = Σ_a ‖U_{j,a}(r)‖²`. -/
def GroundSequence.crossRadiusH {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (m : ℕ) (η : ℝ → ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  ∑ a : Fin (2 * m + 1), ‖G.crossRadiusU c m η j a r‖ ^ 2

/-- The summed masked degree-`m` Gram norm
`‖b_δ U_j(r)‖² = Σ_a ‖b_δ U_{j,a}(r)‖²`. -/
def GroundSequence.crossRadiusMaskedH {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (m : ℕ) (η : ℝ → ℝ) (j : ℕ) (δ r : ℝ) : ℝ :=
  ∑ a : Fin (2 * m + 1),
    ‖oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
      (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
      (G.crossRadiusMoment c m η j a r)‖ ^ 2

/-- The radial normalization `I = ∫₀∞ t^(m+2)η(t)dt`. -/
def crossRadiusI (m : ℕ) (η : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (m + 2) * η t

/-- `γ_m = ∫₀∞ exp(-t²/2)t^(2m+2)dt`. -/
def crossRadiusGamma (m : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) * t ^ (2 * m + 2)

/-- The constant in Consequence (T-ii), `h_m = I²/γ_m`. -/
def crossRadiusTangentConstant (m : ℕ) (η : ℝ → ℝ) : ℝ :=
  crossRadiusI m η ^ 2 / crossRadiusGamma m

/-- The shifted-stress energy `e_j(t)`. -/
def GroundSequence.crossRadiusEnergy {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (ρ K : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  t ^ 2 / G.mass c j t *
    ∫ x in ball (0 : Phys) t, (G.ensemble j).shiftedStress c ρ K (c + x)

/-- The radial profile conditions shared with the tangent producer. -/
structure CrossRadiusProfile (m : ℕ) (η : ℝ → ℝ) (r₁ r₂ : ℝ) : Prop where
  /-- The profile is smooth, not analytic. -/
  smooth : ContDiff ℝ ∞ η
  /-- Its closed support lies in the annulus `[r₁,r₂]`. -/
  support : tsupport η ⊆ Icc r₁ r₂
  /-- The inner support radius is positive. -/
  inner_pos : 0 < r₁
  /-- The outer support radius is at most one, matching the energy ball. -/
  outer_le_one : r₂ ≤ 1
  /-- The profile is nonnegative. -/
  nonneg : ∀ t, 0 ≤ η t
  /-- The radial normalization is nonzero, hence `h_m > 0`. -/
  normalization_ne : crossRadiusI m η ≠ 0

/-- A profile at one degree is a profile at every degree. The radial
normalization remains positive because its support on `(0,∞)` is independent
of the degree. -/
theorem CrossRadiusProfile.change_degree {m₀ : ℕ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (h : CrossRadiusProfile m₀ η r₁ r₂) (m : ℕ) : CrossRadiusProfile m η r₁ r₂ := by
  have hc : HasCompactSupport η := by
    refine HasCompactSupport.intro (isCompact_Icc (a := r₁) (b := r₂)) fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun hmem => hx (h.support hmem)
  have hex : ∃ t, 0 < η t := by
    by_contra hn
    push Not at hn
    have hz : η = 0 := funext fun t => le_antisymm (hn t) (h.nonneg t)
    apply h.normalization_ne
    simp [crossRadiusI, hz]
  obtain ⟨t, ht⟩ := hex
  have htsupp : t ∈ tsupport η := subset_tsupport _ ht.ne'
  have ht0 : 0 < t := h.inner_pos.trans_le (h.support htsupp).1
  have hpos : 0 < crossRadiusI m η := by
    have hcont : Continuous (fun t : ℝ => t ^ (m + 2) * η t) :=
      (continuous_id.pow _).mul h.smooth.continuous
    have hint : IntegrableOn (fun t : ℝ => t ^ (m + 2) * η t) (Ioi 0) :=
      (hcont.integrable_of_hasCompactSupport hc.mul_left).integrableOn
    have hset : Function.support (fun t : ℝ => t ^ (m + 2) * η t) ∩ Ioi (0 : ℝ) =
        Function.support η ∩ Ioi 0 := by
      ext x
      simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]
      by_cases hx : 0 < x
      · constructor
        · rintro ⟨hf, hx'⟩
          exact ⟨fun hη => hf (by simp [hη]), hx'⟩
        · rintro ⟨hη, hx'⟩
          exact ⟨mul_ne_zero (pow_ne_zero _ hx.ne') hη, hx'⟩
      · simp [hx]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ => t ^ (m + 2) * η t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (pow_pos hx _).le (h.nonneg x)
    rw [crossRadiusI, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint, hset]
    exact (h.smooth.continuous.isOpen_support.inter isOpen_Ioi).measure_pos volume
      ⟨t, Function.mem_support.2 ht.ne', ht0⟩
  exact ⟨h.smooth, h.support, h.inner_pos, h.outer_le_one, h.nonneg, hpos.ne'⟩

/-- The nonnegative constant supplied by Proposition N (`nuclear_form_lower`). -/
def crossRadiusPropNConstant : ℝ := Classical.choose nuclear_form_lower

/-- The common theorem premises for every S1c.2 item. -/
structure CrossRadiusPremises {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) : Prop where
  /-- The standing exponential count-moment premise. -/
  countMoment : GroundCountExpMoment M
  /-- The standing uniform density H² premise. -/
  uniformH2 : GroundUniformH2 M
  /-- The standing uniform tag-kinetic premise. -/
  uniformTagKinetic : GroundUniformTagKinetic M
  /-- The chart separation scale is positive. -/
  separation_pos : 0 < ρ
  /-- The centre is chart-separated at scale `ρ`. -/
  separated : ChartSeparated M c ρ
  /-- The sequence is anchored at scale `ρ / 96`. -/
  anchored : G.Anchored c (ρ / 96)
  /-- The finite-volume densities converge uniformly to `n`. -/
  density_limit : TendstoUniformly G.density n atTop
  /-- The profile has a compact positive annular support in the unit ball. -/
  profile : ∃ r₁ r₂ : ℝ, CrossRadiusProfile m η r₁ r₂
  /-- The count coefficient is at least the Proposition N threshold. -/
  count_threshold : K ≥ crossRadiusPropNConstant / ρ ^ 2

/-- **Named hypothesis (T-ii), subsequence-free.** Both fixed-radius
`limsup` and `liminf` Gram ratios have the tangent limit `h_m`, and the limit
frequency has the integer degree `m`. -/
structure TangentTraceLimit {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ) (c : Phys)
    (m : ℕ) (η : ℝ → ℝ) : Prop where
  /-- At every fixed positive radius the Gram sequence is bounded above and below. -/
  fixedRadius_bounded : ∀ r, 0 < r →
    IsBoundedUnder (· ≤ ·) atTop (fun j => G.crossRadiusH c m η j r) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun j => G.crossRadiusH c m η j r)
  /-- The fixed-radius `limsup` Gram ratio tends to `h_m`. -/
  limsup_ratio : Tendsto
    (fun r => limsup (fun j => G.crossRadiusH c m η j r) atTop / crossRadiusLimitA Λ n c m r)
    (𝓝[>] 0) (𝓝 (crossRadiusTangentConstant m η))
  /-- The fixed-radius `liminf` Gram ratio tends to the same `h_m`. -/
  liminf_ratio : Tendsto
    (fun r => liminf (fun j => G.crossRadiusH c m η j r) atTop / crossRadiusLimitA Λ n c m r)
    (𝓝[>] 0) (𝓝 (crossRadiusTangentConstant m η))
  /-- The tangent degree is the frequency degree: `ℓ = m`. -/
  frequency_degree : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 (m : ℝ))

/-- Intended theorem headers: (a) and (9) use only `CrossRadiusPremises`;
(b) and (c-above) additionally use the degree limit `ℓ = m`; (c-below) and
(d) additionally use `TangentTraceLimit`.

**S1c.2 (a), finite-volume cross-radius derivative bound.** -/
def crossRadiusDerivative_statement {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) : Prop :=
  CrossRadiusPremises G n c ρ K m η →
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ j in atTop,
      ∀ (b d : Fin (2 * m + 1)) (r s : ℝ),
        0 < r → r ≤ s → s ≤ r₀ → ∀ D : G.ColumnHilbert,
          HasDerivAt (fun t => G.crossRadiusU c m η j b t) D r →
            ‖inner ℂ (G.crossRadiusU c m η j d s) (r • D)‖ ≤
              C * Real.sqrt (G.crossRadiusA c m j r * G.crossRadiusA c m j s) *
                (Real.sqrt (r / s) *
                  Real.sqrt (G.crossRadiusEnergy c ρ K j r * G.crossRadiusEnergy c ρ K j s) + r)

/-- **S1c.2 (b), integrated bounded-limsup form.** The mass bound is for
the limit `A`; every error is measured on radii below `r₀`. -/
def crossRadiusIntegrated_statement {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) : Prop :=
  CrossRadiusPremises G n c ρ K m η →
    Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 (m : ℝ)) →
    ∃ C ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ ε : ℝ → ℝ, ∃ r₀ > (0 : ℝ),
      Tendsto ε (𝓝[>] 0) (𝓝 0) ∧ (∀ s, 0 ≤ ε s) ∧
      (∀ t : ℝ, 0 < t → t ≤ r₀ → crossRadiusLimitA Λ n c m t ≤ B) ∧
      (∀ r s : ℝ, 0 < r → r < s → s ≤ r₀ →
        (∀ᶠ j in atTop, IntegrableOn (fun t => G.crossRadiusEnergy c ρ K j t / t) (Icc r s)) ∧
        IsBoundedUnder (· ≤ ·) atTop
          (fun j => ∫ t in Icc r s, G.crossRadiusEnergy c ρ K j t / t) ∧
        limsup (fun j => ∫ t in Icc r s, G.crossRadiusEnergy c ρ K j t / t) atTop ≤
          C * max (frequency (densityGaussMass Λ n c) s -
            frequency (densityGaussMass Λ n c) r) 0 + C * Real.sqrt s) ∧
      (∀ r s : ℝ, 0 < r → r < s → s ≤ r₀ → ∀ a : Fin (2 * m + 1),
        IsBoundedUnder (· ≤ ·) atTop
          (fun j => ‖G.crossRadiusU c m η j a r - G.crossRadiusU c m η j a s‖ ^ 2) ∧
        limsup (fun j => ‖G.crossRadiusU c m η j a r - G.crossRadiusU c m η j a s‖ ^ 2)
          atTop ≤ B * crossRadiusLimitA Λ n c m s * ε s) ∧
      (∀ r s : ℝ, 0 < r → r < s → s ≤ r₀ →
        IsBoundedUnder (· ≤ ·) atTop
          (fun j => |G.crossRadiusH c m η j s - G.crossRadiusH c m η j r|) ∧
        limsup (fun j => |G.crossRadiusH c m η j s - G.crossRadiusH c m η j r|)
          atTop ≤ B * crossRadiusLimitA Λ n c m s * ε s)

/-- **S1c.2 (c), upper comparison for the limit normalized mass.** -/
def crossRadiusABove_statement {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) : Prop :=
  CrossRadiusPremises G n c ρ K m η →
    Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 (m : ℝ)) →
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r s : ℝ,
      0 < r → r ≤ s → s ≤ r₀ →
        crossRadiusLimitA Λ n c m r ≤ C * crossRadiusLimitA Λ n c m s

/-- **S1c.2 (c), positive bounded limit of `A`.** -/
def crossRadiusALimit_statement {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) : Prop :=
  CrossRadiusPremises G n c ρ K m η → TangentTraceLimit G n c m η →
    ∃ A₀ > (0 : ℝ), ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
      (∀ᶠ r in 𝓝[>] 0, lo ≤ crossRadiusLimitA Λ n c m r ∧
        crossRadiusLimitA Λ n c m r ≤ hi) ∧
      Tendsto (crossRadiusLimitA Λ n c m) (𝓝[>] 0) (𝓝 A₀)

/-- **EXTRACTION (9).** The mask loss is squared and its limsup is bounded above. -/
def crossRadiusExtraction9_statement {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) : Prop :=
  CrossRadiusPremises G n c ρ K m η →
    ∃ r₀ > (0 : ℝ), ∀ s : ℝ, 0 < s → s ≤ r₀ →
      ∃ C ≥ (0 : ℝ), ∀ (a : Fin (2 * m + 1)) (δ : ℝ), 0 < δ →
      IsBoundedUnder (· ≤ ·) atTop (fun j =>
        ‖G.crossRadiusMoment c m η j a s -
          oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
            (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
            (G.crossRadiusMoment c m η j a s)‖ ^ 2) ∧
      limsup (fun j =>
        ‖G.crossRadiusMoment c m η j a s -
          oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
            (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (δ / (G.size j : ℝ))
            (G.crossRadiusMoment c m η j a s)‖ ^ 2) atTop ≤ C * δ ^ (3 / 2 : ℝ)

/-- **S1c.2 (d), summed mask selection.** Every sufficiently small mask
controls the full degree-`m` vector, in both liminf and eventual form. -/
def crossRadiusMaskSelection_statement {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) : Prop :=
  CrossRadiusPremises G n c ρ K m η → TangentTraceLimit G n c m η →
    ∃ (s a₀ : ℝ), 0 < s ∧ 0 < a₀ ∧
      ∃ δ₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        (∀ r : ℝ, 0 < r → r ≤ s →
          a₀ ^ 2 ≤ liminf (fun j => G.crossRadiusMaskedH c m η j δ r) atTop) ∧
        (∀ r : ℝ, 0 < r → r ≤ s → ∀ᶠ j in atTop,
          a₀ ^ 2 / 2 ≤ G.crossRadiusMaskedH c m η j δ r)

end ThermalCrystals.Ground

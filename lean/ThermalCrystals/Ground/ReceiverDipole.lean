import ThermalCrystals.Ground.NuclearFormBound
import ThermalCrystals.Ground.TagDipole
import ThermalCrystals.Ground.TagForce
import ThermalCrystals.Ground.PairExchange

/-!
# The receiver inequality (Prop R) and its pole form (R′)

Throughout `S = Λ.supercell l hl`,
`n = spectators M l`, `G = E.cell.green` (the raw Green kernel, an a.e. class), `c` is a chart
centre with `ChartSeparated M c a`, `y` the physical tag point with `‖y - c‖ < a/24`,
`x = y - c`, `z = greenProjection S y`, `Z = centreCharge M c`, `U = radialCoreBall S c (2a)`.

* `receiver_dipole_lower` (Prop R and (R′)): with a constant `C` fixed before the lattice and the
  scale, for almost every `y`, every centre `c` and every `v` in the form domain at `z` whose
  absolute force form is finite, the dipole pair integrand
  `dipolePairWeight S (a/4) x z q ‖v p‖²` is integrable and
  `dipolePairForm - C (1 + a)/a² countForm U v ≤ E.spectatorForm z v + E.forceForm z x v`; the
  same for the tagged column, `𝒫(x) - C (1 + a)/a² C(y) ≤ S(z) + x·g(z)`.
* `GroundCell.receiverDipole_form_le`: the core, for one tag point, one centre and one vector,
  with the (FB) constant `K₀` of the receivers as a hypothesis.
* Kernel facts: `receiverDipole_kernel_abs_le` (the kernel `𝓀 = K_η + D_η(x, ·)` is the pole
  `dipolePole ρ₁ x` up to `1/ρ₁ + ‖x‖/ρ₁²` inside the ball of radius `ρ₂`, and vanishes outside),
  `receiverDipole_ownPole_nonpos` (`K_η(x) + D_η(x, x) ≤ 0` for `‖x‖ ≤ ρ₁`: the own pole cancels).

Route. Fix a smooth annular smear `η` on `[a/4, 3a/4]`. The weight is the signed
smear `p_x = smearPacket η x = η (1 + 3 x·t/‖t‖²)`: it is at least `η/2 ≥ 0` (`smearPacket_ge`,
`6‖x‖ ≤ a/4`) and has mass one (the dipole part is odd). Average the form-domain (FB) over the
receivers `y + t` against `p_x`: the receivers lie in `[5a/24, 19a/24]` about `c`. The receiver
averaging lemma (`GroundCell.integral_receiverAverage_spectatorForm`) leaves the averaged tag
potential pointwise in the spectators. By Fubini the `p_x`-average splits into the `η`-average,
rewritten by (S1) (`tagged_smear`), and the dipole average, rewritten by (S2) (`tagged_dipole`).
With `Φ_w = tagPotential M l hl G w` and `m = pointShortMass η`, almost everywhere in the
spectators

  `∫ p_x(t) Φ_{y+t} dt = Φ_z + F(z)·x - Σ_k 𝓀(z - y_k) + Z (K_η(x) + D_η(x, x)) - m/|S|`.

The own term is `≤ 0` (`receiverDipole_ownPole_nonpos`), the background term is `≤ 0`. The periodized kernel `𝓀` differs from the
periodized pole by at most `(1/ρ₁ + ‖x‖/ρ₁²) ≤ 5/a` times the periodized indicator of the ball of
radius `ρ₂ = 3a/4`, which is at most the indicator of `U` at the spectator because
`ρ₂ ≤ greenInjectivityRadius S` (from `2a < greenInjectivityRadius S`, the first conjunct of
(FB)) and `‖y - c‖ + ρ₂ ≤ 2a`. Hence `|𝒫-weight - Σ_k 𝓀| ≤ (5/a) N_U ≤ (5/a)(1 + N_U)²`.
Integrability of the pole integrand: `Σ_k 𝓀 ‖v‖²` is almost everywhere a combination of
integrable terms of the averaged identity, and the pole weight differs from it by a bounded
multiple of the count integrand. The constant is `C = max D 5` with `D` the (FB) constant:
`D/a² + 5/a ≤ C (1 + a)/a²`.

Column version: the tagged column is in the form domain at every receiver, its spectator form is
the stress and its absolute force form is finite, for almost every tag point
(`GroundCell.column_mem_formDomain_receiver`, `GroundCell.spectatorForm_column`,
`GroundCell.ae_forceBound_lt_top`).

The exceptional set of tag points (nuclei; the null set where the raw kernel differs from the
canonical one at tag minus a nucleus; the (FB) receivers; the tag points where the tagged column
misses the form domain, the stress identity or the force bound) depends on the ensemble only.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator

open private greenPeriodize_ball from ThermalCrystals.Ground.PairHardy
open private greenProjection_add_latticeVector from ThermalCrystals.Ground.GreenRepSmear

variable {Λ : Lattice}

/-! ## Euclidean facts about an annular smear -/

section Kernel

variable {η : Phys → ℝ} {ρ₁ ρ₂ : ℝ}

/-- Inverse moments of an annular smear: `η/‖·‖ᵏ` is integrable and
`0 ≤ ∫ η(z)/‖z‖ᵏ dz ≤ 1/ρ₁ᵏ`. -/
theorem receiverDipole_invMoment (h : AnnularSmear η ρ₁ ρ₂) (k : ℕ) :
    Integrable (fun z => η z / ‖z‖ ^ k) ∧ 0 ≤ ∫ z, η z / ‖z‖ ^ k ∧
      ∫ z, η z / ‖z‖ ^ k ≤ 1 / ρ₁ ^ k := by
  have hnn : ∀ z, 0 ≤ η z / ‖z‖ ^ k := fun z => div_nonneg (h.nonneg z) (by positivity)
  have hle : ∀ z, η z / ‖z‖ ^ k ≤ η z / ρ₁ ^ k := fun z => by
    by_cases hz : η z = 0
    · rw [hz, zero_div, zero_div]
    · exact div_le_div_of_nonneg_left (h.nonneg z) (pow_pos h.pos k)
        (pow_le_pow_left₀ h.pos.le (h.support z hz).1 k)
  have hint : Integrable (fun z => η z / ‖z‖ ^ k) :=
    (h.integrable.div_const (ρ₁ ^ k)).mono'
      (h.meas.div (measurable_norm.pow_const k)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]; exact hle z)
  refine ⟨hint, integral_nonneg hnn, ?_⟩
  calc ∫ z, η z / ‖z‖ ^ k ≤ ∫ z, η z / ρ₁ ^ k :=
        integral_mono hint (h.integrable.div_const _) hle
    _ = 1 / ρ₁ ^ k := by rw [integral_div, h.mass]

/-- The inverse moment `c_η = ∫ η(z)/‖z‖ dz` of an annular smear: `η/‖·‖` is integrable and
`0 ≤ c_η ≤ 1/ρ₁`. -/
theorem receiverDipole_smearInvMoment (h : AnnularSmear η ρ₁ ρ₂) :
    Integrable (fun z => η z / ‖z‖) ∧ 0 ≤ smearInvMoment η ∧ smearInvMoment η ≤ 1 / ρ₁ := by
  have h1 := receiverDipole_invMoment h 1
  simp only [pow_one] at h1
  exact h1

/-- The smear kernel of an annular smear is radial. -/
theorem receiverDipole_smearKernel_radial (h : AnnularSmear η ρ₁ ρ₂) (u w : Phys)
    (huw : ‖u‖ = ‖w‖) : smearKernel η u = smearKernel η w := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero, eq_comm, norm_eq_zero] at huw
    rw [huw]
  · have hw : w ≠ 0 := by
      rw [← norm_pos_iff, ← huw]
      exact norm_pos_iff.mpr hu
    rw [smearKernel, smearKernel, smear_potential_eq h hu, smear_potential_eq h hw, huw]

/-- **The own pole cancels.** For `‖x‖ ≤ ρ₁`,
`K_η(x) + D_η(x, x) = -c_η + c₃ ‖x‖² ≤ 0` (and `-c_η ≤ 0` at `x = 0`). -/
theorem receiverDipole_ownPole_nonpos (h : AnnularSmear η ρ₁ ρ₂) {x : Phys} (hx : ‖x‖ ≤ ρ₁) :
    smearKernel η x + smearDipole η x x ≤ 0 := by
  obtain ⟨h1i, -, -⟩ := receiverDipole_smearInvMoment h
  rcases eq_or_ne x 0 with rfl | hx0
  · have hD : smearDipole η 0 0 = 0 := by simp [smearDipole]
    have hK : smearKernel η 0 ≤ 0 := by
      unfold smearKernel
      rw [norm_zero, div_zero, zero_sub, neg_nonpos]
      exact integral_nonneg fun z => div_nonneg (h.nonneg z) (norm_nonneg _)
    rw [hD, add_zero]
    exact hK
  · obtain ⟨h3i, -, -⟩ := receiverDipole_invMoment h 3
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hcmp : smearInvCubeMoment η * ‖x‖ ^ 2 ≤ smearInvMoment η := by
      unfold smearInvCubeMoment smearInvMoment
      rw [← integral_mul_const]
      refine integral_mono (h3i.mul_const _) h1i fun z => ?_
      by_cases hz : η z = 0
      · simp [hz]
      · have hz1 := (h.support z hz).1
        have hzpos : 0 < ‖z‖ := h.pos.trans_le hz1
        have hxz : ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hxpos.le (hx.trans hz1) 2
        have hη0 := h.nonneg z
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hzpos]
        calc η z * ‖x‖ ^ 2 * ‖z‖ ≤ η z * ‖z‖ ^ 2 * ‖z‖ := by gcongr
          _ = η z * ‖z‖ ^ 3 := by ring
    rw [smearKernel_inner h hx0 hx, smearDipole_inner h x hx0 hx, real_inner_self_eq_norm_sq]
    have e : -‖x‖ ^ 2 / ‖x‖ ^ 3 = -(1 / ‖x‖) := by
      field_simp
    rw [e]
    linarith

/-- **Kernel bound.** The kernel `𝓀 = K_η + D_η(x, ·)` is the pole `dipolePole ρ₁ x` up to
`1/ρ₁ + ‖x‖/ρ₁²` on the open ball of radius `ρ₂`, and both vanish outside it. -/
theorem receiverDipole_kernel_abs_le (h : AnnularSmear η ρ₁ ρ₂) (x w : Phys) :
    |smearKernel η w + smearDipole η x w - dipolePole ρ₁ x w| ≤
      if ‖w‖ < ρ₂ then 1 / ρ₁ + ‖x‖ / ρ₁ ^ 2 else 0 := by
  obtain ⟨-, h1nn, h1le⟩ := receiverDipole_smearInvMoment h
  obtain ⟨-, h3nn, h3le⟩ := receiverDipole_invMoment h 3
  have h3nn' : 0 ≤ smearInvCubeMoment η := h3nn
  have h3le' : smearInvCubeMoment η ≤ 1 / ρ₁ ^ 3 := h3le
  have hρ := h.pos
  have hx2 : 0 ≤ ‖x‖ / ρ₁ ^ 2 := by positivity
  split_ifs with hw2
  · rcases eq_or_ne w 0 with rfl | hw0
    · have hD : smearDipole η x 0 = 0 := by
        have h0 := smearDipole_neg h x 0
        rw [neg_zero] at h0
        linarith
      have hP : dipolePole ρ₁ x 0 = 0 := by simp [dipolePole]
      have hK : smearKernel η 0 = -smearInvMoment η := by
        simp [smearKernel, smearInvMoment]
      rw [hD, hP, hK, add_zero, sub_zero, abs_neg, abs_of_nonneg h1nn]
      linarith
    · have hd : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      by_cases hw1 : ‖w‖ < ρ₁
      · rw [smearKernel_inner h hw0 hw1.le, smearDipole_inner h x hw0 hw1.le]
        have hP : dipolePole ρ₁ x w = 1 / ‖w‖ - ⟪x, w⟫_ℝ / ‖w‖ ^ 3 := ite_eq_left hw1
        rw [hP]
        have e : 1 / ‖w‖ - smearInvMoment η +
            (-⟪x, w⟫_ℝ / ‖w‖ ^ 3 + smearInvCubeMoment η * ⟪x, w⟫_ℝ) -
              (1 / ‖w‖ - ⟪x, w⟫_ℝ / ‖w‖ ^ 3) =
            -smearInvMoment η + smearInvCubeMoment η * ⟪x, w⟫_ℝ := by ring
        rw [e]
        have hin : |⟪x, w⟫_ℝ| ≤ ‖x‖ * ρ₁ :=
          (abs_real_inner_le_norm x w).trans (mul_le_mul_of_nonneg_left hw1.le (norm_nonneg _))
        have h3 : |smearInvCubeMoment η * ⟪x, w⟫_ℝ| ≤ ‖x‖ / ρ₁ ^ 2 := by
          rw [abs_mul, abs_of_nonneg h3nn']
          calc smearInvCubeMoment η * |⟪x, w⟫_ℝ| ≤ 1 / ρ₁ ^ 3 * (‖x‖ * ρ₁) :=
                mul_le_mul h3le' hin (abs_nonneg _) (by positivity)
            _ = ‖x‖ / ρ₁ ^ 2 := by field_simp
        calc |-smearInvMoment η + smearInvCubeMoment η * ⟪x, w⟫_ℝ|
            ≤ |-smearInvMoment η| + |smearInvCubeMoment η * ⟪x, w⟫_ℝ| := abs_add_le _ _
          _ ≤ 1 / ρ₁ + ‖x‖ / ρ₁ ^ 2 := by
              rw [abs_neg, abs_of_nonneg h1nn]
              linarith
      · have hρw : ρ₁ ≤ ‖w‖ := not_lt.mp hw1
        rw [dipolePole_eq_zero x hρw, sub_zero]
        have hK0 := smearKernel_nonneg h hw0
        have hK1 : smearKernel η w ≤ 1 / ‖w‖ := by
          unfold smearKernel
          exact sub_le_self _ (integral_nonneg fun z => div_nonneg (h.nonneg z) (norm_nonneg _))
        have hD := abs_smearDipole_le h x hw0
        have h1 : 1 / ‖w‖ ≤ 1 / ρ₁ := one_div_le_one_div_of_le hρ hρw
        have h2 : ‖x‖ / ‖w‖ ^ 2 ≤ ‖x‖ / ρ₁ ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (pow_le_pow_left₀ hρ.le hρw 2)
        calc |smearKernel η w + smearDipole η x w|
            ≤ |smearKernel η w| + |smearDipole η x w| := abs_add_le _ _
          _ ≤ 1 / ρ₁ + ‖x‖ / ρ₁ ^ 2 := by
              rw [abs_of_nonneg hK0]
              linarith
  · have hw : ρ₂ ≤ ‖w‖ := not_lt.mp hw2
    rw [smearKernel_eq_zero h hw, smearDipole_eq_zero h x hw,
      dipolePole_eq_zero x (h.le.trans hw)]
    simp

/-- On the support of an annular smear with `6‖x‖ ≤ ρ₁`, `|3 x·t/‖t‖²| ≤ 1/2`. -/
private theorem receiverDipole_ratio_le (h : AnnularSmear η ρ₁ ρ₂) {x : Phys}
    (hx : 6 * ‖x‖ ≤ ρ₁) {t : Phys} (ht : η t ≠ 0) : |3 * ⟪x, t⟫_ℝ / ‖t‖ ^ 2| ≤ 1 / 2 := by
  have hρ := (h.support t ht).1
  have ht0 : 0 < ‖t‖ := h.pos.trans_le hρ
  have hin : |⟪x, t⟫_ℝ| ≤ ‖x‖ * ‖t‖ := abs_real_inner_le_norm x t
  have h6 : 6 * ‖x‖ * ‖t‖ ≤ ‖t‖ * ‖t‖ := mul_le_mul_of_nonneg_right (hx.trans hρ) ht0.le
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (by positivity : (0 : ℝ) < ‖t‖ ^ 2), div_le_iff₀ (by positivity)]
  nlinarith

/-- `η · g` is a weight of the receiver averaging lemmas when `g` is measurable and bounded by
`3/2` on the support of `η`. -/
private theorem receiverDipole_weight (h : AnnularSmear η ρ₁ ρ₂) {g : Phys → ℝ}
    (hg : Measurable g) (hgb : ∀ t, η t ≠ 0 → |g t| ≤ 3 / 2) :
    Measurable (fun t => η t * g t) ∧ (∃ B, ∀ t, |η t * g t| ≤ B) ∧
      (∃ R, ∀ t, R ≤ ‖t‖ → η t * g t = 0) := by
  obtain ⟨B, hB⟩ := h.bdd
  refine ⟨h.meas.mul hg, ⟨B * (3 / 2), fun t => ?_⟩, ⟨ρ₂ + 1, fun t ht => ?_⟩⟩
  · have hB0 : 0 ≤ B := (h.nonneg t).trans (hB t)
    by_cases h0 : η t = 0
    · rw [h0, zero_mul, abs_zero]
      exact mul_nonneg hB0 (by norm_num)
    · rw [abs_mul, abs_of_nonneg (h.nonneg t)]
      exact mul_le_mul (hB t) (hgb t h0) (abs_nonneg _) hB0
  · have h0 : η t = 0 := by
      by_contra h0
      have := (h.support t h0).2
      linarith
    rw [h0, zero_mul]

/-- The dipole part `η(t) · 3 x·t/‖t‖²` of the signed smear has mass zero: it is odd. -/
theorem receiverDipole_integral_dipoleWeight (h : AnnularSmear η ρ₁ ρ₂) (x : Phys) :
    ∫ t, η t * (3 * ⟪x, t⟫_ℝ / ‖t‖ ^ 2) = 0 := by
  have hodd := integral_neg_eq_self (fun t : Phys => η t * (3 * ⟪x, t⟫_ℝ / ‖t‖ ^ 2)) volume
  have hfun : (fun t : Phys => η (-t) * (3 * ⟪x, -t⟫_ℝ / ‖-t‖ ^ 2)) =
      fun t => -(η t * (3 * ⟪x, t⟫_ℝ / ‖t‖ ^ 2)) := by
    funext t
    rw [h.radial (-t) t (norm_neg t), inner_neg_right, norm_neg]
    ring
  simp only [hfun, integral_neg] at hodd
  linarith

/-- The measurable factor `3 x·t/‖t‖²` of the dipole part. -/
private theorem receiverDipole_measurable_ratio (x : Phys) :
    Measurable (fun t : Phys => 3 * ⟪x, t⟫_ℝ / ‖t‖ ^ 2) :=
  (measurable_const.mul (measurable_const.inner measurable_id)).div
    (measurable_norm.pow_const 2)

/-- The signed smear `p_x = η (1 + 3 x·t/‖t‖²)` has mass one for `6‖x‖ ≤ ρ₁`. -/
theorem receiverDipole_integral_smearPacket (h : AnnularSmear η ρ₁ ρ₂) {x : Phys}
    (hx : 6 * ‖x‖ ≤ ρ₁) : ∫ t, smearPacket η x t = 1 := by
  obtain ⟨hm2, hB2, hR2⟩ := receiverDipole_weight h (receiverDipole_measurable_ratio x)
    (fun t ht => (receiverDipole_ratio_le h hx ht).trans (by norm_num))
  have hi2 := integrable_receiverWeight hm2 hB2 hR2
  have e : ∀ t, smearPacket η x t = η t + η t * (3 * ⟪x, t⟫_ℝ / ‖t‖ ^ 2) := fun t => by
    unfold smearPacket
    ring
  rw [integral_congr_ae (ae_of_all _ e), integral_add h.integrable hi2, h.mass,
    receiverDipole_integral_dipoleWeight h x, add_zero]

end Kernel

/-! ## Periodization of kernels supported in a ball -/

section Periodize

variable (S : Lattice)

/-- Periodization is additive on kernels that vanish outside a common ball. -/
private theorem receiverDipole_periodize_add {ρ : ℝ} {f g : Phys → ℝ}
    (hf : ∀ w, ρ ≤ ‖w‖ → f w = 0) (hg : ∀ w, ρ ≤ ‖w‖ → g w = 0) (θ : Cell) :
    greenPeriodize S (fun w => f w + g w) θ = greenPeriodize S f θ + greenPeriodize S g θ := by
  obtain ⟨K, hK⟩ := greenPeriodize_ball S ρ
  rw [hK f hf, hK g hg, hK _ fun w hw => by rw [hf w hw, hg w hw, add_zero],
    ← Finset.sum_add_distrib]

/-- If `|f - g| ≤ κ` on the open ball of radius `ρ` and both vanish outside it, the periodizations
differ by at most `κ` times the periodized indicator of the ball. -/
private theorem receiverDipole_periodize_sub_abs_le {ρ κ : ℝ} {f g : Phys → ℝ}
    (hf : ∀ w, ρ ≤ ‖w‖ → f w = 0) (hg : ∀ w, ρ ≤ ‖w‖ → g w = 0)
    (hfg : ∀ w, |f w - g w| ≤ if ‖w‖ < ρ then κ else 0) (θ : Cell) :
    |greenPeriodize S f θ - greenPeriodize S g θ| ≤
      κ * greenPeriodize S (fun w : Phys => if ‖w‖ < ρ then (1 : ℝ) else 0) θ := by
  obtain ⟨K, hK⟩ := greenPeriodize_ball S ρ
  rw [hK f hf, hK g hg, hK _ fun w hw => ite_eq_right (not_lt.mpr hw), ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (hfg _).trans ?_)
  split_ifs <;> simp

/-- **One image in the ball.** For `ρ ≤ greenInjectivityRadius S`, the periodized indicator of
the ball of radius `ρ` at `greenProjection S y - s` is at most the indicator of the projected ball
`greenProjection S '' ball y ρ` at `s`. -/
private theorem receiverDipole_periodize_ball_le {ρ : ℝ} (hρ : ρ ≤ greenInjectivityRadius S)
    (y : Phys) (s : Cell) :
    greenPeriodize S (fun w : Phys => if ‖w‖ < ρ then (1 : ℝ) else 0)
        (greenProjection S y - s) ≤
      (greenProjection S '' ball y ρ).indicator (fun _ => (1 : ℝ)) s := by
  obtain ⟨u, rfl⟩ := greenProjection_surjective S s
  rw [← greenProjection_sub]
  by_cases h : ∃ m : Fin 3 → ℤ, ‖y - u + greenLatticeVector S m‖ < ρ
  · obtain ⟨m, hm⟩ := h
    have hproj : greenProjection S (y - u + greenLatticeVector S m) = greenProjection S (y - u) :=
      greenProjection_add_latticeVector S _ m
    have hmem : greenProjection S u ∈ greenProjection S '' ball y ρ := by
      refine ⟨y - (y - u + greenLatticeVector S m), ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hm
      · rw [greenProjection_sub, hproj, greenProjection_sub, sub_sub_cancel]
    rw [← hproj, greenPeriodize_greenProjection_chart S
      (fun w hw => ite_eq_right (not_lt.mpr (hρ.trans hw.le))) (hm.trans_le hρ),
      indicator_of_mem hmem]
    simp only [ite_eq_left hm, le_refl]
  · simp only [not_exists, not_lt] at h
    rw [greenPeriodize_greenProjection]
    have h0 : ∀ m : Fin 3 → ℤ,
        (if ‖y - u + greenLatticeVector S m‖ < ρ then (1 : ℝ) else 0) = 0 :=
      fun m => ite_eq_right (not_lt.mpr (h m))
    simp only [h0, tsum_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- The tagged count is the sum over the spectators of the indicator of the patch. -/
private theorem receiverDipole_taggedCount_eq {n : ℕ} (U : Set Cell)
    (q : Fin n → Cell × Fin 2) :
    taggedCount U q = ∑ k, U.indicator (fun _ => (1 : ℝ)) (q k).1 := by
  classical
  simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]

/-- **The pair kernel and the pole.** With the tag at `greenProjection S y`, the periodized smear
kernels of (S1) and (S2) at the spectators differ from the dipole pair weight by at most
`(1/ρ₁ + ‖x‖/ρ₁²)` times the number of spectators in any patch `U` that contains the projected
ball of radius `ρ₂` about `y`, provided `ρ₂ ≤ greenInjectivityRadius S`. -/
theorem receiverDipole_pair_abs_le {η : Phys → ℝ} {ρ₁ ρ₂ : ℝ} (h : AnnularSmear η ρ₁ ρ₂)
    (hinj : ρ₂ ≤ greenInjectivityRadius S) {U : Set Cell} {y : Phys}
    (hU : greenProjection S '' ball y ρ₂ ⊆ U) (x : Phys) {n : ℕ}
    (q : Fin n → Cell × Fin 2) :
    |dipolePairWeight S ρ₁ x (greenProjection S y) q -
      ((∑ k, greenPeriodize S (smearKernel η) ((q k).1 - greenProjection S y)) +
        ∑ k, greenPeriodize S (smearDipole η x) (greenProjection S y - (q k).1))| ≤
      (1 / ρ₁ + ‖x‖ / ρ₁ ^ 2) * taggedCount U q := by
  have hK0 : ∀ w, ρ₂ ≤ ‖w‖ → smearKernel η w = 0 := fun w hw => smearKernel_eq_zero h hw
  have hD0 : ∀ w, ρ₂ ≤ ‖w‖ → smearDipole η x w = 0 := fun w hw => smearDipole_eq_zero h x hw
  have hP0 : ∀ w, ρ₂ ≤ ‖w‖ → dipolePole ρ₁ x w = 0 := fun w hw =>
    dipolePole_eq_zero x (h.le.trans hw)
  have hk0 : ∀ w, ρ₂ ≤ ‖w‖ → smearKernel η w + smearDipole η x w = 0 := fun w hw => by
    rw [hK0 w hw, hD0 w hw, add_zero]
  have hκ : 0 ≤ 1 / ρ₁ + ‖x‖ / ρ₁ ^ 2 := by
    have := h.pos
    positivity
  have hterm : ∀ k, greenPeriodize S (smearKernel η) ((q k).1 - greenProjection S y) +
      greenPeriodize S (smearDipole η x) (greenProjection S y - (q k).1) =
      greenPeriodize S (fun w => smearKernel η w + smearDipole η x w)
        (greenProjection S y - (q k).1) := fun k => by
    rw [show (q k).1 - greenProjection S y = -(greenProjection S y - (q k).1) from
      (neg_sub _ _).symm, greenPeriodize_neg_of_radial S (receiverDipole_smearKernel_radial h),
      receiverDipole_periodize_add S hK0 hD0]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hterm k, dipolePairWeight,
    ← Finset.sum_sub_distrib, receiverDipole_taggedCount_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  calc _ ≤ (1 / ρ₁ + ‖x‖ / ρ₁ ^ 2) * greenPeriodize S
          (fun w : Phys => if ‖w‖ < ρ₂ then (1 : ℝ) else 0) (greenProjection S y - (q k).1) :=
        receiverDipole_periodize_sub_abs_le S hP0 hk0
          (fun w => (abs_sub_comm _ _).trans_le (receiverDipole_kernel_abs_le h x w)) _
    _ ≤ (1 / ρ₁ + ‖x‖ / ρ₁ ^ 2) * U.indicator (fun _ => (1 : ℝ)) (q k).1 :=
        mul_le_mul_of_nonneg_left ((receiverDipole_periodize_ball_le S hinj y _).trans
          (indicator_le_indicator_of_subset hU (fun _ => zero_le_one) _)) hκ

end Periodize

/-! ## An integral inequality on the column index -/

/-- **Bookkeeping of the averaged identity.** On a measure space, let `V ≥ 0` be integrable and
let `T V`, `F V`, `A V`, `(1 + N)² V` be integrable. If almost everywhere
`A V = (T + F - W + o) V` with a constant `o ≤ 0`, and `|P - W| ≤ κ N` with `κ ≥ 0`, and `P V`
is a.e. strongly measurable, then `P V` is integrable and
`∫ P V ≤ ∫ T V + ∫ F V - ∫ A V + κ ∫ (1 + N)² V`. -/
private theorem receiverDipole_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {V T F A W P N : X → ℝ} {o κ : ℝ} (hV : Integrable V μ) (hV0 : ∀ p, 0 ≤ V p)
    (hT : Integrable (fun p => T p * V p) μ) (hF : Integrable (fun p => F p * V p) μ)
    (hA : Integrable (fun p => A p * V p) μ)
    (hN : Integrable (fun p => (1 + N p) ^ 2 * V p) μ)
    (hPm : AEStronglyMeasurable (fun p => P p * V p) μ)
    (hid : ∀ᵐ p ∂μ, A p * V p = (T p + F p - W p + o) * V p)
    (hPW : ∀ p, |P p - W p| ≤ κ * N p) (ho : o ≤ 0) (hκ : 0 ≤ κ) :
    Integrable (fun p => P p * V p) μ ∧
      ∫ p, P p * V p ∂μ ≤ (∫ p, T p * V p ∂μ) + (∫ p, F p * V p ∂μ) - (∫ p, A p * V p ∂μ) +
        κ * ∫ p, (1 + N p) ^ 2 * V p ∂μ := by
  have hTF : Integrable (fun p => T p * V p + F p * V p) μ := hT.add hF
  have hTFo : Integrable (fun p => T p * V p + F p * V p + o * V p) μ :=
    hTF.add (hV.const_mul o)
  have hκN : Integrable (fun p => κ * ((1 + N p) ^ 2 * V p)) μ := hN.const_mul κ
  have hg : Integrable (fun p => T p * V p + F p * V p + o * V p - A p * V p) μ := hTFo.sub hA
  have hgκ : Integrable (fun p => (T p * V p + F p * V p + o * V p - A p * V p) +
      κ * ((1 + N p) ^ 2 * V p)) μ := hg.add hκN
  have hW : ∀ᵐ p ∂μ, W p * V p = T p * V p + F p * V p + o * V p - A p * V p := by
    filter_upwards [hid] with p hp
    rw [hp]
    ring
  have hNN : ∀ p, N p * V p ≤ (1 + N p) ^ 2 * V p := fun p =>
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (N p)]) (hV0 p)
  have hbound : ∀ᵐ p ∂μ, ‖P p * V p‖ ≤
      |T p * V p + F p * V p + o * V p - A p * V p| + κ * ((1 + N p) ^ 2 * V p) := by
    filter_upwards [hW] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 p), ← hp, abs_mul, abs_of_nonneg (hV0 p)]
    have h1 : |P p| ≤ |W p| + κ * N p := by
      have h2 := hPW p
      have h3 := abs_sub_abs_le_abs_sub (P p) (W p)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (hV0 p)
    have h3 := mul_le_mul_of_nonneg_left (hNN p) hκ
    linarith
  have hPi : Integrable (fun p => P p * V p) μ :=
    (hg.abs.add hκN).mono' hPm hbound
  refine ⟨hPi, ?_⟩
  have hle : ∀ᵐ p ∂μ, P p * V p ≤
      (T p * V p + F p * V p + o * V p - A p * V p) + κ * ((1 + N p) ^ 2 * V p) := by
    filter_upwards [hW] with p hp
    have h1 : P p ≤ W p + κ * N p := by
      have := (abs_le.mp (hPW p)).2
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (hV0 p)
    have h3 := mul_le_mul_of_nonneg_left (hNN p) hκ
    rw [← hp]
    linarith
  have hI := integral_mono_ae hPi hgκ hle
  have e : ∫ p, (T p * V p + F p * V p + o * V p - A p * V p) + κ * ((1 + N p) ^ 2 * V p) ∂μ =
      (∫ p, T p * V p ∂μ) + (∫ p, F p * V p ∂μ) + o * (∫ p, V p ∂μ) - (∫ p, A p * V p ∂μ) +
        κ * ∫ p, (1 + N p) ^ 2 * V p ∂μ := by
    rw [integral_add hg hκN, integral_const_mul, integral_sub hTFo hA,
      integral_add hTF (hV.const_mul o), integral_add hT hF, integral_const_mul]
  have hVi : 0 ≤ ∫ p, V p ∂μ := integral_nonneg hV0
  have ho' : o * (∫ p, V p ∂μ) ≤ 0 := by nlinarith
  linarith

/-! ## The core: one tag point, one centre, one vector -/

section Core

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The signed-smear average of the tag potential, pointwise in the spectators.** At a tag
point `y` that is not a nucleus, at which the raw and canonical kernels agree at the nuclei, with
`‖y - c‖ + ρ₂ ≤ a`, almost every spectator configuration satisfies (S1) + (S2):
`∫ η U(y + t) + ∫ η (3 x·t/‖t‖²) U(y + t) = U(z) + F(z)·x - Σ_k (K_η + D_η)-terms
+ Z (K_η(x) + D_η(x, x)) - m/|S|` (raw kernel on both sides, `x = y - c`). -/
theorem GroundCell.receiverDipole_tagAverage_eq (E : GroundCell M l hl) {c : Phys} {a : ℝ}
    (hsep : ChartSeparated M c a) {ρ₁ ρ₂ : ℝ} {η : Phys → ℝ} (hη : SmoothAnnularSmear η ρ₁ ρ₂)
    {y : Phys} (hy : ‖y - c‖ + ρ₂ ≤ a) (hnuc : ∀ p, crystalNucleus M p ≠ y)
    (hrep : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s)) :
    ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      (∫ t, η t * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (y + t)) p.2.2) +
        ∫ t, η t * (3 * ⟪y - c, t⟫_ℝ / ‖t‖ ^ 2) * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (y + t)) p.2.2 =
      tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2 +
        E.tagForce (greenProjection (Λ.supercell l hl) y) p.2.2 (y - c) -
        ((∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel η)
            ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) +
          ∑ k, greenPeriodize (Λ.supercell l hl) (smearDipole η (y - c))
            (greenProjection (Λ.supercell l hl) y - (p.2.2 k).1)) +
        (centreCharge M c * (smearKernel η (y - c) + smearDipole η (y - c) (y - c)) -
          pointShortMass η / (Λ.supercell l hl).vol) := by
  filter_upwards [E.nuclearForm_ae_spectator (greenProjection (Λ.supercell l hl) y)] with p hp
  have hcy : c + (y - c) = y := add_sub_cancel c y
  have hnuc' : ∀ p, crystalNucleus M p ≠ c + (y - c) := by
    rw [hcy]
    exact hnuc
  have k1 := tagged_smear E c a hsep ρ₂ η hη.green (y - c) hy hnuc'
  have k2 := tagged_dipole E c a hsep ρ₁ ρ₂ η hη (y - c) hy hnuc'
  simp only [hcy] at k1 k2
  rw [k1 p.2.2 fun k => (hp k).1, k2 p.2.2 fun k => (hp k).1,
    tagPotential_congr M hl (fun k => (hp k).2) hrep]
  ring

/-- **Prop R at one tag point (core).** Let `η` be a smooth annular smear on `[a/4, 3a/4]`,
`‖y - c‖ < a/24`, `3a/4 ≤ greenInjectivityRadius S`, `y` not a nucleus with raw and canonical
kernels equal at the nuclei, `v` in the form domain at `z = greenProjection S y` with finite
absolute force form. If the receiver bound `-K₀ countForm U v ≤ 𝔳_{y+t}[v]` holds for almost
every `t` in the support of `η`, then the dipole pair integrand of `v` is integrable and
`dipolePairForm S (a/4) (y - c) z v - (K₀ + 5/a) countForm U v ≤ 𝔳_z[v] + forceForm z (y - c) v`. -/
theorem GroundCell.receiverDipole_form_le (E : GroundCell M l hl) {c : Phys} {a : ℝ}
    (ha : 0 < a) (hsep : ChartSeparated M c a)
    (hinj : 3 * a / 4 ≤ greenInjectivityRadius (Λ.supercell l hl)) {η : Phys → ℝ}
    (hη : SmoothAnnularSmear η (a / 4) (3 * a / 4)) {y : Phys} (hy : ‖y - c‖ < a / 24)
    (hnuc : ∀ p, crystalNucleus M p ≠ y)
    (hrep : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      E.greenRep (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
        E.cell.green (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s))
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v)
    (hfin : ∫⁻ p, ‖E.tagForce (greenProjection (Λ.supercell l hl) y) p.2.2‖ₑ * ‖v p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) < ⊤) {K₀ : ℝ}
    (hFB : ∀ᵐ t : Phys, η t ≠ 0 →
      -K₀ * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v) :
    Integrable (fun p => dipolePairWeight (Λ.supercell l hl) (a / 4) (y - c)
        (greenProjection (Λ.supercell l hl) y) p.2.2 * ‖v p‖ ^ 2)
        (columnMeasure (Λ.supercell l hl) (spectators M l)) ∧
      dipolePairForm (Λ.supercell l hl) (a / 4) (y - c) (greenProjection (Λ.supercell l hl) y) v
          - (K₀ + 5 / a) * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
        E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
          E.forceForm (greenProjection (Λ.supercell l hl) y) (y - c) v := by
  have hx6 : 6 * ‖y - c‖ ≤ a / 4 := by linarith
  have hxa : ‖y - c‖ + 3 * a / 4 ≤ a := by linarith
  -- The weights: `η`, its dipole part, and the signed smear `p_x`.
  obtain ⟨hmη, hBη, hRη⟩ := nuclearForm_smear_weight hη.green
  obtain ⟨hm2, hB2, hR2⟩ := receiverDipole_weight hη.annular
    (receiverDipole_measurable_ratio (y - c))
    (fun t ht => (receiverDipole_ratio_le hη.annular hx6 ht).trans (by norm_num))
  have hm1 : Measurable (fun t : Phys => 1 + 3 * ⟪y - c, t⟫_ℝ / ‖t‖ ^ 2) :=
    measurable_const.add (receiverDipole_measurable_ratio (y - c))
  obtain ⟨hmw', hBw', hRw'⟩ := receiverDipole_weight hη.annular hm1 (fun t ht => by
    have h1 := receiverDipole_ratio_le hη.annular hx6 ht
    have h2 := abs_add_le (1 : ℝ) (3 * ⟪y - c, t⟫_ℝ / ‖t‖ ^ 2)
    rw [abs_one] at h2
    linarith)
  have hmw : Measurable (smearPacket η (y - c)) := hmw'
  have hBw : ∃ B, ∀ t, |smearPacket η (y - c) t| ≤ B := hBw'
  have hRw : ∃ R, ∀ t, R ≤ ‖t‖ → smearPacket η (y - c) t = 0 := hRw'
  have hwi : Integrable (smearPacket η (y - c)) := integrable_receiverWeight hmw hBw hRw
  have hmass : ∫ t, smearPacket η (y - c) t = 1 :=
    receiverDipole_integral_smearPacket hη.annular hx6
  have hwnn : ∀ t, 0 ≤ smearPacket η (y - c) t := fun t =>
    (div_nonneg (hη.annular.nonneg t) two_pos.le).trans (smearPacket_ge hη.annular hx6 t)
  -- Average (FB) over the receivers against `p_x`.
  have hint := E.integrable_receiverAverage_spectatorForm hv y hmw hBw hRw
  have hpt : ∀ᵐ t : Phys, smearPacket η (y - c) t *
      (-K₀ * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v) ≤
      smearPacket η (y - c) t * E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v := by
    filter_upwards [hFB] with t ht
    by_cases h0 : η t = 0
    · simp [smearPacket, h0]
    · exact mul_le_mul_of_nonneg_left (ht h0) (hwnn t)
  have havg := integral_mono_ae (hwi.mul_const _) hint hpt
  rw [integral_mul_const, hmass, one_mul,
    E.integral_receiverAverage_spectatorForm hv y hmw hBw hRw, hmass, one_mul, one_mul] at havg
  -- Integrable pieces on the column index.
  have hV : Integrable (fun p => ‖v p‖ ^ 2) (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hAw := integrable_receiverAverage_tagPotential_column E y hmw hBw hRw v
  have hT := E.integrable_tagPotential_column hv
  have hFx := E.integrable_tagForce_mul (nucleusCell_ne_greenProjection M l hl hnuc) (y - c) v
    hfin
  have hcount := integrable_countForm
    (measurableSet_radialCoreBall (Λ.supercell l hl) c (2 * a)) v
  have hPm : AEStronglyMeasurable (fun p : ColumnIndex (spectators M l) =>
      dipolePairWeight (Λ.supercell l hl) (a / 4) (y - c)
        (greenProjection (Λ.supercell l hl) y) p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure (Λ.supercell l hl) (spectators M l)) := by
    have hG := measurable_greenPeriodize_of_ball (Λ.supercell l hl)
      (measurable_dipolePole_apply (a / 4) (y - c)) fun w hw => dipolePole_eq_zero (y - c) hw
    have hm : Measurable (fun p : ColumnIndex (spectators M l) =>
        dipolePairWeight (Λ.supercell l hl) (a / 4) (y - c)
          (greenProjection (Λ.supercell l hl) y) p.2.2) := by
      have hq : ∀ k, Measurable (fun p : ColumnIndex (spectators M l) => (p.2.2 k).1) := fun k =>
        measurable_fst.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
      unfold dipolePairWeight
      exact Finset.measurable_fun_sum _ fun k _ => hG.comp (measurable_const.sub (hq k))
    exact (hm.mul ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2)).aestronglyMeasurable
  -- Fubini: the `p_x`-average is the `η`-average plus the dipole average.
  have hsplit : ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      (∫ t, smearPacket η (y - c) t * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (y + t)) p.2.2) * ‖v p‖ ^ 2 =
        ((∫ t, η t * tagPotential M l hl E.cell.green
            (greenProjection (Λ.supercell l hl) (y + t)) p.2.2) +
          ∫ t, η t * (3 * ⟪y - c, t⟫_ℝ / ‖t‖ ^ 2) * tagPotential M l hl E.cell.green
            (greenProjection (Λ.supercell l hl) (y + t)) p.2.2) * ‖v p‖ ^ 2 := by
    filter_upwards [(integrable_receiverAverage_tagPotential E y hmη hBη hRη v).prod_left_ae,
      (integrable_receiverAverage_tagPotential E y hm2 hB2 hR2 v).prod_left_ae] with p h1 h2
    rw [← integral_mul_const, add_mul, ← integral_mul_const, ← integral_mul_const,
      ← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [smearPacket]
    ring
  have htag := E.receiverDipole_tagAverage_eq hsep hη hxa hnuc hrep
  -- The pair kernel and the pole.
  have hU : greenProjection (Λ.supercell l hl) '' ball y (3 * a / 4) ⊆
      radialCoreBall (Λ.supercell l hl) c (2 * a) := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u, ?_, rfl⟩
    rw [mem_ball, dist_eq_norm] at hu
    rw [mem_closedBall, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub u y c
    linarith
  have hκ0 : 0 ≤ 1 / (a / 4) + ‖y - c‖ / (a / 4) ^ 2 := by positivity
  have hκ : 1 / (a / 4) + ‖y - c‖ / (a / 4) ^ 2 ≤ 5 / a := by
    have h1 : ‖y - c‖ / (a / 4) ^ 2 ≤ 1 / a := by
      rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith [norm_nonneg (y - c)]
    have h2 : 1 / (a / 4) = 4 / a := by
      field_simp
    rw [h2]
    have h3 : 4 / a + 1 / a = 5 / a := by ring
    linarith
  -- The own term.
  have ho : centreCharge M c * (smearKernel η (y - c) + smearDipole η (y - c) (y - c)) -
      pointShortMass η / (Λ.supercell l hl).vol ≤ 0 := by
    have h1 := mul_nonpos_iff.mpr (Or.inl ⟨centreCharge_nonneg M c,
      receiverDipole_ownPole_nonpos hη.annular (x := y - c) (by linarith)⟩)
    have h2 : 0 ≤ pointShortMass η / (Λ.supercell l hl).vol :=
      div_nonneg (pointShortMass_nonneg newtonEnclosedMassLaw hη.green) (abs_nonneg _)
    linarith
  obtain ⟨hPi, hPle⟩ := receiverDipole_integral_le
    (μ := columnMeasure (Λ.supercell l hl) (spectators M l))
    (V := fun p => ‖v p‖ ^ 2)
    (T := fun p => tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) y) p.2.2)
    (F := fun p => E.tagForce (greenProjection (Λ.supercell l hl) y) p.2.2 (y - c))
    (A := fun p => ∫ t, smearPacket η (y - c) t * tagPotential M l hl E.cell.green
      (greenProjection (Λ.supercell l hl) (y + t)) p.2.2)
    (W := fun p => (∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel η)
        ((p.2.2 k).1 - greenProjection (Λ.supercell l hl) y)) +
      ∑ k, greenPeriodize (Λ.supercell l hl) (smearDipole η (y - c))
        (greenProjection (Λ.supercell l hl) y - (p.2.2 k).1))
    (P := fun p => dipolePairWeight (Λ.supercell l hl) (a / 4) (y - c)
      (greenProjection (Λ.supercell l hl) y) p.2.2)
    (N := fun p => taggedCount (radialCoreBall (Λ.supercell l hl) c (2 * a)) p.2.2)
    hV (fun p => sq_nonneg _) hT hFx hAw hcount hPm
    (by
      filter_upwards [hsplit, htag] with p h1 h2
      beta_reduce
      rw [h1, h2])
    (fun p => receiverDipole_pair_abs_le (Λ.supercell l hl) hη.annular hinj hU (y - c) p.2.2)
    ho hκ0
  refine ⟨hPi, ?_⟩
  -- Assemble with the averaged (FB) and the definition of the spectator form.
  have hsf : E.spectatorForm (greenProjection (Λ.supercell l hl) y) v =
      columnKinForm v + ((∫ p, tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) y) p.2.2 * ‖v p‖ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l)) +
        ∫ p, spectatorCoulomb M l hl E.cell.green p.2.2 * ‖v p‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
        E.groundEnergy * ‖v‖ ^ 2 := by
    rw [GroundCell.spectatorForm, E.columnCoulombForm_eq_tagPotential_add hv]
  have hc0 := countForm_nonneg (radialCoreBall (Λ.supercell l hl) c (2 * a)) v
  have hκc := mul_le_mul_of_nonneg_right hκ hc0
  unfold dipolePairForm
  unfold GroundCell.forceForm
  unfold countForm at havg hκc ⊢
  linarith

end Core

/-! ## Prop R and (R′) -/

/-- **Prop R and (R′).** With the kernel bound already applied: the conclusion
is the pole form of (R′), and no smear appears. The first conjunct is Prop R for a vector with
finite force form; it also asserts that the dipole pair integrand is integrable (the pole is not
sign definite). The second is (R′) for the tagged column. The constant `C` is fixed before the
lattice, the scale and the size; the receiver event `∀ᵐ y` is fixed before every centre and
every vector. -/
theorem receiver_dipole_lower :
    ∃ C ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl),
    ∀ᵐ y : Phys, ∀ c : Phys, ChartSeparated M c a → ‖y - c‖ < a / 24 →
      let S := Λ.supercell l hl
      let z := greenProjection S y
      (∀ v : ColumnSpace S (spectators M l), SpectatorFormDomain E z v →
        Integrable (fun p => ‖E.tagForce z p.2.2‖ * ‖v p‖ ^ 2) (columnMeasure S (spectators M l)) →
        Integrable (fun p => dipolePairWeight S (a / 4) (y - c) z p.2.2 * ‖v p‖ ^ 2)
            (columnMeasure S (spectators M l)) ∧
          dipolePairForm S (a / 4) (y - c) z v
              - C * (1 + a) / a ^ 2 * countForm (radialCoreBall S c (2 * a)) v ≤
            E.spectatorForm z v + E.forceForm z (y - c) v) ∧
      Integrable (fun p => dipolePairWeight S (a / 4) (y - c) z p.2.2 * ‖E.column z p‖ ^ 2)
          (columnMeasure S (spectators M l)) ∧
      E.dipolePairDensity c (a / 4) (y - c) - C * (1 + a) / a ^ 2 * E.chartCount c a y ≤
        E.rellichStress z + E.forceDensity (y - c) z := by
  obtain ⟨D, hD, hFB⟩ := GroundCell.emptyShell_form_lower_form
  refine ⟨max D 5, le_max_of_le_left hD, fun {Λ a} ha => ?_⟩
  obtain ⟨L₀, hL⟩ := hFB ha
  refine ⟨L₀, fun l hl hle M E => ?_⟩
  obtain ⟨η, hη⟩ := exists_smoothAnnularSmear (a / 4) (3 * a / 4) (by positivity) (by linarith)
  have hinj : 3 * a / 4 ≤ greenInjectivityRadius (Λ.supercell l hl) := by
    have := (hL l hl hle).1
    linarith
  have hFBE := (hL l hl hle).2 E
  have hconst : D / a ^ 2 + 5 / a ≤ max D 5 * (1 + a) / a ^ 2 := by
    have h1 : D / a ^ 2 ≤ max D 5 / a ^ 2 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : 5 / a ≤ max D 5 / a := div_le_div_of_nonneg_right (le_max_right _ _) ha.le
    have e : max D 5 * (1 + a) / a ^ 2 = max D 5 / a ^ 2 + max D 5 / a := by
      field_simp
    rw [e]
    linarith
  filter_upwards [nuclearForm_ae_not_nucleus M, E.nuclearForm_ae_greenRep_nucleus,
    ae_greenProjection_of_ae_cellMeasure _ E.column_mem_formDomain_receiver,
    ae_greenProjection_of_ae_cellMeasure _ E.spectatorForm_column,
    ae_greenProjection_of_ae_cellMeasure _ E.ae_forceBound_lt_top]
    with y hnuc hrep hcol hstress hbound
  intro c hsep hyc
  dsimp only
  -- (FB) at the receivers `y + t`, for almost every `t`.
  have hFBt := (measurePreserving_add_left (volume : Measure Phys) y).quasiMeasurePreserving.ae
    hFBE
  have hform : ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      SpectatorFormDomain E (greenProjection (Λ.supercell l hl) y) v →
      ∫⁻ p, ‖E.tagForce (greenProjection (Λ.supercell l hl) y) p.2.2‖ₑ * ‖v p‖ₑ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) < ⊤ →
      Integrable (fun p => dipolePairWeight (Λ.supercell l hl) (a / 4) (y - c)
          (greenProjection (Λ.supercell l hl) y) p.2.2 * ‖v p‖ ^ 2)
          (columnMeasure (Λ.supercell l hl) (spectators M l)) ∧
        dipolePairForm (Λ.supercell l hl) (a / 4) (y - c) (greenProjection (Λ.supercell l hl) y) v
            - max D 5 * (1 + a) / a ^ 2 * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
          E.spectatorForm (greenProjection (Λ.supercell l hl) y) v +
            E.forceForm (greenProjection (Λ.supercell l hl) y) (y - c) v := by
    intro v hv hfin
    have hrecv : ∀ᵐ t : Phys, η t ≠ 0 →
        -(D / a ^ 2) * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v ≤
          E.spectatorForm (greenProjection (Λ.supercell l hl) (y + t)) v := by
      filter_upwards [hFBt] with t ht h0
      obtain ⟨h1, h2⟩ := hη.annular.support t h0
      have hd : ‖t‖ ≤ ‖y + t - c‖ + ‖y - c‖ := by
        have e : t = (y + t - c) - (y - c) := by abel
        calc ‖t‖ = ‖(y + t - c) - (y - c)‖ := by rw [← e]
          _ ≤ ‖y + t - c‖ + ‖y - c‖ := norm_sub_le _ _
      have hu : ‖y + t - c‖ ≤ ‖t‖ + ‖y - c‖ := by
        have e : y + t - c = t + (y - c) := by abel
        rw [e]
        exact norm_add_le _ _
      have r1 : 5 * a / 24 ≤ ‖y + t - c‖ := by linarith
      have r2 : ‖y + t - c‖ ≤ 19 * a / 24 := by linarith
      exact (ht c hsep r1 r2).1 v (spectatorFormDomain_receiver E _ _ v hv)
    obtain ⟨hi, hle⟩ := E.receiverDipole_form_le ha hsep hinj hη hyc hnuc hrep hv hfin hrecv
    refine ⟨hi, ?_⟩
    have hc0 := countForm_nonneg (radialCoreBall (Λ.supercell l hl) c (2 * a)) v
    have := mul_le_mul_of_nonneg_right hconst hc0
    linarith
  refine ⟨fun v hv hF => hform v hv ?_, ?_⟩
  · have h2 := hF.2
    simp only [HasFiniteIntegral, eNorm_mul, eNorm_norm, eNorm_pow] at h2
    exact h2
  · have hcy : c + (y - c) = y := add_sub_cancel c y
    obtain ⟨hi, hle⟩ := hform (E.column (greenProjection (Λ.supercell l hl) y)) (hcol _) hbound
    refine ⟨hi, ?_⟩
    have hd : E.dipolePairDensity c (a / 4) (y - c) =
        dipolePairForm (Λ.supercell l hl) (a / 4) (y - c) (greenProjection (Λ.supercell l hl) y)
          (E.column (greenProjection (Λ.supercell l hl) y)) := by
      unfold GroundCell.dipolePairDensity
      rw [hcy]
    rw [hd, ← hstress]
    exact hle

end ThermalCrystals.Ground

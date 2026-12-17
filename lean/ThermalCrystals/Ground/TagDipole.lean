import ThermalCrystals.Ground.TagSmear
import ThermalCrystals.Ground.SmearDipoleKernel

/-!
# The dipole smear identity for the tag potential

* `tagged_dipole`: (S2) for the tag potential. For a smooth annular smear `η`, a
  separated centre `c`, a tag point `c + x` that is not a nucleus with `‖x‖ + ρ₂ ≤ a`, and a
  spectator configuration with no spectator at the tag `z`,
  `∫ η(y) (3 x·y/|y|²) U(c + x + y) dy = x·F(z) - ∑ₖ P[D_η(x, ·)](z - qₖ) + Z_c D_η(x, x)`,
  where `U` is the tag potential of the raw kernel, `F = E.tagForce` is the tag force on the
  canonical representative, `P` is the periodization and `D_η = smearDipole η` is the dipole
  kernel.

Route. Put `Θ = smearTheta η`, a smooth radial probability supported in the ball of radius `ρ₂`
(`greenSmear_smearTheta`). For `t ∈ (-1, 0]` close to `0` the point `x + t x` satisfies the
hypotheses of (S1) (`tagged_smear` with `Θ`), so the two functions of the displacement `v`

* `L(v) = ∫ Θ(y) U(c + x + v + y) dy`, a convolution of `Θ` with a locally integrable function,
* `R(v) = U_rep(z + v) - ∑ₖ P[K_Θ](qₖ - z - v) + Z_c K_Θ(x + v) - m_Θ/|S|`

agree at `v = t x`. Both are differentiable at `v = 0`: `L` by differentiation of a convolution
against a compactly supported `C¹` function (`HasCompactSupport.hasFDerivAt_convolution_right`;
its derivative in the direction `x` is the dipole average because `∇Θ(y) = -3 η(y) y/|y|²`), and
`R` term by term (the tag force; the periodized kernel `K_Θ` with derivative `D_η`, (T3); oddness
of `D_η`). The two functions agree on a left neighbourhood of `t = 0`, and `Iic 0` is a set of
unique differentiability at `0`, so the directional derivatives agree.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private greenProjection_add greenProjection_zero greenProjection_openQuotient
  from ThermalCrystals.GreenLocalRepresentative
open private add_latticeVector_ne_zero greenProjection_surjective_aux
  from ThermalCrystals.Ground.GreenRepSmear

variable {Λ : Lattice}

/-! ## Projection and periodization helpers -/

/-- If `v ↦ F (θ + greenProjection S v)` has derivative `D` at `0`, then
`v ↦ F (θ - greenProjection S v)` has derivative `-D` at `0`. -/
private theorem tagDipole_hasFDerivAt_sub {S : Lattice} {F : Cell → ℝ} {θ : Cell}
    {D : Phys →L[ℝ] ℝ} (h : HasFDerivAt (fun v : Phys => F (θ + greenProjection S v)) D 0) :
    HasFDerivAt (fun v : Phys => F (θ - greenProjection S v)) (-D) 0 := by
  have h' : HasFDerivAt (fun v : Phys => F (θ + greenProjection S v)) D (-(0 : Phys)) := by
    rwa [neg_zero]
  have hc := h'.comp (0 : Phys) (hasFDerivAt_id (0 : Phys)).fun_neg
  have he : ((fun v : Phys => F (θ + greenProjection S v)) ∘ Neg.neg) =
      fun v : Phys => F (θ - greenProjection S v) := by
    funext v
    simp only [Function.comp, Ground.greenProjection_neg_tsm, sub_eq_add_neg]
  rw [he] at hc
  convert hc using 1
  ext u
  simp

/-- Two kernels that agree off the origin have the same periodization off the pole. -/
private theorem tagDipole_greenPeriodize_congr (S : Lattice) {K₁ K₂ : Phys → ℝ}
    (h : ∀ w, w ≠ 0 → K₁ w = K₂ w) {θ : Cell} (hθ : θ ≠ 0) :
    greenPeriodize S K₁ θ = greenPeriodize S K₂ θ := by
  obtain ⟨y, rfl⟩ := greenProjection_surjective_aux S θ
  rw [greenPeriodize_greenProjection, greenPeriodize_greenProjection]
  exact tsum_congr fun m => h _ (add_latticeVector_ne_zero S hθ m)

/-- The periodization of an odd kernel is odd. -/
private theorem tagDipole_greenPeriodize_neg_of_odd (S : Lattice) {K : Phys → ℝ}
    (hK : ∀ w, K (-w) = -K w) (θ : Cell) :
    greenPeriodize S K (-θ) = -greenPeriodize S K θ := by
  rw [← greenPeriodize_comp_neg]
  simp only [hK]
  unfold greenPeriodize
  exact tsum_neg

/-- The periodization of the zero kernel is zero. -/
private theorem tagDipole_greenPeriodize_zero (S : Lattice) (θ : Cell) :
    greenPeriodize S (fun _ : Phys => (0 : ℝ)) θ = 0 := by
  unfold greenPeriodize
  exact tsum_zero

/-- The dipole kernel in the direction `0` vanishes. -/
private theorem tagDipole_smearDipole_zero_left (η : Phys → ℝ) (w : Phys) :
    smearDipole η 0 w = 0 := by
  simp [smearDipole]

/-! ## Local integrability of the tag potential along the tag displacement -/

/-- For an integrable kernel `G`, the tag potential as a function of the physical tag displacement
`w` is locally integrable. -/
private theorem tagDipole_locallyIntegrable (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : Integrable G μcell) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    LocallyIntegrable (fun w : Phys =>
      tagPotential M l hl G (z + greenProjection (Λ.supercell l hl) w) q) volume := by
  let _ := M.fintypeSite
  have hsub : ∀ θ : Cell, LocallyIntegrable (fun w : Phys =>
      G (θ - greenProjection (Λ.supercell l hl) w)) volume := fun θ =>
    locallyIntegrable_lift_of_cell (Λ.supercell l hl)
      ((hG.comp_sub_left θ).smul_measure ENNReal.ofReal_ne_top)
  have hadd : ∀ θ : Cell, LocallyIntegrable (fun w : Phys =>
      G (θ + greenProjection (Λ.supercell l hl) w)) volume := fun θ =>
    locallyIntegrable_lift_of_cell (Λ.supercell l hl)
      ((hG.comp_add_left θ).smul_measure ENNReal.ofReal_ne_top)
  have h1 : LocallyIntegrable (fun w : Phys => ∑ k : Fin (spectators M l),
      G ((q k).1 - z - greenProjection (Λ.supercell l hl) w)) volume :=
    locallyIntegrable_finsetSum _ fun k _ => hsub _
  have h2 : LocallyIntegrable (fun w : Phys => ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
      M.charge s * G (z - nucleusCell M l hl j s + greenProjection (Λ.supercell l hl) w)) volume :=
    locallyIntegrable_finsetSum _ fun j _ => locallyIntegrable_finsetSum _ fun s _ =>
      (hadd _).smul (M.charge s)
  refine (h1.sub h2).congr (Eventually.of_forall fun w => ?_)
  simp only [Pi.sub_apply]
  unfold tagPotential
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [sub_add_eq_sub_sub]
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by
      rw [add_sub_right_comm]

/-! ## The receiver side: derivative of the smeared average -/

/-- **Derivative of the `Θ`-average.** For a locally integrable `f`, the map
`v ↦ ∫ Θ(y) f(v + y) dy` (`Θ = smearTheta η`) is differentiable at `0`, and its derivative in the
direction `u` is the dipole average `∫ η(y) (3 u·y/|y|²) f(y) dy`. -/
private theorem tagDipole_hasFDerivAt_left {η : Phys → ℝ} {ρ₁ ρ₂ : ℝ}
    (hη : SmoothAnnularSmear η ρ₁ ρ₂) {f : Phys → ℝ} (hf : LocallyIntegrable f volume) :
    ∃ D : Phys →L[ℝ] ℝ, HasFDerivAt (fun v : Phys => ∫ y, smearTheta η y * f (v + y)) D 0 ∧
      ∀ u : Phys, D u = ∫ y, η y * (3 * ⟪u, y⟫_ℝ / ‖y‖ ^ 2) * f y := by
  have hΘ := greenSmear_smearTheta hη
  have hcs : HasCompactSupport (smearTheta η) := hΘ.hasCompactSupport'
  have hc1 : ContDiff ℝ 1 (smearTheta η) := (contDiff_smearTheta hη).of_le (by simp)
  have hconv : (fun v : Phys => ∫ y, smearTheta η y * f (v + y)) =
      convolution f (smearTheta η) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext v
    rw [convolution_mul]
    rw [← integral_add_left_eq_self (μ := (volume : Measure Phys))
      (fun t => f t * smearTheta η (v - t)) v]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [sub_add_cancel_left]
    rw [hΘ.radial (-y) y (norm_neg y), mul_comm]
  refine ⟨_, hconv ▸ hcs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hc1 0,
    fun u => ?_⟩
  rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf (hcs.fderiv ℝ)
    (hc1.continuous_fderiv one_ne_zero) 0 u, convolution_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [zero_sub]
  rw [fderiv_smearTheta_apply hη, hη.green.radial (-y) y (norm_neg y), inner_neg_left, norm_neg,
    real_inner_comm]
  ring

/-! ## The pointwise side: derivative of the right side of (S1) -/

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **Derivative of the right side of (S1) for `Θ`.** Off coincidences and for `x ≠ 0`, the map
`v ↦ U_rep(z + v) - ∑ₖ P[K_Θ](qₖ - (z + v)) + Z K_Θ(x + v) - κ` is differentiable at `0`, and its
derivative in the direction `x` is `F(z) x - ∑ₖ P[D_η(x, ·)](z - qₖ) + Z D_η(x, x)`. -/
private theorem tagDipole_hasFDerivAt_right (E : GroundCell M l hl) {η : Phys → ℝ} {ρ₁ ρ₂ : ℝ}
    (hη : SmoothAnnularSmear η ρ₁ ρ₂) {z : Cell} {q : Fin (spectators M l) → Cell × Fin 2}
    (hq : ∀ k, (q k).1 ≠ z) (hn : ∀ j s, nucleusCell M l hl j s ≠ z) {x : Phys} (hx0 : x ≠ 0)
    (Z κ : ℝ) :
    ∃ D : Phys →L[ℝ] ℝ, HasFDerivAt (fun v : Phys =>
        tagPotential M l hl E.greenRep (z + greenProjection (Λ.supercell l hl) v) q
          - ∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel (smearTheta η))
              ((q k).1 - (z + greenProjection (Λ.supercell l hl) v))
          + Z * smearKernel (smearTheta η) (x + v) - κ) D 0 ∧
      D x = E.tagForce z q x
        - ∑ k, greenPeriodize (Λ.supercell l hl) (smearDipole η x) (z - (q k).1)
        + Z * smearDipole η x x := by
  have hK0 : ∀ w : Phys, ρ₂ ≤ ‖w‖ → smearKernel (smearTheta η) w = 0 :=
    fun w hw => smearKernel_smearTheta_eq_zero hη hw
  have hKd : ∀ w : Phys, w ≠ 0 → DifferentiableAt ℝ (smearKernel (smearTheta η)) w :=
    fun w hw => (smearKernel_smearTheta_fderiv hη hw).1
  have hθ : ∀ k, (q k).1 - z ≠ 0 := fun k => sub_ne_zero.mpr (hq k)
  have hA : HasFDerivAt (fun v : Phys =>
      tagPotential M l hl E.greenRep (z + greenProjection (Λ.supercell l hl) v) q)
      (E.tagForce z q) 0 :=
    (E.tagPotential_differentiableAt hq hn).hasFDerivAt
  have hB : HasFDerivAt (fun v : Phys => ∑ k, greenPeriodize (Λ.supercell l hl)
        (smearKernel (smearTheta η)) ((q k).1 - (z + greenProjection (Λ.supercell l hl) v)))
      (∑ k, -fderiv ℝ (fun v : Phys => greenPeriodize (Λ.supercell l hl)
        (smearKernel (smearTheta η)) ((q k).1 - z + greenProjection (Λ.supercell l hl) v)) 0)
      0 := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    simpa only [sub_add_eq_sub_sub] using tagDipole_hasFDerivAt_sub
      (greenPeriodize_translate_differentiable (Λ.supercell l hl) hK0 hKd (hθ k)).hasFDerivAt
  have hC : HasFDerivAt (fun v : Phys => Z * smearKernel (smearTheta η) (x + v))
      (Z • fderiv ℝ (smearKernel (smearTheta η)) x) 0 := by
    have hK' : HasFDerivAt (smearKernel (smearTheta η))
        (fderiv ℝ (smearKernel (smearTheta η)) x) (x + 0) := by
      rw [add_zero]
      exact (hKd x hx0).hasFDerivAt
    have h1 := hK'.comp (0 : Phys) ((hasFDerivAt_id (0 : Phys)).const_add x)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_mul Z
  refine ⟨_, ((hA.sub hB).add hC).sub_const κ, ?_⟩
  have hk : ∀ k, fderiv ℝ (fun v : Phys => greenPeriodize (Λ.supercell l hl)
      (smearKernel (smearTheta η)) ((q k).1 - z + greenProjection (Λ.supercell l hl) v)) 0 x =
      -greenPeriodize (Λ.supercell l hl) (smearDipole η x) (z - (q k).1) := by
    intro k
    rw [greenPeriodize_translate_fderiv (Λ.supercell l hl) hK0 hKd (hθ k) x,
      tagDipole_greenPeriodize_congr (Λ.supercell l hl)
        (fun w hw => fderiv_smearKernel_smearTheta_apply hη hw x) (hθ k),
      ← neg_sub (q k).1 z,
      tagDipole_greenPeriodize_neg_of_odd (Λ.supercell l hl) (smearDipole_neg hη.annular x),
      neg_neg]
  simp only [sub_apply, add_apply, sum_apply, neg_apply, smul_apply, smul_eq_mul, hk, neg_neg,
    fderiv_smearKernel_smearTheta_apply hη hx0 x]

end Cell

/-! ## Lemma S, part (S2) -/

/-- (S2) at a tag point `c + x` with `x ≠ 0`. -/
private theorem tagged_dipole_of_ne_zero {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (a : ℝ) (hsep : ChartSeparated M c a)
    (ρ₁ ρ₂ : ℝ) (η : Phys → ℝ) (hη : SmoothAnnularSmear η ρ₁ ρ₂) (x : Phys)
    (hx : ‖x‖ + ρ₂ ≤ a) (hnuc : ∀ p, crystalNucleus M p ≠ c + x) (hx0 : x ≠ 0)
    (q : Fin (spectators M l) → Cell × Fin 2)
    (hq : ∀ k, (q k).1 ≠ greenProjection (Λ.supercell l hl) (c + x)) :
    ∫ y, η y * (3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2) *
        tagPotential M l hl E.cell.green (greenProjection (Λ.supercell l hl) (c + x + y)) q =
      E.tagForce (greenProjection (Λ.supercell l hl) (c + x)) q x
        - ∑ k, greenPeriodize (Λ.supercell l hl) (smearDipole η x)
            (greenProjection (Λ.supercell l hl) (c + x) - (q k).1)
        + centreCharge M c * smearDipole η x x := by
  have hproj : ∀ u, greenProjection (Λ.supercell l hl) (c + x + u) =
      greenProjection (Λ.supercell l hl) (c + x) + greenProjection (Λ.supercell l hl) u :=
    fun u => greenProjection_add _ (c + x) u
  have hΘ := greenSmear_smearTheta hη
  have hρ₂ : 0 < ρ₂ := hΘ.radius_pos
  have hf := tagDipole_locallyIntegrable M hl E.cell.green_eq.1
    (greenProjection (Λ.supercell l hl) (c + x)) q
  obtain ⟨DL, hDL, hDLx⟩ := tagDipole_hasFDerivAt_left hη hf
  obtain ⟨DR, hDR, hDRx⟩ := tagDipole_hasFDerivAt_right E hη hq
    (nucleusCell_ne_greenProjection M l hl hnuc) hx0 (centreCharge M c)
    (pointShortMass (smearTheta η) / (Λ.supercell l hl).vol)
  have hsx : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have hφ := (hDL.sub hDR).comp_hasDerivAt_of_eq (0 : ℝ) hsx (zero_smul ℝ x).symm
  -- the two sides agree for `t ∈ (-1, 0]` near `0`, by (S1) at `x + t • x`
  have hev : ∀ᶠ t in 𝓝[≤] (0 : ℝ),
      ((fun v : Phys =>
        (∫ y, smearTheta η y * tagPotential M l hl E.cell.green
          (greenProjection (Λ.supercell l hl) (c + x) +
            greenProjection (Λ.supercell l hl) (v + y)) q)
        - (tagPotential M l hl E.greenRep
            (greenProjection (Λ.supercell l hl) (c + x) + greenProjection (Λ.supercell l hl) v) q
          - ∑ k, greenPeriodize (Λ.supercell l hl) (smearKernel (smearTheta η))
              ((q k).1 - (greenProjection (Λ.supercell l hl) (c + x) +
                greenProjection (Λ.supercell l hl) v))
          + centreCharge M c * smearKernel (smearTheta η) (x + v)
          - pointShortMass (smearTheta η) / (Λ.supercell l hl).vol)) ∘
        fun t : ℝ => t • x) t = (fun _ : ℝ => (0 : ℝ)) t := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), -1 < t := Ioi_mem_nhds (by norm_num)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k,
        greenProjection (Λ.supercell l hl) (c + (x + t • x)) ≠ (q k).1 := by
      refine eventually_all.mpr fun k => ?_
      have hcont : ContinuousAt (fun t : ℝ => greenProjection (Λ.supercell l hl) (c + (x + t • x)))
          0 :=
        ((greenProjection_openQuotient (Λ.supercell l hl)).continuous.comp
          (continuous_const.add (continuous_const.add (continuous_id.smul continuous_const)))
          ).continuousAt
      refine hcont.eventually_ne ?_
      rw [zero_smul, add_zero]
      exact (hq k).symm
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with t ht1 ht2 ht3
    have ht3' : t ≤ 0 := ht3
    have hpos : 0 < 1 + t := by linarith
    have hxt : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
    have hnorm : ‖x + t • x‖ ≤ ‖x‖ := by
      rw [hxt, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      have := norm_nonneg x
      nlinarith
    have hx' : ‖x + t • x‖ + ρ₂ ≤ a := by linarith
    have hx'0 : x + t • x ≠ 0 := by
      rw [hxt]
      exact smul_ne_zero hpos.ne' hx0
    have hnuc' : ∀ p, crystalNucleus M p ≠ c + (x + t • x) :=
      hsep.crystalNucleus_ne hx'0 (by linarith)
    have hts := tagged_smear E c a hsep ρ₂ (smearTheta η) hΘ (x + t • x) hx' hnuc' q
      fun k h => ht2 k h.symm
    have e2 : c + (x + t • x) = c + x + t • x := (add_assoc c x (t • x)).symm
    rw [e2] at hts
    simp only [add_assoc (c + x) (t • x), hproj] at hts
    simp only [Function.comp]
    rw [hts]
    ring
  have hzero : (DL - DR) x = 0 := by
    have h2 := (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin (mem_Iic.mpr le_rfl))
    exact (uniqueDiffWithinAt_Iic 0).eq_deriv _ hφ.hasDerivWithinAt h2
  rw [sub_apply, sub_eq_zero, hDLx x, hDRx] at hzero
  rw [← hzero]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hproj]

/-- **(S2) for the tag potential**, with the left side `x·∇(Θ ∗ U)(x)`
written as the dipole average `∫ η(y) (3 x·y/|y|²) U(x + y) dy`. The left side averages the raw
kernel over receivers; the right side uses the canonical representative through the tag force
`E.tagForce`. It holds for every tag point `c + x` that is not a nucleus and every spectator
configuration with no spectator at the tag, at every supercell size. -/
theorem tagged_dipole {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (a : ℝ) (hsep : ChartSeparated M c a)
    (ρ₁ ρ₂ : ℝ) (η : Phys → ℝ) (hη : SmoothAnnularSmear η ρ₁ ρ₂) (x : Phys)
    (hx : ‖x‖ + ρ₂ ≤ a) (hnuc : ∀ p, crystalNucleus M p ≠ c + x) :
    let S := Λ.supercell l hl
    let z := greenProjection S (c + x)
    ∀ q : Fin (spectators M l) → Cell × Fin 2, (∀ k, (q k).1 ≠ z) →
      ∫ y, η y * (3 * ⟪x, y⟫_ℝ / ‖y‖ ^ 2) *
          tagPotential M l hl E.cell.green (greenProjection S (c + x + y)) q =
        E.tagForce z q x
          - ∑ k, greenPeriodize S (smearDipole η x) (z - (q k).1)
          + centreCharge M c * smearDipole η x x := by
  intro S z q hq
  by_cases hx0 : x = 0
  · subst hx0
    have hD : smearDipole η 0 = fun _ => 0 := funext (tagDipole_smearDipole_zero_left η)
    simp only [inner_zero_left, mul_zero, zero_div, zero_mul, integral_zero, map_zero, hD,
      tagDipole_greenPeriodize_zero, Finset.sum_const_zero, sub_zero, add_zero]
  · exact tagged_dipole_of_ne_zero E c a hsep ρ₁ ρ₂ η hη x hx hnuc hx0 q hq

end ThermalCrystals.Ground

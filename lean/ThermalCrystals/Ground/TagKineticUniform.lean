import ThermalCrystals.Ground.GaussTails
import ThermalCrystals.Ground.GroundFoldedDensity
import ThermalCrystals.Ground.ColumnDensityAe
import ThermalCrystals.Ground.EmptyShellColumn
import ThermalCrystals.Ground.ColdPhysicalLimit
import ThermalCrystals.SharedTaggedHessianIntensive

/-!
# Sequence objects of the frequency ceiling and the uniform tag kinetic energy

* `GroundUniformTagKinetic M`: the tag kinetic energy per primitive cell,
  `GroundCell.cellKinetic`, is bounded uniformly for all large supercells.
* `GroundCell.cellKinetic_le_tagHessian`: for every ground cell,
  `cellKinetic ≤ (3/2) M.q + ½ ∑ₜ tagHessianCost t`. Proof: per level and per tag direction,
  `p² ≤ ½ + ½ p⁴` termwise on the Fourier side gives `‖∂_{i,a} ψ‖² ≤ ½ ‖ψ‖² + ½ ‖∂²_{i,a} ψ‖²`
  (`hardySectorGradient_sq_le`); antisymmetry makes the tagged second derivatives of all slots
  equal (`PhysicalSpectator.tagged_second_norm_eq`), so `N` times the tag slot is the trace over
  all slots; the ensemble weights sum to one. No premise beyond the ground cell is used.
* `groundUniformTagKinetic_of_tagHessian`: the uniform tagged Hessian gives the uniform tag
  kinetic energy. `groundUniformTagKinetic_physical`: the uniform tag kinetic energy holds for
  every neutral motif, since the uniform tagged Hessian does
  (`groundRowInputs_of_physical_count`, `groundCountExpMoment_physical`).
* `densityGaussMass`: the Gaussian mass of a density on the primitive cell about a physical
  centre. `gaussMass_eq_density`: for `E.IsDensity u` and `r > 0` the Gaussian mass of the
  tagged column equals the Gaussian mass of `u`. It uses
  `l • greenProjection (Λ.supercell l hl) y = greenProjection Λ y`
  (`greenProjection_supercell_nsmul`).
* `GroundSequence.Anchored`, `GroundSequence.mass`, `GroundSequence.freq`, the anchor hypothesis,
  the Gaussian mass and the Gaussian frequency along a ground sequence; their behaviour under
  `GroundSequence.subsequence`; positivity and monotonicity of the mass; monotonicity of
  `Anchored` in the radius; monotonicity of `densityGaussMass` in nonnegative densities and in the
  radius.
* `ball_mass_le_densityGaussMass`, `GroundSequence.Anchored.mass_lower`: the Gaussian mass
  dominates `exp(-ρ²/(2r²))` times the mass of the ball `B_ρ(c)`, so an anchored sequence has
  Gaussian mass eventually at least `m₀ exp(-ρ²/(2r²))` at every radius.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-! ## The tag kinetic energy from the tagged Hessian -/

/-- **One tag direction.** On the physical `H²` domain,
`‖∂_{i,a} u‖² ≤ ½ ‖u‖² + ½ ‖∂²_{i,a} u‖²`: termwise `p² ≤ ½ + ½ p⁴` on the Fourier side. -/
theorem hardySectorGradient_sq_le (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) (i : Fin N) (a : Fin 3) :
    ‖hardySectorGradient S u i a‖ ^ 2 ≤ ‖u‖ ^ 2 / 2 + ‖WardPilot.second S u i a‖ ^ 2 / 2 := by
  let c (p : SectorSpin N × SectorFreq N) := ‖sectorCoeff S u p.1 p.2‖
  let k (p : SectorSpin N × SectorFreq N) := S.momentum 0 (p.2 i) a
  have grad : HasSum (fun p => k p ^ 2 * c p ^ 2) (‖hardySectorGradient S u i a‖ ^ 2) := by
    refine (diagonal_mass S (hardySectorGradient S u i a)).congr_fun fun p => ?_
    rw [sectorCoeff_hardySectorGradient S u hu.memH1]
    simp only [sectorGradFactor, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, k, c]
  have sec : HasSum (fun p => k p ^ 4 * c p ^ 2) (‖WardPilot.second S u i a‖ ^ 2) := by
    refine (diagonal_mass S (WardPilot.second S u i a)).congr_fun fun p => ?_
    rw [GateKinetic.second_coefficient S u hu]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, k, c]
    ring
  refine hasSum_le (fun p => ?_) grad (((diagonal_mass S u).div_const 2).add (sec.div_const 2))
  nlinarith [mul_nonneg (sq_nonneg (c p)) (sq_nonneg (k p ^ 2 - 1))]

/-- **One fermionic level.** `N` times the squared tag gradient of slot `i` is at most
`(3/2) N ‖u‖²` plus half the diagonal Cartesian Hessian trace over all slots. -/
theorem tag_gradient_le_mass_hessian (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) (alt : u ∈ FermionSpace S N) (i : Fin N) :
    (N : ℝ) * ∑ a : Fin 3, ‖hardySectorGradient S u i a‖ ^ 2 ≤
      3 / 2 * N * ‖u‖ ^ 2 + 1 / 2 * ∑ j : Fin N, ∑ a : Fin 3, ‖WardPilot.second S u j a‖ ^ 2 := by
  have hsym : ∑ j : Fin N, ∑ a : Fin 3, ‖WardPilot.second S u j a‖ ^ 2 =
      N * ∑ a : Fin 3, ‖WardPilot.second S u i a‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      PhysicalSpectator.tagged_second_norm_eq S u hu alt j i a]
    simp
  have hone : ∑ a : Fin 3, ‖hardySectorGradient S u i a‖ ^ 2 ≤
      3 / 2 * ‖u‖ ^ 2 + 1 / 2 * ∑ a : Fin 3, ‖WardPilot.second S u i a‖ ^ 2 := by
    have h0 := hardySectorGradient_sq_le S u hu i 0
    have h1 := hardySectorGradient_sq_le S u hu i 1
    have h2 := hardySectorGradient_sq_le S u hu i 2
    simp only [Fin.sum_univ_three]
    linarith
  calc
    (N : ℝ) * ∑ a : Fin 3, ‖hardySectorGradient S u i a‖ ^ 2 ≤
        N * (3 / 2 * ‖u‖ ^ 2 + 1 / 2 * ∑ a : Fin 3, ‖WardPilot.second S u i a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg N)
    _ = _ := by rw [hsym]; ring

namespace GroundCell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The level bound in the normalization of `lintegral_columnGrad` and `tagHessianCost`. -/
private theorem level_kinetic_le (E : GroundCell M l hl) (k : ℕ) :
    ((l : ℝ) ^ 3)⁻¹ * ((M.q * l ^ 3 : ℕ) * (E.weight k * (2 * E.levelTagKinetic k))) ≤
      3 / 2 * M.q * E.weight k + 1 / 2 * E.tagHessianCost k := by
  have h2 := tagGradient_normSq (Λ.supercell l hl) (tagSlot (particles_succ M hl)) (E.cell.graph k)
  have hb := tag_gradient_le_mass_hessian (Λ.supercell l hl) (E.cell.ψ k) (E.cell.graph k)
    (E.member_fermion k) (tagSlot (particles_succ M hl))
  rw [E.cell.ortho.norm_eq_one k, one_pow, mul_one] at hb
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hc : 0 ≤ ((l : ℝ) ^ 3)⁻¹ * E.weight k :=
    mul_nonneg (inv_nonneg.2 (pow_nonneg hl0.le 3)) (E.weight_nonneg k)
  have key := mul_le_mul_of_nonneg_left hb hc
  rw [levelTagKinetic, ← h2]
  calc
    _ = ((l : ℝ) ^ 3)⁻¹ * E.weight k * ((M.q * l ^ 3 : ℕ) *
        ∑ a : Fin 3, ‖hardySectorGradient (Λ.supercell l hl) (E.cell.ψ k)
          (tagSlot (particles_succ M hl)) a‖ ^ 2) := by ring
    _ ≤ _ := key
    _ = _ := by
      unfold tagHessianCost
      push_cast
      field_simp

/-- **Per-cell tag kinetic bound.** For every ground cell, the tag kinetic energy per
primitive cell is at most `(3/2) M.q` plus half the intensive tagged Hessian trace. -/
theorem cellKinetic_le_tagHessian (E : GroundCell M l hl) :
    E.cellKinetic ≤ 3 / 2 * M.q + 1 / 2 * ∑' t, E.tagHessianCost t := by
  let g : ℕ → ℝ := fun k => 3 / 2 * M.q * E.weight k + 1 / 2 * E.tagHessianCost k
  have g0 (k : ℕ) : 0 ≤ g k :=
    add_nonneg (mul_nonneg (by positivity) (E.weight_nonneg k))
      (mul_nonneg (by norm_num) (E.tagHessianCost_nonneg k))
  have gs : HasSum g (3 / 2 * M.q + 1 / 2 * ∑' t, E.tagHessianCost t) := by
    have h := (E.weight_sum.mul_left (3 / 2 * (M.q : ℝ))).add
      (E.tagHessianCost_summable.hasSum.mul_left (1 / 2))
    rwa [mul_one] at h
  have hle : ENNReal.ofReal E.cellKinetic ≤ ENNReal.ofReal (∑' k, g k) := by
    rw [← E.kinetic_tile_mass, E.lintegral_columnGrad,
      ENNReal.ofReal_tsum_of_nonneg g0 gs.summable, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k => ?_
    rw [← ENNReal.ofReal_mul (E.weight_nonneg k), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (E.level_kinetic_le k)
  rw [← gs.tsum_eq]
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg g0)).1 hle

end GroundCell

/-! ## Definitions of the sequence objects -/

/-- **Uniform per-cell tag kinetic energy.** Needed by the tails of `frequency_derivative_lower` along a sequence. It
follows from
`GroundUniformTaggedHessian M` by interpolation. -/
def GroundUniformTagKinetic (M : NeutralMotif Λ) : Prop :=
  ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl), E.cellKinetic ≤ K

/-- The Gaussian mass of a density on the primitive cell about the physical centre `c`. -/
def densityGaussMass (Λ : Lattice) (u : Cell → ℝ) (c : Phys) (r : ℝ) : ℝ :=
  ∫ x : Phys, gaussKernel r x * u (greenProjection Λ (c + x))

section Sequence

variable {M : NeutralMotif Λ}

/-- **Anchor hypothesis** of the frequency theorem at the centre `c` (10): the densities of the sequence eventually keep mass at least `m₀` on the physical ball
`B_ρ(c)`. -/
def GroundSequence.Anchored (G : GroundSequence M) (c : Phys) (ρ : ℝ) : Prop :=
  ∃ m₀ > (0 : ℝ), ∀ᶠ j in atTop,
    m₀ ≤ ∫ x in ball c ρ, G.density j (greenProjection Λ x)

/-- The Gaussian mass `M_j(r)` of the `j`-th ensemble about `c`. -/
def GroundSequence.mass (G : GroundSequence M) (c : Phys) (j : ℕ) (r : ℝ) : ℝ :=
  ((G.ensemble j).gaussMass c r).toReal

/-- The Gaussian frequency `N_j(r)` of the `j`-th ensemble about `c`. -/
def GroundSequence.freq (G : GroundSequence M) (c : Phys) (j : ℕ) (r : ℝ) : ℝ :=
  frequency (G.mass c j) r

end Sequence

/-! ## The uniform tag kinetic energy -/

/-- **Third premise.** The uniform tagged Hessian bounds the tag kinetic energy per
primitive cell uniformly: `cellKinetic ≤ (3/2) M.q + H/2` for all large supercells. -/
theorem groundUniformTagKinetic_of_tagHessian {Λ : Lattice} (M : NeutralMotif Λ)
    (hH : GroundUniformTaggedHessian M) : GroundUniformTagKinetic M := by
  obtain ⟨H, hev⟩ := hH
  refine ⟨3 / 2 * M.q + 1 / 2 * H, hev.mono fun l hall hl E => ?_⟩
  obtain ⟨-, hb⟩ := hall hl E
  have h := E.cellKinetic_le_tagHessian
  linarith

/-- The uniform tag kinetic energy holds for every neutral motif: the uniform tagged Hessian is
one of the physical row inputs (`groundRowInputs_of_physical_count`). -/
theorem groundUniformTagKinetic_physical {Λ : Lattice} (M : NeutralMotif Λ) :
    GroundUniformTagKinetic M :=
  groundUniformTagKinetic_of_tagHessian M
    (groundRowInputs_of_physical_count (groundCountExpMoment_physical M)).2.2.1

/-- Along a ground sequence the tag kinetic energies per primitive cell are eventually
bounded. -/
theorem GroundUniformTagKinetic.eventually_sequence {M : NeutralMotif Λ}
    (h : GroundUniformTagKinetic M) (G : GroundSequence M) :
    ∃ K : ℝ, ∀ᶠ j in atTop, (G.ensemble j).cellKinetic ≤ K := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, (G.size_tendsto.eventually hK).mono fun j hj => hj (G.size_pos j) (G.ensemble j)⟩

/-! ## The density bridge -/

/-- Folding the supercell projection by the number of primitive cells along each axis gives
the primitive projection. -/
theorem greenProjection_supercell_nsmul (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (y : Phys) :
    l • greenProjection (Λ.supercell l hl) y = greenProjection Λ y := by
  have h := toCoord_supercell_fromCoord Λ l hl (toCoord (Λ.supercell l hl) y)
  rw [fromCoord_toCoord] at h
  change l • toCell (toCoord (Λ.supercell l hl) y) = toCell (toCoord Λ y)
  rw [fold_toCell, h]

/-- The Gaussian integrand of a continuous density on the primitive cell is integrable. -/
theorem integrable_gaussKernel_mul_density {u : Cell → ℝ} (hu : Continuous u) (c : Phys)
    {r : ℝ} (hr : 0 < r) :
    Integrable fun x : Phys => gaussKernel r x * u (greenProjection Λ (c + x)) := by
  have hmeas : Measurable fun x : Phys => u (greenProjection Λ (c + x)) :=
    hu.measurable.comp ((measurable_liftId Λ).comp (measurable_const_add c))
  exact (integrable_gaussKernel hr).mul_bdd hmeas.aestronglyMeasurable
    (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm (⟨u, hu⟩ : C(Cell, ℝ)) _)

/-- **Density bridge.** The Gaussian mass of the tagged column is the Gaussian mass of the
continuous density (`IsDensity.column_ae` and `greenProjection_supercell_nsmul`). -/
theorem gaussMass_eq_density {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (u : Cell → ℝ) (hu : E.IsDensity u) (c : Phys) (r : ℝ)
    (hr : 0 < r) : (E.gaussMass c r).toReal = densityGaussMass Λ u c r := by
  have hcol : ∀ᵐ y : Phys,
      ‖E.column (greenProjection (Λ.supercell l hl) y)‖ ^ 2 = u (greenProjection Λ y) := by
    filter_upwards [ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl) hu.column_ae]
      with y hy
    rw [hy, greenProjection_supercell_nsmul]
  have hshift := (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
    hcol
  rw [densityGaussMass, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (gaussKernel_pos r x).le (hu.2.1 _))
    (integrable_gaussKernel_mul_density hu.1 c hr).aestronglyMeasurable, GroundCell.gaussMass]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hshift] with x hx
  rw [ENNReal.ofReal_mul (gaussKernel_pos r x).le, ← hx, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]
  rfl

section Sequence

variable {M : NeutralMotif Λ}

/-- The density bridge along a ground sequence. -/
theorem GroundSequence.mass_eq_density (G : GroundSequence M) (c : Phys) (j : ℕ) {r : ℝ}
    (hr : 0 < r) : G.mass c j r = densityGaussMass Λ (G.density j) c r :=
  gaussMass_eq_density (G.ensemble j) (G.density j) (G.isDensity j) c r hr

/-- The frequency along a ground sequence is the frequency of the Gaussian mass of the
density. -/
theorem GroundSequence.freq_eq_density (G : GroundSequence M) (c : Phys) (j : ℕ) {r : ℝ}
    (hr : 0 < r) : G.freq c j r = frequency (densityGaussMass Λ (G.density j) c) r := by
  have h : (fun s => Real.log (G.mass c j s / s ^ 3)) =ᶠ[𝓝 r]
      fun s => Real.log (densityGaussMass Λ (G.density j) c s / s ^ 3) :=
    eventually_of_mem (Ioi_mem_nhds hr) fun s hs => by
      beta_reduce
      rw [G.mass_eq_density c j hs]
  rw [GroundSequence.freq, frequency, frequency, h.deriv_eq]

/-- The Gaussian mass along a ground sequence is positive at every positive radius. -/
theorem GroundSequence.mass_pos (G : GroundSequence M) (c : Phys) (j : ℕ) {r : ℝ}
    (hr : 0 < r) : 0 < G.mass c j r :=
  ENNReal.toReal_pos ((G.ensemble j).gaussMass_pos c r).ne'
    ((G.ensemble j).gaussMass_lt_top c hr).ne

/-! ## Subsequences -/

/-- The Gaussian mass of a subsequence is the mass of the sequence at the reindexed `j`. -/
@[simp] theorem GroundSequence.subsequence_mass (G : GroundSequence M) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (c : Phys) (j : ℕ) (r : ℝ) :
    (G.subsequence φ hφ).mass c j r = G.mass c (φ j) r := rfl

/-- The frequency of a subsequence is the frequency of the sequence at the reindexed `j`. -/
@[simp] theorem GroundSequence.subsequence_freq (G : GroundSequence M) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (c : Phys) (j : ℕ) (r : ℝ) :
    (G.subsequence φ hφ).freq c j r = G.freq c (φ j) r := rfl

/-! ## Monotonicity -/

end Sequence

/-- The Gaussian mass of a continuous nonnegative density is nondecreasing in the radius. -/
theorem densityGaussMass_mono_radius {u : Cell → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (c : Phys) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    densityGaussMass Λ u c r ≤ densityGaussMass Λ u c s :=
  integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (gaussKernel_pos r x).le (hu0 _))
    (integrable_gaussKernel_mul_density hu c (hr.trans_le hrs))
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (gaussKernel_mono hr hrs x) (hu0 _))

/-- **Ball mass under the Gaussian mass.** For a continuous nonnegative density,
`exp(-ρ²/(2r²)) ∫_{B_ρ(c)} u ≤ densityGaussMass Λ u c r`. -/
theorem ball_mass_le_densityGaussMass {u : Cell → ℝ} (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x)
    (c : Phys) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    Real.exp (-(ρ ^ 2) / (2 * r ^ 2)) * ∫ x in ball c ρ, u (greenProjection Λ x) ≤
      densityGaussMass Λ u c r := by
  let P : Set Phys := (fun x : Phys => c + x) ⁻¹' ball c ρ
  have hP : MeasurableSet P := measurableSet_ball.preimage (measurable_const_add c)
  have hint := integrable_gaussKernel_mul_density (Λ := Λ) hu c hr
  have hchange : ∫ x in P, u (greenProjection Λ (c + x)) =
      ∫ y in ball c ρ, u (greenProjection Λ y) :=
    (measurePreserving_add_left volume c).setIntegral_preimage_emb
      (measurableEmbedding_addLeft c) (fun y => u (greenProjection Λ y)) (ball c ρ)
  have hker (x : Phys) (hx : x ∈ P) :
      Real.exp (-(ρ ^ 2) / (2 * r ^ 2)) ≤ gaussKernel r x := by
    have hlt : ‖x‖ < ρ := by
      have h : dist (c + x) c < ρ := hx
      rwa [dist_eq_norm, add_sub_cancel_left] at h
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hlt.le 2) (by positivity)
  calc
    _ = ∫ x in P, Real.exp (-(ρ ^ 2) / (2 * r ^ 2)) * u (greenProjection Λ (c + x)) := by
      rw [integral_const_mul, hchange]
    _ ≤ ∫ x in P, gaussKernel r x * u (greenProjection Λ (c + x)) :=
      integral_mono_of_nonneg
        (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (hu0 _)) hint.integrableOn
        (ae_restrict_of_forall_mem hP fun x hx => mul_le_mul_of_nonneg_right (hker x hx) (hu0 _))
    _ ≤ densityGaussMass Λ u c r :=
      setIntegral_le_integral hint
        (ae_of_all _ fun x => mul_nonneg (gaussKernel_pos r x).le (hu0 _))

/-- **Anchor lower bound.** Along an anchored sequence the Gaussian mass is eventually at least
`m₀ exp(-ρ²/(2r²))` at every positive radius. -/
theorem GroundSequence.Anchored.mass_lower {M : NeutralMotif Λ} {G : GroundSequence M}
    {c : Phys} {ρ : ℝ} (h : G.Anchored c ρ) :
    ∃ m₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ r, 0 < r →
      m₀ * Real.exp (-(ρ ^ 2) / (2 * r ^ 2)) ≤ G.mass c j r := by
  obtain ⟨m₀, hm₀, hev⟩ := h
  refine ⟨m₀, hm₀, hev.mono fun j hj r hr => ?_⟩
  rw [G.mass_eq_density c j hr, mul_comm]
  exact (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le).trans
    (ball_mass_le_densityGaussMass (G.isDensity j).1 (G.isDensity j).2.1 c hr ρ)

end ThermalCrystals.Ground

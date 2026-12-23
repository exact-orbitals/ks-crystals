module

public import ThermalCrystals.EigenBlockBasis
public import ThermalCrystals.StateMixture
public import ThermalCrystals.Ground.GroundDensity

/-!
# Averaging a mixture of ground states over the primitive translations

The average of a mixture of ground states over the `l³` primitive translations of the supercell is
again a mixture of ground states. It is invariant under these translations, and its folded density
is that of the given mixture. So every density limit of ground states is a limit of invariant
mixtures. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting ClampedCopies

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- Two mixtures with finitely many weights have the same folded density if the density of the first
is the average of the density of the second over the primitive translations. -/
private theorem primitiveMeasure_eq_of_average {β : ℝ} (E E' : StateMixture M β l hl) {J : Finset ℕ}
    (off : ∀ n ∉ J, E.weight n = 0) (off' : ∀ n ∉ J, E'.weight n = 0)
    (average : ∀ᵐ x ∂fermionConfigMeasure S N, ∑ n ∈ J, E'.weight n * ‖E'.ψ n x‖^2 =
      ((l : ℝ)^3)⁻¹ * ∑ j : Fin 3 → Fin l,
        ∑ n ∈ J, E.weight n * ‖E.ψ n (translateConfig (copyPoint l j) x)‖^2) :
    E'.primitiveMeasure = E.primitiveMeasure := by
  let μ := fermionConfigMeasure S N
  let D (x : SectorConfig N) := ∑ n ∈ J, E.weight n * ‖E.ψ n x‖^2
  have hD : Measurable fun x => ENNReal.ofReal (D x) :=
    (Finset.measurable_fun_sum _ fun n _ =>
      ((Lp.stronglyMeasurable (E.ψ n)).measurable.norm.pow_const 2).const_mul _).ennreal_ofReal
  have D0 (x : SectorConfig N) : 0 ≤ D x :=
    Finset.sum_nonneg fun n _ => mul_nonneg (E.weight_nonneg n) (sq_nonneg _)
  have hl0 : (0 : ℝ) < (l : ℝ)^3 := pow_pos (Nat.cast_pos.2 hl) 3
  have key (F : SectorConfig N → ℝ≥0∞) (hF : Measurable F)
      (inv : ∀ (j : Fin 3 → Fin l) x, F (translateConfig (copyPoint l j) x) = F x) :
      ∫⁻ x, F x ∂E'.configurationLaw = ∫⁻ x, F x ∂E.configurationLaw := by
    have hDF : Measurable fun x => ENNReal.ofReal (D x) * F x := hD.mul hF
    have move (j : Fin 3 → Fin l) :
        ∫⁻ x, ENNReal.ofReal (D (translateConfig (copyPoint l j) x)) * F x ∂μ =
          ∫⁻ x, ENNReal.ofReal (D x) * F x ∂μ := by
      rw [← (translateConfig_preserving S (copyPoint l j)).lintegral_comp hDF]
      exact lintegral_congr fun x => by rw [inv]
    rw [E'.lintegral_of_finite off' F hF, E.lintegral_of_finite off F hF]
    calc
      _ = ∫⁻ x, ENNReal.ofReal ((l : ℝ)^3)⁻¹ * ∑ j : Fin 3 → Fin l,
          ENNReal.ofReal (D (translateConfig (copyPoint l j) x)) * F x ∂μ := by
        refine lintegral_congr_ae (average.mono fun x hx => ?_)
        dsimp only
        rw [hx, ENNReal.ofReal_mul (inv_nonneg.2 hl0.le),
          ENNReal.ofReal_sum_of_nonneg fun j _ => D0 _, mul_assoc, Finset.sum_mul]
      _ = ENNReal.ofReal ((l : ℝ)^3)⁻¹ * ∑ _j : Fin 3 → Fin l, ∫⁻ x, ENNReal.ofReal (D x) * F x ∂μ := by
        have hm (j : Fin 3 → Fin l) :
            Measurable fun x => ENNReal.ofReal (D (translateConfig (copyPoint l j) x)) * F x :=
          (hD.comp (translateConfig_preserving S (copyPoint l j)).measurable).mul hF
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => hm j),
          lintegral_finsetSum _ fun j _ => hm j]
        simp only [move]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos hl0, ENNReal.ofReal_pow (Nat.cast_nonneg l),
          ENNReal.ofReal_natCast, Nat.cast_pow, ENNReal.inv_mul_cancel, one_mul]
        · exact pow_ne_zero 3 (Nat.cast_ne_zero.2 (by omega))
        · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top l)
  have fold (i : Fin N) : Measurable fun x : SectorConfig N => l • (x i).1 := by fun_prop
  refine Measure.ext fun A hA => ?_
  simp only [StateMixture.primitiveMeasure, smul_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply (fold i) hA, Measure.map_apply (fold i) hA,
    ← lintegral_indicator_one (fold i hA), ← lintegral_indicator_one (fold i hA)]
  refine key _ (measurable_one.indicator (fold i hA)) fun j x => ?_
  exact congrArg (A.indicator fun _ => (1 : ℝ≥0∞)) (show l • ((x i).1 + copyPoint l j) = l • (x i).1 by
    rw [nsmul_add, show l • copyPoint l j = 0 from copy_mem l hl j, add_zero])

/-- **Averaging over the primitive translations.** Every mixture of ground states has the same
folded density as a mixture of ground states that is invariant under the primitive translations. -/
theorem GroundMixture.exists_invariant (E : GroundMixture M l hl) :
    ∃ E' : GroundCell M l hl, E'.primitiveMeasure = E.primitiveMeasure := by
  classical
  let B := E.toGibbsCell
  obtain ⟨n₀, hn₀⟩ := E.toStateMixture.exists_weighted
  let e := B.levels.energy n₀
  let J := B.energyBlock e
  have off (n : ℕ) (hn : n ∉ J) : E.weight n = 0 := by
    by_contra h
    exact hn ((B.mem_energyBlock e n).2 (le_antisymm (E.ground n h n₀) (E.ground n₀ hn₀ n)))
  have sumE : ∑ n ∈ J, E.weight n = 1 :=
    (hasSum_sum_of_ne_finset_zero off).unique E.weight_sum
  have hl0 : ((l : ℝ)^3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (by omega))
  have ht (j : Fin 3 → Fin l) : l • copyPoint l j = 0 := copy_mem l hl j
  let v (a : (Fin 3 → Fin l) × J) : B.blockSpace e :=
    ⟨spatialTranslate S (copyPoint l a.1) (B.ψ a.2), B.translate_mem_blockSpace e (ht a.1) a.2.2⟩
  let c (a : (Fin 3 → Fin l) × J) : ℝ := ((l : ℝ)^3)⁻¹ * E.weight a.2
  obtain ⟨u, w, form⟩ := exists_orthonormalBasis_diagonal (B.blockBasis e) Finset.univ c v
  -- the weights of the new eigenvectors
  have hw (i : J) : w i = ∑ a, c a * ‖⟪v a, u i⟫_ℂ‖^2 := by
    rw [← form (u i), Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => by
      rw [u.inner_eq_zero hk]; simp]
    simp
  have w0 (i : J) : 0 ≤ w i := hw i ▸ Finset.sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (by positivity) (E.weight_nonneg _)) (sq_nonneg _)
  have w1 : ∑ i, w i = 1 := by
    have norm (a : (Fin 3 → Fin l) × J) : ‖v a‖ = 1 :=
      ((spatialTranslate S _).norm_map _).trans (B.ortho.1 _)
    simp only [hw]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, u.sum_sq_norm_inner_left, norm, one_pow, mul_one, c]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_coe_sort J E.weight, sumE, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact inv_mul_cancel₀ hl0
  -- the quadratic form of the average
  have formL (f : SpaceSpinL2 S N) : ∑ i, w i * ‖⟪(u i : SpaceSpinL2 S N), f⟫_ℂ‖^2 =
      ((l : ℝ)^3)⁻¹ * ∑ j : Fin 3 → Fin l, ∑ n ∈ J,
        E.weight n * ‖⟪spatialTranslate S (copyPoint l j) (B.ψ n), f⟫_ℂ‖^2 := by
    have : FiniteDimensional ℂ (B.blockSpace e) :=
      (B.blockBasis e).toBasis.finiteDimensional_of_finite
    have h := form ((B.blockSpace e).orthogonalProjectionOnto f)
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h
    rw [h, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun n _ => mul_assoc _ _ _
  let B' := B.changeBlock e u
  have new (i : J) : B'.ψ i = u i := B.changeBlock_of_mem e u i
  let w' (n : ℕ) : ℝ := if h : n ∈ J then w ⟨n, h⟩ else 0
  have w'new (i : J) : w' i = w i := dite_eq_left i.2
  have off' (n : ℕ) (hn : n ∉ J) : w' n = 0 := dite_eq_right hn
  let E' : GroundCell M l hl :=
    { toGibbsCell := B'
      unrestricted := E.unrestricted
      weight := w'
      weight_nonneg := fun n => by
        by_cases hn : n ∈ J
        · exact w'new ⟨n, hn⟩ ▸ w0 ⟨n, hn⟩
        · exact (off' n hn).ge
      weight_sum := by
        have h : ∑ n ∈ J, w' n = 1 := by
          rw [← Finset.sum_coe_sort J, ← w1]
          exact Finset.sum_congr rfl fun i _ => w'new i
        exact h ▸ hasSum_sum_of_ne_finset_zero off'
      ground := fun n hn m => by
        have hJ : n ∈ J := by
          by_contra h
          exact hn (off' n h)
        exact ((B.mem_energyBlock e n).1 hJ).trans_le (E.ground n₀ hn₀ m)
      invariant := fun t h0 f => by
        have fin (g : SpaceSpinL2 S N) : ∑' n, w' n * ‖⟪B'.ψ n, g⟫_ℂ‖^2 =
            ∑ i, w i * ‖⟪(u i : SpaceSpinL2 S N), g⟫_ℂ‖^2 := by
          rw [tsum_eq_sum fun n hn => by rw [off' n hn, zero_mul], ← Finset.sum_coe_sort J]
          exact Finset.sum_congr rfl fun i _ => by rw [new, w'new]
        rw [fin, fin, formL, formL]
        congr 1
        let G (z : Cell) : ℝ := ∑ n ∈ J, E.weight n * ‖⟪spatialTranslate S (-z) (B.ψ n), f⟫_ℂ‖^2
        have h := sum_translate l hl G t h0 0 0
        simp only [zero_add, zero_sub] at h
        refine Eq.trans ?_ (h.trans ?_) <;> refine Finset.sum_congr rfl fun j _ => ?_
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [← (spatialTranslate S t).inner_map_map (spatialTranslate S _ _) f,
            ← spatialTranslate_add, neg_sub, add_sub_cancel]
        · simp only [G, neg_neg] }
  refine ⟨E', primitiveMeasure_eq_of_average E.toStateMixture E'.toStateMixture off off' ?_⟩
  -- the density of the average, by evaluation at a point
  have evalU : ∀ᵐ x ∂fermionConfigMeasure S N, ∀ i : J, (u i : SpaceSpinL2 S N) x =
      ⟪∑ j ∈ J, (starRingEnd ℂ) (B.ψ j x) • B.ψ j, (u i : SpaceSpinL2 S N)⟫_ℂ :=
    ae_all_iff.2 fun i => B.block_eval e _ (B.blockSpace_expansion e (u i).2)
  have evalV : ∀ᵐ x ∂fermionConfigMeasure S N, ∀ (j : Fin 3 → Fin l) (n : J),
      B.ψ n (translateConfig (copyPoint l j) x) =
        ⟪∑ j ∈ J, (starRingEnd ℂ) (B.ψ j x) • B.ψ j,
          spatialTranslate S (copyPoint l j) (B.ψ n)⟫_ℂ :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun n => by
      filter_upwards [spatialTranslate_config_ae S (copyPoint l j) (B.ψ n),
        B.block_eval e _ (B.blockSpace_expansion e (v (j, n)).2)] with x h₁ h₂
      exact h₁.symm.trans h₂
  filter_upwards [evalU, evalV] with x hu hv
  have h := formL (∑ j ∈ J, (starRingEnd ℂ) (B.ψ j x) • B.ψ j)
  rw [← Finset.sum_coe_sort J]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h.trans ?_)
  · change w' i * ‖B'.ψ i x‖^2 = _
    rw [w'new, new, hu, norm_inner_symm]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n hn => ?_
    rw [norm_inner_symm, ← hv j ⟨n, hn⟩]

/-- Every density limit of ground states is the limit of a sequence of invariant mixtures. -/
theorem IsGroundLimit.exists_sequence {ν : Measure Cell} (h : IsGroundLimit M ν) :
    ∃ G : GroundSequence M, G.Converges ν := by
  obtain ⟨-, l, hl, E, size, weak⟩ := h
  choose E' same using fun j => (E j).exists_invariant
  refine ⟨.ofCells l hl size E', fun f => ?_⟩
  change Tendsto (fun j => ∫ θ, f θ ∂(E' j).primitiveMeasure) atTop _
  simpa only [same] using weak f

end ThermalCrystals.Ground

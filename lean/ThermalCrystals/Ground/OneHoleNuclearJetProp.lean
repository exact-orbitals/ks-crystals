import ThermalCrystals.Ground.SingleSelection
import ThermalCrystals.Ground.DyadicAssembly
import ThermalCrystals.Ground.SpectatorTracePhysicalHolder
import ThermalCrystals.SharedCountBall
import ThermalCrystals.SharedCountCalibratedPoleCore

/-!
# Shared `1H` nuclear-chart slice Sobolev jet proposition

Shared interface between `1H` and `AuxiliaryHoleRemoval` (complementary-hole
removal with modulus):

* `nuclearRestCountSymbol S m x₀ r`: the remaining-spectator count weight `(1 + N_{B(x₀, r)})^{1/2}`
  on `ColumnIndex' m`, independent of the promoted second-tag position `x`.
* `nuclearRestCountMul S m x₀ r` and `nuclearRestCountInvMul S m x₀ r`: the corresponding bounded
  self-adjoint multiplier on `ColumnSpace' S m` and its pointwise left inverse (a contraction of
  operator norm at most `1`, since `1 ≤ nuclearRestCountSymbol`).
* `OneHoleNuclearSliceJetBound S hn t x₀ r₀ K v`: the shared named `Prop` stating that for a
  one-tag column `v ∈ ColumnSpace S n` (`n = m + 1`), the remaining-spectator count-weighted
  promoted second-tag slice
  `nuclearRestCountMul S m x₀ (2 * r₀) ∘ singleSelection S hn v ∘ Transport.cellPoint S`
  admits an order-`t` local Hilbert Sobolev jet `IsHilbertSobolevJetOn O t J` on an open
  neighbourhood `O` of `closedBall x₀ (2 * r₀)` with squared `H^t` jet energy at most `K` on
  `closedBall x₀ (2 * r₀)`.

Because `singleSelection S hn v = √n • columnFirstSpectator S hn v` and `nuclearRestCountInvMul`
is an `x`-independent contraction satisfying `W⁻¹ (W u) = u`:
1. Stripping `W` via `nuclearRestCountInvMul` gives an order-`t` local Sobolev jet of
   `singleSelection S hn v ∘ Transport.cellPoint S` with jet energy at most `K`, and dividing
   by `√n` discharges the `n * E_p ≤ K`
   local jet premise of `PointTraceGlueChain.a3Glue_signedTransport_premises_of_jetOn`;
2. Scaling `v` by `a : ℂ` scales the jet bound to `‖a‖ ^ 2 * K`
   (`OneHoleNuclearSliceJetBound.smul`), and scaling by `a : ℝ` scales it to `a ^ 2 * K`
   (`OneHoleNuclearSliceJetBound.real_smul`);
3. By `oneHoleNuclearSliceJetBound_of_ae`, the `1H` producer only needs a.e. agreement of `J []`
   on `closedBall x₀ (2 * r₀)`.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Remaining-spectator count symbol `(1 + N_{radialCoreBall S x₀ r})^{1/2}` on `ColumnIndex' m`. -/
def nuclearRestCountSymbol (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ) (p : ColumnIndex' m) : ℝ :=
  Real.sqrt
    (1 + ∑ i : Fin m, (radialCoreBall S x₀ r).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1)

theorem one_le_nuclearRestCountSymbol (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ)
    (p : ColumnIndex' m) :
    1 ≤ nuclearRestCountSymbol S m x₀ r p := by
  unfold nuclearRestCountSymbol
  have hsum : 0 ≤ ∑ i : Fin m,
      (radialCoreBall S x₀ r).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1 :=
    Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : (1 : ℝ) ≤ 1 + ∑ i : Fin m,
      (radialCoreBall S x₀ r).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1 := by
    linarith
  simpa using Real.sqrt_le_sqrt h1

theorem nuclearRestCountSymbol_le (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ)
    (p : ColumnIndex' m) :
    nuclearRestCountSymbol S m x₀ r p ≤ Real.sqrt (1 + (m : ℝ)) := by
  unfold nuclearRestCountSymbol
  refine Real.sqrt_le_sqrt (add_le_add_right ?_ 1)
  calc
    (∑ i : Fin m, (radialCoreBall S x₀ r).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1)
      ≤ ∑ _i : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = (m : ℝ) := by simp

theorem measurable_nuclearRestCountSymbol (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ) :
    Measurable (nuclearRestCountSymbol S m x₀ r) := by
  unfold nuclearRestCountSymbol
  have hB : MeasurableSet (radialCoreBall S x₀ r) := measurableSet_radialCoreBall S x₀ r
  have hsum : Measurable (fun p : ColumnIndex' m =>
      ∑ i : Fin m, (radialCoreBall S x₀ r).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1) :=
    Finset.univ.measurable_sum fun i _ =>
      (measurable_const.indicator hB).comp
        (measurable_fst.comp ((measurable_pi_apply i).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact Real.continuous_sqrt.measurable.comp (measurable_const.add hsum)

theorem measurable_inv_nuclearRestCountSymbol (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ) :
    Measurable (fun p => (nuclearRestCountSymbol S m x₀ r p)⁻¹) :=
  (measurable_nuclearRestCountSymbol S m x₀ r).inv

/-- Multiplication on `ColumnSpace' S m` by `(1 + N_{radialCoreBall S x₀ r})^{1/2}`. -/
def nuclearRestCountMul (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ) :
    ColumnSpace' S m →L[ℂ] ColumnSpace' S m :=
  spectatorMul' S m (nuclearRestCountSymbol S m x₀ r)

/-- Multiplication on `ColumnSpace' S m` by `(1 + N_{radialCoreBall S x₀ r})^{-1/2}`, a contraction
that inverts `nuclearRestCountMul S m x₀ r`. -/
def nuclearRestCountInvMul (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ) :
    ColumnSpace' S m →L[ℂ] ColumnSpace' S m :=
  spectatorMul' S m (fun p => (nuclearRestCountSymbol S m x₀ r p)⁻¹)

theorem nuclearRestCountMul_coe (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ)
    (u : ColumnSpace' S m) :
    nuclearRestCountMul S m x₀ r u =ᵐ[columnMeasure' S m]
      fun p => (nuclearRestCountSymbol S m x₀ r p : ℂ) * u p :=
  spectatorMul'_coe (measurable_nuclearRestCountSymbol S m x₀ r)
    (B := Real.sqrt (1 + (m : ℝ)))
    (fun p => by
      rw [abs_of_nonneg (zero_le_one.trans (one_le_nuclearRestCountSymbol S m x₀ r p))]
      exact nuclearRestCountSymbol_le S m x₀ r p) u

theorem nuclearRestCountInvMul_coe (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ)
    (u : ColumnSpace' S m) :
    nuclearRestCountInvMul S m x₀ r u =ᵐ[columnMeasure' S m]
      fun p => (((nuclearRestCountSymbol S m x₀ r p)⁻¹ : ℝ) : ℂ) * u p :=
  spectatorMul'_coe (measurable_inv_nuclearRestCountSymbol S m x₀ r) (B := 1)
    (fun p => by
      have h1 := one_le_nuclearRestCountSymbol S m x₀ r p
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h1))]
      exact inv_le_one_of_one_le₀ h1) u

theorem nuclearRestCountInvMul_comp_mul (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ)
    (u : ColumnSpace' S m) :
    nuclearRestCountInvMul S m x₀ r (nuclearRestCountMul S m x₀ r u) = u := by
  apply Lp.ext_iff.mpr
  filter_upwards [nuclearRestCountInvMul_coe S m x₀ r (nuclearRestCountMul S m x₀ r u),
    nuclearRestCountMul_coe S m x₀ r u] with p h1 h2
  rw [h1, h2]
  have hpos : (nuclearRestCountSymbol S m x₀ r p : ℂ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (one_le_nuclearRestCountSymbol S m x₀ r p)).ne'
  rw [← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hpos, one_mul]

theorem norm_nuclearRestCountInvMul_le (S : Lattice) (m : ℕ) (x₀ : Phys) (r : ℝ)
    (u : ColumnSpace' S m) :
    ‖nuclearRestCountInvMul S m x₀ r u‖ ≤ ‖u‖ := by
  have hop : ‖nuclearRestCountInvMul S m x₀ r‖ ≤ 1 :=
    norm_spectatorMul'_le (measurable_inv_nuclearRestCountSymbol S m x₀ r) zero_le_one fun p => by
      have h1 := one_le_nuclearRestCountSymbol S m x₀ r p
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h1))]
      exact inv_le_one_of_one_le₀ h1
  exact ((nuclearRestCountInvMul S m x₀ r).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg u)).trans_eq (one_mul _))

/-- **Shared `1H` ↔ `AuxiliaryHoleRemoval` named hypothesis:** on the physical chart ball
`closedBall x₀ (2 * r₀)`, the remaining-spectator count-weighted promoted slice
`nuclearRestCountMul S m x₀ (2 * r₀) ∘ singleSelection S hn v ∘ Transport.cellPoint S` admits an
order-`t` local Hilbert Sobolev jet `IsHilbertSobolevJetOn O t J` on an open `O ⊇ closedBall x₀ (2 * r₀)`
with squared `H^t` jet energy at most `K`. -/
def OneHoleNuclearSliceJetBound (S : Lattice) {n m : ℕ} (hn : n = m + 1) (t : ℕ)
    (x₀ : Phys) (r₀ K : ℝ) (v : ColumnSpace S n) : Prop :=
  ∃ (O : Set Phys) (J : List (Fin 3) → Phys → ColumnSpace' S m),
    IsOpen O ∧ closedBall x₀ (2 * r₀) ⊆ O ∧
    IsHilbertSobolevJetOn O t J ∧
    (∀ x ∈ closedBall x₀ (2 * r₀),
      J [] x = nuclearRestCountMul S m x₀ (2 * r₀)
        (singleSelection S hn v (Transport.cellPoint S x))) ∧
    ∑ k ∈ Finset.range (t + 1), ∑ w : Fin k → Fin 3,
      ∫ y in closedBall x₀ (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2 ≤ K

/-- Monotonicity of `OneHoleNuclearSliceJetBound` in the energy bound `K ≤ K'`. -/
theorem OneHoleNuclearSliceJetBound.mono_K {S : Lattice} {n m : ℕ} {hn : n = m + 1} {t : ℕ}
    {x₀ : Phys} {r₀ K K' : ℝ} {v : ColumnSpace S n}
    (h : OneHoleNuclearSliceJetBound S hn t x₀ r₀ K v) (hK : K ≤ K') :
    OneHoleNuclearSliceJetBound S hn t x₀ r₀ K' v := by
  obtain ⟨O, J, hO, hBO, hJ, hJ0, hE⟩ := h
  exact ⟨O, J, hO, hBO, hJ, hJ0, hE.trans hK⟩

/-- Producer helper for `1H`: a.e. agreement of `J []` on `closedBall x₀ (2 * r₀)` upgrades
automatically to pointwise agreement on `closedBall x₀ (2 * r₀)` without changing the jet order or
the `H^t` energy bound. -/
theorem oneHoleNuclearSliceJetBound_of_ae (S : Lattice) {n m : ℕ} (hn : n = m + 1) (t : ℕ)
    (x₀ : Phys) (r₀ K : ℝ) (v : ColumnSpace S n)
    {O : Set Phys} {J : List (Fin 3) → Phys → ColumnSpace' S m}
    (hO : IsOpen O) (hBO : closedBall x₀ (2 * r₀) ⊆ O)
    (hJ : IsHilbertSobolevJetOn O t J)
    (hae : ∀ᵐ x ∂volume.restrict (closedBall x₀ (2 * r₀)),
      J [] x = nuclearRestCountMul S m x₀ (2 * r₀)
        (singleSelection S hn v (Transport.cellPoint S x)))
    (hE : ∑ k ∈ Finset.range (t + 1), ∑ w : Fin k → Fin 3,
      ∫ y in closedBall x₀ (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2 ≤ K) :
    OneHoleNuclearSliceJetBound S hn t x₀ r₀ K v := by
  classical
  let f : Phys → ColumnSpace' S m := fun x =>
    nuclearRestCountMul S m x₀ (2 * r₀) (singleSelection S hn v (Transport.cellPoint S x))
  let J' : List (Fin 3) → Phys → ColumnSpace' S m := fun w x =>
    match w with
    | [] => if x ∈ closedBall x₀ (2 * r₀) then f x else J [] x
    | a :: rest => J (a :: rest) x
  have hae_univ : J [] =ᵐ[volume] J' [] := by
    rw [ae_restrict_iff' measurableSet_closedBall] at hae
    filter_upwards [hae] with x hx
    dsimp only [J']
    split_ifs with hmem
    · exact hx hmem
    · rfl
  have hae_O : J [] =ᵐ[volume.restrict O] J' [] := ae_restrict_of_ae hae_univ
  have hJ' : IsHilbertSobolevJetOn O t J' := by
    refine ⟨fun w hw => ?_, fun w hw φ hφ hcs hsupp u => ?_⟩
    · cases w with
      | nil => exact (hJ.memLp [] hw).ae_eq hae_O
      | cons a rest => exact hJ.memLp (a :: rest) hw
    · cases w with
      | nil =>
        have h1 : (∫ x, fderiv ℝ φ x u • J' [] x) = ∫ x, fderiv ℝ φ x u • J [] x := by
          refine integral_congr_ae ?_
          filter_upwards [hae_univ] with x hx
          rw [hx]
        rw [h1]
        exact hJ.weak [] hw φ hφ hcs hsupp u
      | cons a rest =>
        exact hJ.weak (a :: rest) hw φ hφ hcs hsupp u
  refine ⟨O, J', hO, hBO, hJ', fun x hx => by
    dsimp only [J']
    split_ifs with hmem
    · rfl
    · exact absurd hx hmem, ?_⟩
  refine (le_of_eq ?_).trans hE
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => ?_
  cases k with
  | zero =>
    have hw0 : List.ofFn w = ([] : List (Fin 3)) := by simp
    rw [hw0]
    refine setIntegral_congr_ae measurableSet_closedBall ?_
    filter_upwards [hae_univ] with x hx _
    rw [hx]
  | succ k' =>
    have hne : ∀ x, J' (List.ofFn w) x = J (List.ofFn w) x := by
      intro x
      rw [List.ofFn_succ]
    simp_rw [hne]

/-- Stripping `nuclearRestCountMul` via any bounded real-linear operator `L : ColumnSpace' S m →L[ℂ] H`
maps an `IsHilbertSobolevJetOn O t J` to `IsHilbertSobolevJetOn O t (fun w x => L (J w x))`. -/
theorem IsHilbertSobolevJetOn.map_clm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [CompleteSpace H₂]
    (L : H₁ →L[ℂ] H₂) {U : Set Phys} {p : ℕ} {J : List (Fin 3) → Phys → H₁}
    (hJ : IsHilbertSobolevJetOn U p J) :
    IsHilbertSobolevJetOn U p (fun w x => L (J w x)) := by
  let Lr : H₁ →L[ℝ] H₂ := L.restrictScalars ℝ
  refine ⟨fun w hw => Lr.comp_memLp' (hJ.memLp w hw), fun w hw φ hφ hcs hsupp v => ?_⟩
  have h1 := congrArg Lr (hJ.weak w hw φ hφ hcs hsupp v)
  have hint_gen : ∀ {ψ : Phys → ℝ} {F : Phys → H₁},
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      MemLp F 2 (volume.restrict U) →
      Integrable (fun x => ψ x • F x) volume := by
    intro ψ F hcont hcs' hsub hF
    have hm : MemLp F 2 (volume.restrict (tsupport ψ)) :=
      hF.mono_measure (Measure.restrict_mono hsub le_rfl)
    have : IsFiniteMeasure (volume.restrict (tsupport ψ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hcs'.isCompact.measure_lt_top⟩
    have hli : IntegrableOn F (tsupport ψ) volume := hm.integrable (by norm_num)
    obtain ⟨M, hM⟩ := hcs'.exists_bound_of_continuous hcont
    have hK_meas : MeasurableSet (tsupport ψ) := (isClosed_tsupport ψ).measurableSet
    refine Integrable.mono' ((integrable_indicator_iff hK_meas).mpr (hli.norm.const_mul M))
      ?_ ?_
    · refine ((aestronglyMeasurable_indicator_iff hK_meas).mpr
        (hcont.aestronglyMeasurable.smul hm.aestronglyMeasurable)).congr ?_
      filter_upwards with x
      by_cases hx : x ∈ tsupport ψ
      · rw [Set.indicator_of_mem hx]; rfl
      · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · filter_upwards with x
      by_cases hx : x ∈ tsupport ψ
      · rw [Set.indicator_of_mem hx, norm_smul]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul]
        simp
  have hint_lhs : Integrable (fun x => fderiv ℝ φ x v • J w x) volume :=
    hint_gen
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp)))
      (hcs.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hsupp)
      (hJ.memLp w hw.le)
  have hint_rhs : Integrable (fun x => φ x • ∑ i : Fin 3, v i • J (i :: w) x) volume :=
    hint_gen hφ.continuous hcs hsupp
      (memLp_finsetSum Finset.univ fun i _ =>
        (hJ.memLp (i :: w) (Nat.succ_le_of_lt hw)).const_smul (v i))
  rw [← Lr.integral_comp_comm hint_lhs, map_neg, ← Lr.integral_comp_comm hint_rhs] at h1
  have h1' : (∫ x, Lr (fderiv ℝ φ x v • J w x)) =
      -(∫ x, Lr (φ x • ∑ i : Fin 3, v i • J (i :: w) x)) := h1
  have hlhs : (fun x => fderiv ℝ φ x v • L (J w x)) =
      fun x => Lr (fderiv ℝ φ x v • J w x) := by
    funext x
    simp [Lr, map_smul]
  have hrhs : (fun x => φ x • ∑ i : Fin 3, v i • L (J (i :: w) x)) =
      fun x => Lr (φ x • ∑ i : Fin 3, v i • J (i :: w) x) := by
    funext x
    simp [Lr, map_smul, map_sum]
  rw [hlhs, hrhs, h1']

/-- For every `v ∈ ColumnSpace S n` (`n = m + 1`), almost every slice `singleSelectionFun S hn v θ`
belongs to `L²(columnMeasure' S m)`. -/
theorem ae_memLp_singleSelectionFun (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (v : ColumnSpace S n) :
    ∀ᵐ θ ∂cellMeasure S, MemLp (singleSelectionFun S hn v θ) 2 (columnMeasure' S m) := by
  have hmeas : StronglyMeasurable (Function.uncurry (singleSelectionFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_singleSelectionMap hn))
  refine ae_memLp_slice hmeas ?_
  rw [MeasureTheory.lintegral_prod _ (hmeas.measurable.eNorm.pow_const 2).aemeasurable]
  have hsq : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hpoint : ∀ θ : Cell,
      (∫⁻ p, ‖singleSelectionFun S hn v θ p‖ₑ ^ 2 ∂columnMeasure' S m) =
        (n : ℝ≥0∞) * ∫⁻ p, ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2 ∂columnMeasure' S m := by
    intro θ
    calc
      (∫⁻ p, ‖singleSelectionFun S hn v θ p‖ₑ ^ 2 ∂columnMeasure' S m) =
          ∫⁻ p, (n : ℝ≥0∞) * ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2 ∂columnMeasure' S m := by
        refine lintegral_congr fun p => ?_
        rw [singleSelectionFun, eNorm_mul, mul_pow, hsq]
      _ = (n : ℝ≥0∞) * ∫⁻ p, ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2 ∂columnMeasure' S m :=
        lintegral_const_mul _
          (((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2).comp
            ((measurable_singleSelectionMap hn).comp measurable_prodMk_left))
  dsimp only [Function.uncurry]
  have hm_inner : Measurable fun θ : Cell =>
      ∫⁻ p, ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2 ∂columnMeasure' S m :=
    Measurable.lintegral_prod_right'
      (f := fun qp : Cell × ColumnIndex' m => ‖v (singleSelectionMap hn qp)‖ₑ ^ 2)
      (((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2).comp
        (measurable_singleSelectionMap hn))
  rw [lintegral_congr hpoint, lintegral_const_mul _ hm_inner,
    lintegral_singleSelectionMap S hn ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2)]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
    ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable v)).mp (Lp.memLp v))

/-- Almost everywhere on `Cell`, `singleSelection S hn` is complex-homogeneous. -/
theorem ae_singleSelection_smul (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (a : ℂ) (v : ColumnSpace S n) :
    ∀ᵐ θ ∂cellMeasure S, singleSelection S hn (a • v) θ = a • singleSelection S hn v θ := by
  have hae_v := ae_singleSelectionMap (S := S) hn (Lp.coeFn_smul a v)
  filter_upwards [ae_memLp_singleSelectionFun S hn v, hae_v] with θ hmem hsmul
  have hfun_eq : singleSelectionFun S hn (a • v) θ =ᵐ[columnMeasure' S m]
      fun p => a * singleSelectionFun S hn v θ p := by
    filter_upwards [hsmul] with p hp
    simp only [singleSelectionFun, hp, Pi.smul_apply, smul_eq_mul]
    ring
  have hmem_av : MemLp (singleSelectionFun S hn (a • v) θ) 2 (columnMeasure' S m) :=
    (hmem.const_smul a).ae_eq hfun_eq.symm
  apply Lp.ext
  filter_upwards [coeFn_curryL2 hmem_av, hfun_eq,
    Lp.coeFn_smul a (singleSelection S hn v θ),
    coeFn_curryL2 hmem] with p h1 hfeq h2 h3
  have hlhs : (singleSelection S hn (a • v) θ) p = a * singleSelectionFun S hn v θ p :=
    h1.trans hfeq
  have hrhs : (a • singleSelection S hn v θ) p = a * singleSelectionFun S hn v θ p := by
    rw [h2, Pi.smul_apply, smul_eq_mul]
    exact congrArg (a * ·) h3
  exact hlhs.trans hrhs.symm

/-- An almost-everywhere property on `cellMeasure S` pulls back along `Transport.cellPoint S`
to an almost-everywhere property on physical Euclidean space `Phys`. -/
theorem ae_cellPoint_of_ae_cellMeasure (S : Lattice) {P : Cell → Prop}
    (hP : ∀ᵐ θ ∂cellMeasure S, P θ) :
    ∀ᵐ x ∂(volume : Measure Phys), P (Transport.cellPoint S x) := by
  let c : (Fin 3 → ℤ) → Phys := fun m => fromCoord S (fun d => (m d : ℝ))
  let R_m : (Fin 3 → ℤ) → Set Phys := fun m =>
    hardyChartRegion S (Transport.centredChart S (c m))
  have heach : ∀ m : Fin 3 → ℤ, ∀ᵐ x ∂(volume : Measure Phys),
      x ∈ R_m m → P (Transport.cellPoint S x) := by
    intro m
    rw [← ae_restrict_iff' (Transport.measurableSet_chartRegion S (c m))]
    have hchart : MeasurePreserving (Transport.chartPoint S (c m)) (cellMeasure S)
        ((volume : Measure Phys).restrict (R_m m)) :=
      measurePreserving_hardyChartPosition S (Transport.centredChart S (c m))
    have hproj : MeasurePreserving (Transport.cellPoint S)
        ((volume : Measure Phys).restrict (R_m m)) (cellMeasure S) := by
      refine ⟨Transport.measurable_cellPoint S, ?_⟩
      have hid' : Transport.cellPoint S ∘ Transport.chartPoint S (c m) = id :=
        funext (Transport.cellPoint_chartPoint S (c m))
      rw [← hchart.map_eq,
        Measure.map_map (Transport.measurable_cellPoint S) hchart.measurable,
        hid', Measure.map_id]
    exact hproj.quasiMeasurePreserving.ae hP
  filter_upwards [ae_all_iff.mpr heach] with x hx
  let m₀ : Fin 3 → ℤ := fun d => ⌈toCoord S x d - 1 / 2⌉
  refine hx m₀ ((Transport.mem_chartRegion_iff S (c m₀) x).mpr fun d => ?_)
  have hsub : toCoord S (x - c m₀) d = toCoord S x d - (m₀ d : ℝ) := by
    have h1 : toCoord S (x - c m₀) = toCoord S x - toCoord S (c m₀) := by
      unfold toCoord
      exact Matrix.mulVec_sub _ _ _
    rw [h1, Pi.sub_apply]
    dsimp only [c]
    rw [toCoord_fromCoord]
  rw [hsub]
  have hle := Int.le_ceil (toCoord S x d - 1 / 2)
  have hlt := Int.ceil_lt_add_one (toCoord S x d - 1 / 2)
  exact ⟨by linarith, by linarith⟩

/-- **Complex scalar homogeneity of `OneHoleNuclearSliceJetBound`:** scaling `v` by `a : ℂ` scales
the squared `H^t` jet energy bound `K` to `‖a‖ ^ 2 * K`. -/
theorem OneHoleNuclearSliceJetBound.smul {S : Lattice} {n m : ℕ} {hn : n = m + 1} {t : ℕ}
    {x₀ : Phys} {r₀ K : ℝ} {v : ColumnSpace S n}
    (h : OneHoleNuclearSliceJetBound S hn t x₀ r₀ K v) (a : ℂ) :
    OneHoleNuclearSliceJetBound S hn t x₀ r₀ (‖a‖ ^ 2 * K) (a • v) := by
  obtain ⟨O, J, hO, hBO, hJ, hJ0, hE⟩ := h
  let La : ColumnSpace' S m →L[ℂ] ColumnSpace' S m :=
    a • ContinuousLinearMap.id ℂ (ColumnSpace' S m)
  have hJa : IsHilbertSobolevJetOn O t (fun w x => a • J w x) := hJ.map_clm La
  have hae_phys := ae_restrict_of_ae (s := closedBall x₀ (2 * r₀))
    (ae_cellPoint_of_ae_cellMeasure S (ae_singleSelection_smul S hn a v))
  refine oneHoleNuclearSliceJetBound_of_ae S hn t x₀ r₀ (‖a‖ ^ 2 * K) (a • v) hO hBO hJa ?_ ?_
  · rw [ae_restrict_iff' measurableSet_closedBall] at hae_phys ⊢
    filter_upwards [hae_phys] with x hx hmem
    rw [hx hmem, map_smul, ← hJ0 x hmem]
  · calc
      (∑ k ∈ Finset.range (t + 1), ∑ w : Fin k → Fin 3,
          ∫ y in closedBall x₀ (2 * r₀), ‖a • J (List.ofFn w) y‖ ^ 2)
        = ‖a‖ ^ 2 * ∑ k ∈ Finset.range (t + 1), ∑ w : Fin k → Fin 3,
            ∫ y in closedBall x₀ (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp_rw [norm_smul, mul_pow]
          exact integral_const_mul (‖a‖ ^ 2) _
      _ ≤ ‖a‖ ^ 2 * K := mul_le_mul_of_nonneg_left hE (sq_nonneg ‖a‖)

end ThermalCrystals.Ground

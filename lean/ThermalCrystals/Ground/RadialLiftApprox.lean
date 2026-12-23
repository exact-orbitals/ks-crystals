module

public import ThermalCrystals.Ground.ProductChartCoreMollifier
public import ThermalCrystals.Ground.TwoTagChartGradient
public import ThermalCrystals.Ground.SobolevTraceMixed

/-! # Smooth compactly supported approximation of mixed jets on `ℝ³ × ℝ³`

The approximants of `f ∈ L²` are mollifications at scale `1 / (k + 2)`, cut off at radius `k + 1`.
For a mixed jet, their derivatives in the first variable converge in `L²` to the entries of the jet
(`tendsto_approx`), and differentiating them in the second variable gives the approximants of the
next entry up to a term that vanishes in every derivative (`tendsto_vanishing`).
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open ThermalCrystals.Ground.ColumnRegularity
open scoped ContDiff Convolution ENNReal

namespace ThermalCrystals.Ground.RadialLift

/-! ## Derivatives in the first variable -/

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `j`-th direction of the first variable. -/
def dirX (j : Fin 3) : Phys × Phys := (EuclideanSpace.single j (1:ℝ), 0)

/-- The `j`-th direction of the second variable. -/
def dirY (j : Fin 3) : Phys × Phys := (0, EuclideanSpace.single j (1:ℝ))

/-- The derivative along a fixed direction. -/
def dAlong (e : Phys × Phys) (G : Phys × Phys → E) : Phys × Phys → E := fun z => fderiv ℝ G z e

/-- The derivative in the first variable along a word, the last letter applied first. -/
def dX : List (Fin 3) → (Phys × Phys → E) → Phys × Phys → E
  | [], G => G
  | j :: w, G => dAlong (dirX j) (dX w G)

variable {G K : Phys × Phys → E}

theorem contDiff_dAlong (hG : ContDiff ℝ ∞ G) (e : Phys × Phys) : ContDiff ℝ ∞ (dAlong e G) :=
  (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_dX (hG : ContDiff ℝ ∞ G) : ∀ w, ContDiff ℝ ∞ (dX w G)
  | [] => hG
  | j :: w => contDiff_dAlong (contDiff_dX hG w) (dirX j)

theorem compact_dX (hG : HasCompactSupport G) : ∀ w, HasCompactSupport (dX w G)
  | [] => hG
  | _ :: w => (compact_dX hG w).fderiv_apply ℝ _

theorem dX_snoc (j : Fin 3) (G : Phys × Phys → E) :
    ∀ w, dX (w ++ [j]) G = dX w (dAlong (dirX j) G)
  | [] => rfl
  | i :: w => by
    change dAlong (dirX i) (dX (w ++ [j]) G) = dAlong (dirX i) (dX w (dAlong (dirX j) G))
    rw [dX_snoc j G w]

theorem dAlong_add (hG : ContDiff ℝ ∞ G) (hK : ContDiff ℝ ∞ K) (e : Phys × Phys) :
    dAlong e (G + K) = dAlong e G + dAlong e K := by
  funext z
  simp only [dAlong, Pi.add_apply]
  rw [fderiv_add (hG.differentiable (by simp) z) (hK.differentiable (by simp) z)]
  rfl

theorem dX_add (hG : ContDiff ℝ ∞ G) (hK : ContDiff ℝ ∞ K) :
    ∀ w, dX w (G + K) = dX w G + dX w K
  | [] => rfl
  | j :: w => by
    change dAlong (dirX j) (dX w (G + K)) = _
    rw [dX_add hG hK w, dAlong_add (contDiff_dX hG w) (contDiff_dX hK w)]
    rfl

theorem dX_eventuallyEq {z : Phys × Phys} (h : G =ᶠ[𝓝 z] K) : ∀ w, dX w G =ᶠ[𝓝 z] dX w K
  | [] => h
  | j :: w => (dX_eventuallyEq h w).fderiv.mono fun y hy => by
    change fderiv ℝ (dX w G) y (dirX j) = fderiv ℝ (dX w K) y (dirX j)
    rw [hy]

theorem dX_zero : ∀ w, dX w (0 : Phys × Phys → E) = 0
  | [] => rfl
  | j :: w => by
    funext z
    simp only [dX, dAlong, dX_zero w, fderiv_zero, Pi.zero_apply, _root_.zero_apply]

/-- A crude product rule: every term pairs a derivative of the multiplier with a derivative of the
function along a subword. -/
theorem norm_dX_smul_le (z : Phys × Phys) :
    ∀ (n : ℕ) (w : List (Fin 3)), w.length = n →
    ∀ (θ : Phys × Phys → ℝ) (M : Phys × Phys → E), ContDiff ℝ ∞ θ → ContDiff ℝ ∞ M →
    ∀ A N : ℝ, (∀ t : List (Fin 3), t.length ≤ w.length → |dX t θ z| ≤ A) →
      (∀ u, u.Sublist w → ‖dX u M z‖ ≤ N) →
      ‖dX w (fun y => θ y • M y) z‖ ≤ 2 ^ w.length * A * N := by
  intro n
  induction n with
  | zero =>
    intro w hw θ M _ _ A N hA hN
    obtain rfl := List.length_eq_zero_iff.1 hw
    have h1 : |θ z| ≤ A := hA [] le_rfl
    have h2 : ‖M z‖ ≤ N := hN [] (List.Sublist.refl _)
    simp only [List.length_nil, pow_zero, one_mul, dX]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((abs_nonneg _).trans h1)
  | succ n ih =>
    intro w hw θ M hθ hM A N hA hN
    obtain ⟨v, j, rfl⟩ : ∃ v j, w = v ++ [j] :=
      ⟨w.dropLast, w.getLast (by rintro rfl; simp at hw),
        (List.dropLast_append_getLast (by rintro rfl; simp at hw)).symm⟩
    have hv : v.length = n := by simpa using hw
    have split : dAlong (dirX j) (fun y => θ y • M y) =
        (fun y => dAlong (dirX j) θ y • M y) + fun y => θ y • dAlong (dirX j) M y := by
      funext y
      simp only [dAlong, Pi.add_apply]
      rw [fderiv_fun_smul (hθ.differentiable (by simp) y) (hM.differentiable (by simp) y)]
      simp [add_comm]
    have hθ' := contDiff_dAlong hθ (dirX j)
    have hM' := contDiff_dAlong hM (dirX j)
    have add : dX v ((fun y => dAlong (dirX j) θ y • M y) + fun y => θ y • dAlong (dirX j) M y) =
        dX v (fun y => dAlong (dirX j) θ y • M y) +
          dX v (fun y => θ y • dAlong (dirX j) M y) := dX_add (hθ'.smul hM) (hθ.smul hM') v
    rw [dX_snoc, split, add]
    have first := ih v hv (dAlong (dirX j) θ) M hθ' hM A N
      (fun t ht => by
        rw [← dX_snoc]
        exact hA _ (by simpa using ht))
      (fun u hu => hN u (hu.trans (List.sublist_append_left _ _)))
    have second := ih v hv θ (dAlong (dirX j) M) hθ hM' A N
      (fun t ht => hA t (ht.trans (by simp)))
      (fun u hu => by
        rw [← dX_snoc]
        exact hN _ (hu.append (List.Sublist.refl _)))
    refine (norm_add_le _ _).trans ((add_le_add first second).trans_eq ?_)
    rw [List.length_append, List.length_singleton, pow_succ]
    ring

theorem dX_const_smul_comp (θ : Phys × Phys → ℝ) (c : ℝ) :
    ∀ w, dX w (fun z => θ (c • z)) = fun z => c ^ w.length * dX w θ (c • z)
  | [] => by simp [dX]
  | j :: w => by
    funext z
    change fderiv ℝ (dX w (fun z => θ (c • z))) z (dirX j) = _
    rw [dX_const_smul_comp θ c w]
    have h : (fun z => c ^ w.length * dX w θ (c • z)) =
        c ^ w.length • fun z => dX w θ (c • z) := rfl
    rw [h, fderiv_const_smul_field]
    change c ^ w.length * fderiv ℝ (fun z => dX w θ (c • z)) z (dirX j) =
      c ^ (w.length + 1) * fderiv ℝ (dX w θ) (c • z) (dirX j)
    rw [fderiv_comp_smul]
    simp only [_root_.smul_apply, smul_eq_mul, pow_succ]
    ring

end Deriv

/-! ## Multipliers vanishing on growing balls -/

/-- A smooth compactly supported function has all words of derivatives of bounded length
uniformly bounded. -/
theorem exists_dX_bound {θ : Phys × Phys → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : List (Fin 3), t.length ≤ n → ∀ z, |dX t θ z| ≤ A := by
  have one (t : List (Fin 3)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |dX t θ z| ≤ B := by
    obtain ⟨B, hB⟩ := (compact_dX hc t).exists_bound_of_continuous (contDiff_dX hθ t).continuous
    exact ⟨B, (norm_nonneg _).trans (hB 0), fun z => hB z⟩
  choose B hB0 hB using one
  have fin := List.finite_length_le (Fin 3) n
  refine ⟨∑ t ∈ fin.toFinset, B t, Finset.sum_nonneg fun t _ => hB0 t, fun t ht z => ?_⟩
  exact (hB t z).trans (Finset.single_le_sum (fun s _ => hB0 s) (fin.mem_toFinset.2 ht))

section Vanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tendsto_tail {f : Phys × Phys → E} (hf : MemLp f 2 volume) :
    Tendsto (fun k : ℕ => eLpNorm ({z : Phys × Phys | (k:ℝ) + 1 ≤ ‖z‖}.indicator f) 2 volume)
      atTop (𝓝 0) := by
  have meas (k : ℕ) : MeasurableSet {z : Phys × Phys | (k:ℝ) + 1 ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_norm
  have fin : ∫⁻ z, ‖f z‖ₑ ^ 2 ≠ (⊤ : ℝ≥0∞) :=
    ((memLp_two_iff_lintegral hf.aestronglyMeasurable).1 hf).ne
  have lim : Tendsto (fun k : ℕ => ∫⁻ z,
      ‖{z : Phys × Phys | (k:ℝ) + 1 ≤ ‖z‖}.indicator f z‖ₑ ^ 2) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := volume)
      (F := fun (k : ℕ) z => ‖{z : Phys × Phys | (k:ℝ) + 1 ≤ ‖z‖}.indicator f z‖ₑ ^ 2)
      (f := fun _ => 0) (fun z => ‖f z‖ₑ ^ 2)
      (fun k => ((hf.aestronglyMeasurable.indicator (meas k)).eNorm).pow_const 2)
      (fun k => ae_of_all _ fun z =>
        pow_le_pow_left' (eNorm_indicator_le_eNorm_self f z) 2) fin
      (ae_of_all _ fun z => by
        obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n] with k hk
        have : z ∉ {z : Phys × Phys | (k:ℝ) + 1 ≤ ‖z‖} := by
          change ¬ (k:ℝ) + 1 ≤ ‖z‖
          rw [not_le]
          have : (n:ℝ) ≤ k := by exact_mod_cast hk
          linarith
        rw [indicator_of_notMem this]
        simp)
    simpa using h
  have pow := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto 0 |>.comp lim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at pow
  refine pow.congr fun k => ?_
  rw [Function.comp_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (hf.aestronglyMeasurable.indicator (meas k))]
  norm_num

/-- If the derivatives of `M k` converge in `L²` along every subword of `w` and the multipliers
`θ k` have bounded derivatives and vanish on the ball of radius `k + 1`, then the derivative of
`θ k • M k` along `w` tends to zero in `L²`. -/
theorem tendsto_vanishing {θ : ℕ → Phys × Phys → ℝ} {M : ℕ → Phys × Phys → E}
    (hθ : ∀ k, ContDiff ℝ ∞ (θ k)) (hM : ∀ k, ContDiff ℝ ∞ (M k)) (w : List (Fin 3))
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ k (t : List (Fin 3)), t.length ≤ w.length →
      ∀ z, |dX t (θ k) z| ≤ A)
    (zero : ∀ (k : ℕ) z, ‖z‖ < (k:ℝ) + 1 → θ k z = 0)
    {J : List (Fin 3) → Phys × Phys → E} (hJ : ∀ u, u.Sublist w → MemLp (J u) 2 volume)
    (hMm : ∀ k u, u.Sublist w → MemLp (dX u (M k)) 2 volume)
    (lim : ∀ u, u.Sublist w →
      Tendsto (fun k => eLpNorm (dX u (M k) - J u) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (dX w (fun z => θ k z • M k z)) 2 volume) atTop (𝓝 0) := by
  classical
  set S := w.sublists.toFinset with hS
  have sub {u} (hu : u ∈ S) : u.Sublist w := by simpa [hS] using hu
  set c : ℝ := 2 ^ w.length * A with hc
  have c0 : 0 ≤ c := by positivity
  set T : ℕ → Set (Phys × Phys) := fun k => {z | (k:ℝ) + 1 ≤ ‖z‖}
  have meas (k : ℕ) : MeasurableSet (T k) := measurableSet_le measurable_const measurable_norm
  set g : ℕ → List (Fin 3) → Phys × Phys → ℝ := fun k u z =>
    ‖(dX u (M k) - J u) z‖ + ‖(T k).indicator (J u) z‖ with hg
  have gm (k : ℕ) {u} (hu : u ∈ S) : AEStronglyMeasurable (g k u) volume :=
    (((hMm k u (sub hu)).sub (hJ u (sub hu))).aestronglyMeasurable.norm).add
      ((hJ u (sub hu)).aestronglyMeasurable.indicator (meas k)).norm
  have point (k : ℕ) (z) : ‖dX w (fun z => θ k z • M k z) z‖ ≤ ‖(c • ∑ u ∈ S, g k u) z‖ := by
    have pos : 0 ≤ ∑ u ∈ S, g k u z :=
      Finset.sum_nonneg fun u _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg c0 pos)]
    by_cases hz : ‖z‖ < (k:ℝ) + 1
    · have near : (fun y => θ k y • M k y) =ᶠ[𝓝 z] 0 := by
        have : ∀ᶠ y in 𝓝 z, ‖y‖ < (k:ℝ) + 1 :=
          continuous_norm.continuousAt.eventually_lt_const hz
        filter_upwards [this] with y hy
        simp [zero k y hy]
      have h := (dX_eventuallyEq near w).eq_of_nhds
      rw [dX_zero] at h
      rw [h, Pi.zero_apply, norm_zero]
      exact mul_nonneg c0 pos
    · have h := norm_dX_smul_le z w.length w rfl (θ k) (M k) (hθ k) (hM k) A
        (∑ u ∈ S, ‖dX u (M k) z‖) (fun t ht => hA k t ht z)
        (fun u hu => Finset.single_le_sum (f := fun u => ‖dX u (M k) z‖)
          (fun _ _ => norm_nonneg _) (by simpa [hS] using hu))
      refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) c0)
      have mem : z ∈ T k := not_lt.1 hz
      simp only [hg, indicator_of_mem mem, Pi.sub_apply]
      exact norm_le_norm_sub_add _ _
  have bound (k : ℕ) : eLpNorm (dX w (fun z => θ k z • M k z)) 2 volume ≤
      ‖c‖ₑ * ∑ u ∈ S, (eLpNorm (dX u (M k) - J u) 2 volume +
        eLpNorm ((T k).indicator (J u)) 2 volume) := by
    refine (eLpNorm_mono
      (contDiff_dX ((hθ k).smul (hM k)) w).continuous.aestronglyMeasurable (point k)).trans ?_
    rw [eLpNorm_const_smul]
    refine mul_le_mul_right ((eLpNorm_sum_le (by norm_num)).trans
      (Finset.sum_le_sum fun u hu => ?_)) _
    refine (eLpNorm_add_le (by norm_num)).trans_eq ?_
    exact congrArg₂ (· + ·)
      (eLpNorm_norm _ ((hMm k u (sub hu)).sub (hJ u (sub hu))).aestronglyMeasurable)
      (eLpNorm_norm _ ((hJ u (sub hu)).aestronglyMeasurable.indicator (meas k)))
  have zlim : Tendsto (fun k => ‖c‖ₑ * ∑ u ∈ S, (eLpNorm (dX u (M k) - J u) 2 volume +
      eLpNorm ((T k).indicator (J u)) 2 volume)) atTop (𝓝 (‖c‖ₑ * ∑ _u ∈ S, (0 + 0))) := by
    refine ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun u hu => ?_) (Or.inr (by simp))
    exact (lim u (sub hu)).add (tendsto_tail (hJ u (sub hu)))
  simp only [add_zero, Finset.sum_const_zero, mul_zero] at zlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds zlim
    (fun _ => zero_le) bound

end Vanishing

/-! ## Mollification on the product -/

section Mollify

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

instance : (volume : Measure (Phys × Phys)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

instance : (volume : Measure (Phys × Phys)).IsNegInvariant :=
  ⟨((LinearIsometryEquiv.neg ℝ (E := Phys)).measurePreserving.prod
    (LinearIsometryEquiv.neg ℝ (E := Phys)).measurePreserving).map_eq⟩

/-- A bump on `ℝ⁶` with radii `1/(k+2)` and `2/(k+2)`. -/
def pairBump (k : ℕ) : ContDiffBump (0 : Euclid 6) :=
  ⟨1 / ((k:ℝ) + 2), 2 / ((k:ℝ) + 2), by positivity,
    div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

/-- The smoothing kernel of scale `1 / (k + 2)`. -/
def kernel (k : ℕ) (z : Phys × Phys) : ℝ := (pairBump k).normed volume (jointTagCoords.symm z)

theorem contDiff_kernel (k : ℕ) : ContDiff ℝ ∞ (kernel k) :=
  (pairBump k).contDiff_normed.comp jointTagCoords.symm.contDiff

theorem compact_kernel (k : ℕ) : HasCompactSupport (kernel k) :=
  (pairBump k).hasCompactSupport_normed.comp_homeomorph jointTagCoords.symm.toHomeomorph

/-- The mollification of `f`. -/
def mol (k : ℕ) (f : Phys × Phys → H) : Phys × Phys → H := kernel k ⋆[lsmul ℝ ℝ, volume] f

omit [CompleteSpace H] in
theorem mol_eq (k : ℕ) (f : Phys × Phys → H) :
    mol k f = ((pairBump k).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ jointTagCoords)) ∘
      jointTagCoords.symm := by
  funext z
  simp only [mol, Function.comp_apply, convolution_def, lsmul_apply]
  rw [← jointTagCoords_preserving.integral_comp
    jointTagCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [kernel, map_sub, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem contDiff_mol (k : ℕ) {f : Phys × Phys → H} (hf : MemLp f 2 volume) :
    ContDiff ℝ ∞ (mol k f) :=
  (compact_kernel k).contDiff_convolution_left _ (contDiff_kernel k)
    (hf.locallyIntegrable (by norm_num))

theorem memLp_mol (k : ℕ) {f : Phys × Phys → H} (hf : MemLp f 2 volume) :
    MemLp (mol k f) 2 volume := by
  rw [mol_eq]
  exact (productChart_mollify_memLp_and_energy (pairBump k)
    (hf.comp_measurePreserving jointTagCoords_preserving)).1.comp_measurePreserving
      jointTagCoords_symm_preserving

theorem tendsto_mol {f : Phys × Phys → H} (hf : MemLp f 2 volume) :
    Tendsto (fun k => eLpNorm (mol k f - f) 2 volume) atTop (𝓝 0) := by
  have hF := hf.comp_measurePreserving jointTagCoords_preserving
  have r0 : Tendsto (fun k => (pairBump k).rOut) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2:ℝ))))
    exact h
  have r1 (k : ℕ) : (pairBump k).rOut ≤ 1 := by
    change 2 / ((k:ℝ) + 2) ≤ 1
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine (productChart_mollify_L2_tendsto pairBump r1 r0 hF).congr fun k => ?_
  have e : mol k f - f = ((pairBump k).normed volume ⋆[lsmul ℝ ℝ, volume] (f ∘ jointTagCoords) -
      f ∘ jointTagCoords) ∘ jointTagCoords.symm := by
    rw [mol_eq]
    funext z
    simp
  rw [e, eLpNorm_comp_measurePreserving _ jointTagCoords_symm_preserving]
  exact ((productChart_mollify_memLp_and_energy (pairBump k) hF).1.sub hF).aestronglyMeasurable

/-- A weak derivative of `f` along a direction becomes the derivative of its mollification. -/
theorem dAlong_mol (k : ℕ) {f g : Phys × Phys → H} (hf : MemLp f 2 volume) (e : Phys × Phys)
    (weak : ∀ φ : Phys × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, fderiv ℝ φ z e • f z = -∫ z, φ z • g z) :
    dAlong e (mol k f) = mol k g := by
  funext x
  have loc := hf.locallyIntegrable (μ := volume) (by norm_num)
  set ρ := kernel k with hρ
  have hd : ContDiff ℝ ∞ ρ := contDiff_kernel k
  have hc : HasCompactSupport ρ := compact_kernel k
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)
  have swap : (ρ ⋆[L, volume] f) = (f ⋆[L.flip, volume] ρ) := by rw [convolution_flip]
  have hD := hc.hasFDerivAt_convolution_right L.flip loc (hd.of_le (by simp)) x
  change fderiv ℝ (ρ ⋆[L, volume] f) x e = (ρ ⋆[L, volume] g) x
  rw [swap, hD.fderiv, convolution_def]
  have hex := (hc.fderiv ℝ).convolutionExists_right (L.flip.precompR (Phys × Phys)) loc
    (hd.continuous_fderiv (by simp)) x
  rw [ContinuousLinearMap.integral_apply hex.integrable]
  change (∫ t, (fderiv ℝ ρ (x - t) e) • f t) = _
  let φ : Phys × Phys → ℝ := fun t => ρ (x - t)
  have hφ : ContDiff ℝ ∞ φ := hd.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hφd (t : Phys × Phys) : fderiv ℝ φ t e = -fderiv ℝ ρ (x - t) e := by
    have hl : HasFDerivAt (fun y : Phys × Phys => x - y)
        (-ContinuousLinearMap.id ℝ (Phys × Phys)) t := by
      simpa using (hasFDerivAt_id t).const_sub x
    change fderiv ℝ (ρ ∘ fun y : Phys × Phys => x - y) t e = _
    rw [(((hd.differentiable (by simp)) _).hasFDerivAt.comp t hl).fderiv]
    simp
  have hw := weak φ hφ hφc
  simp only [hφd, neg_smul, integral_neg, neg_inj] at hw
  change _ = (ρ ⋆[lsmul ℝ ℝ, volume] g) x
  rw [convolution_lsmul_swap]
  exact hw

end Mollify

/-! ## The cutoff -/

def unitBump : ContDiffBump (0 : Phys) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The product cutoff at unit scale. -/
def cut₀ (z : Phys × Phys) : ℝ := unitBump z.1 * unitBump z.2

/-- The cutoff at radius `k + 1`. -/
def cut (k : ℕ) (z : Phys × Phys) : ℝ := cut₀ (((k:ℝ) + 1)⁻¹ • z)

theorem contDiff_cut₀ : ContDiff ℝ ∞ cut₀ :=
  (unitBump.contDiff.comp contDiff_fst).mul (unitBump.contDiff.comp contDiff_snd)

theorem compact_cut₀ : HasCompactSupport cut₀ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys × Phys) 2)
    fun z hz => ?_
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz
  have a : z.1 ∈ ball (0 : Phys) 2 := by
    change z.1 ∈ ball (0 : Phys) unitBump.rOut
    rw [← unitBump.support_eq]
    exact h1
  have b : z.2 ∈ ball (0 : Phys) 2 := by
    change z.2 ∈ ball (0 : Phys) unitBump.rOut
    rw [← unitBump.support_eq]
    exact h2
  rw [mem_ball_zero_iff] at a b
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le a.le b.le

theorem cut₀_eq_one {z : Phys × Phys} (hz : ‖z‖ ≤ 1) : cut₀ z = 1 := by
  rw [Prod.norm_def, max_le_iff] at hz
  have a : unitBump z.1 = 1 := unitBump.one_of_mem_closedBall (by simpa [unitBump] using hz.1)
  have b : unitBump z.2 = 1 := unitBump.one_of_mem_closedBall (by simpa [unitBump] using hz.2)
  rw [cut₀, a, b, one_mul]

theorem abs_cut₀_sub_one_le (z : Phys × Phys) : |cut₀ z - 1| ≤ 1 := by
  have h0 : 0 ≤ cut₀ z := mul_nonneg unitBump.nonneg unitBump.nonneg
  have h1 : cut₀ z ≤ 1 :=
    (mul_le_of_le_one_left unitBump.nonneg unitBump.le_one).trans unitBump.le_one
  rw [abs_le]
  constructor <;> linarith

private theorem scaled_norm_lt {k : ℕ} {z : Phys × Phys} (hz : ‖z‖ < (k:ℝ) + 1) :
    ‖((k:ℝ) + 1)⁻¹ • z‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg (CoulombSystems.ProbeHydrogen.sK_pos k).le, inv_mul_lt_iff₀ (by positivity), mul_one]
  exact hz

theorem contDiff_cut (k : ℕ) : ContDiff ℝ ∞ (cut k) :=
  contDiff_cut₀.comp (contDiff_id.const_smul _)

theorem compact_cut (k : ℕ) : HasCompactSupport (cut k) :=
  compact_cut₀.comp_smul (CoulombSystems.ProbeHydrogen.sK_pos k).ne'

/-- The multipliers `cut k - 1` have uniformly bounded derivatives and vanish on the ball. -/
theorem exists_cut_sub_one_bound (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ k (t : List (Fin 3)), t.length ≤ n → ∀ z, |dX t (fun z => cut k z - 1) z| ≤ A := by
  obtain ⟨A, hA0, hA⟩ := exists_dX_bound contDiff_cut₀ compact_cut₀ n
  refine ⟨max A 1, le_trans zero_le_one (le_max_right _ _), fun k t ht z => ?_⟩
  have e : (fun z => cut k z - 1) = fun z => (fun y => cut₀ y - 1) (((k:ℝ) + 1)⁻¹ • z) := rfl
  rw [e, dX_const_smul_comp (fun y => cut₀ y - 1), abs_mul, abs_of_nonneg (by positivity)]
  have pow : (((k:ℝ) + 1)⁻¹) ^ t.length ≤ 1 := pow_le_one₀ (CoulombSystems.ProbeHydrogen.sK_pos k).le (CoulombSystems.ProbeHydrogen.sK_le_one k)
  refine (mul_le_of_le_one_left (abs_nonneg _) pow).trans ?_
  cases t with
  | nil => exact (abs_cut₀_sub_one_le _).trans (le_max_right _ _)
  | cons j t =>
    have const (s : List (Fin 3)) (hs : s ≠ []) :
        dX s (fun y => cut₀ y - 1) = dX s cut₀ := by
      induction s with
      | nil => exact (hs rfl).elim
      | cons i s ih =>
        cases s with
        | nil =>
          funext y
          simp only [dX, dAlong, fderiv_sub_const]
        | cons i' s =>
          change dAlong _ (dX (i' :: s) _) = dAlong _ (dX (i' :: s) _)
          rw [ih (by simp)]
    rw [const _ (by simp)]
    exact (hA _ ht _).trans (le_max_left _ _)

theorem cut_sub_one_eq_zero (k : ℕ) (z : Phys × Phys) (hz : ‖z‖ < (k:ℝ) + 1) : cut k z - 1 = 0 := by
  rw [cut, cut₀_eq_one (scaled_norm_lt hz).le, sub_self]

/-- The derivative of the cutoff in the second variable has bounded derivatives. -/
theorem exists_dAlong_cut_bound (j : Fin 3) (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ k (t : List (Fin 3)), t.length ≤ n → ∀ z, |dX t (dAlong (dirY j) (cut k)) z| ≤ A := by
  obtain ⟨A, hA0, hA⟩ := exists_dX_bound (contDiff_dAlong contDiff_cut₀ (dirY j))
    (compact_cut₀.fderiv_apply ℝ (dirY j)) n
  refine ⟨A, hA0, fun k t ht z => ?_⟩
  set c := ((k:ℝ) + 1)⁻¹ with hc
  have e : dAlong (dirY j) (cut k) = fun z => c * dAlong (dirY j) cut₀ (c • z) := by
    funext z
    have h : cut k = fun z => cut₀ (c • z) := rfl
    simp only [dAlong, h]
    rw [fderiv_comp_smul, _root_.smul_apply, smul_eq_mul]
  have e' : (fun z => c * dAlong (dirY j) cut₀ (c • z)) =
      fun z => (fun y => c * dAlong (dirY j) cut₀ y) (c • z) := rfl
  have lin (s : List (Fin 3)) : dX s (fun y => c * dAlong (dirY j) cut₀ y) =
      fun y => c * dX s (dAlong (dirY j) cut₀) y := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      funext y
      change fderiv ℝ (dX s _) y (dirX i) = c * fderiv ℝ (dX s _) y (dirX i)
      rw [ih]
      have h : (fun y => c * dX s (dAlong (dirY j) cut₀) y) =
          c • dX s (dAlong (dirY j) cut₀) := rfl
      rw [h, fderiv_const_smul_field]
      simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul]
  rw [e, e', dX_const_smul_comp (fun y => c * dAlong (dirY j) cut₀ y), lin]
  have c0 : 0 ≤ c := (CoulombSystems.ProbeHydrogen.sK_pos k).le
  have c1 : c ≤ 1 := CoulombSystems.ProbeHydrogen.sK_le_one k
  change |c ^ t.length * (c * dX t (dAlong (dirY j) cut₀) (c • z))| ≤ A
  rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg c0 _) c0)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left c0 (pow_le_one₀ c0 c1)).trans c1)).trans (hA t ht _)

theorem dAlong_cut_eq_zero (j : Fin 3) (k : ℕ) (z : Phys × Phys) (hz : ‖z‖ < (k:ℝ) + 1) :
    dAlong (dirY j) (cut k) z = 0 := by
  have near : cut k =ᶠ[𝓝 z] fun _ => 1 := by
    have : ∀ᶠ y in 𝓝 z, ‖y‖ < (k:ℝ) + 1 := continuous_norm.continuousAt.eventually_lt_const hz
    filter_upwards [this] with y hy
    exact sub_eq_zero.1 (cut_sub_one_eq_zero k y hy)
  simp only [dAlong, near.fderiv_eq, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]

/-! ## Approximants of a mixed jet -/

section Approx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The cut off mollification of `f`. -/
def approx (k : ℕ) (f : Phys × Phys → H) (z : Phys × Phys) : H := cut k z • mol k f z

theorem contDiff_approx (k : ℕ) {f : Phys × Phys → H} (hf : MemLp f 2 volume) :
    ContDiff ℝ ∞ (approx k f) := (contDiff_cut k).smul (contDiff_mol k hf)

theorem compact_approx (k : ℕ) (f : Phys × Phys → H) : HasCompactSupport (approx k f) :=
  (compact_cut k).smul_right

variable {a b : ℕ} {J : List (Fin 3) → List (Fin 3) → Phys × Phys → H}

/-- Derivatives of the mollification are mollifications of the jet entries. -/
theorem dX_mol (hJ : IsMixedSobolevJet a b J) (k : ℕ) {v : List (Fin 3)} (hv : v.length ≤ b) :
    ∀ w : List (Fin 3), w.length ≤ a → dX w (mol k (J [] v)) = mol k (J w v)
  | [], _ => rfl
  | j :: w, hw => by
    have hw' : w.length < a := by simpa using hw
    change dAlong (dirX j) (dX w (mol k (J [] v))) = _
    rw [dX_mol hJ k hv w hw'.le]
    refine dAlong_mol k (hJ.memLp w v hw'.le hv) (dirX j) fun φ hφ hc => ?_
    have h := hJ.weakX w v hw' hv φ hφ hc (EuclideanSpace.single j (1:ℝ))
    refine h.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun z => ?_)))
    simp [PiLp.single_apply, ite_smul]

theorem dAlong_mol_jet (hJ : IsMixedSobolevJet a b J) (k : ℕ) {v : List (Fin 3)}
    (hv : v.length < b) (j : Fin 3) :
    dAlong (dirY j) (mol k (J [] v)) = mol k (J [] (j :: v)) := by
  refine dAlong_mol k (hJ.memLp [] v (Nat.zero_le _) hv.le) (dirY j) fun φ hφ hc => ?_
  have h := hJ.weakY [] v (Nat.zero_le _) hv φ hφ hc (EuclideanSpace.single j (1:ℝ))
  refine h.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun z => ?_)))
  simp [PiLp.single_apply, ite_smul]

private theorem approx_split (k : ℕ) (f : Phys × Phys → H) :
    approx k f = mol k f + fun z => (cut k z - 1) • mol k f z := by
  funext z
  simp [approx, sub_smul]

theorem memLp_dX_approx (hJ : IsMixedSobolevJet a b J) (k : ℕ) {w v : List (Fin 3)}
    (hv : v.length ≤ b) : MemLp (dX w (approx k (J [] v))) 2 volume := by
  have hf := hJ.memLp [] v (Nat.zero_le _) hv
  exact (contDiff_dX (contDiff_approx k hf) w).continuous.memLp_of_hasCompactSupport
    (compact_dX (compact_approx k _) w)

private theorem memLp_dX_mol (hJ : IsMixedSobolevJet a b J) (k : ℕ) {u v : List (Fin 3)}
    (hu : u.length ≤ a) (hv : v.length ≤ b) : MemLp (dX u (mol k (J [] v))) 2 volume := by
  rw [dX_mol hJ k hv u hu]
  exact memLp_mol k (hJ.memLp u v hu hv)

private theorem tendsto_dX_mol (hJ : IsMixedSobolevJet a b J) {u v : List (Fin 3)}
    (hu : u.length ≤ a) (hv : v.length ≤ b) :
    Tendsto (fun k => eLpNorm (dX u (mol k (J [] v)) - J u v) 2 volume) atTop (𝓝 0) := by
  refine (tendsto_mol (hJ.memLp u v hu hv)).congr fun k => ?_
  rw [dX_mol hJ k hv u hu]

/-- A vanishing multiplier applied to the mollifications tends to zero with its derivatives. -/
theorem tendsto_vanishing_mol (hJ : IsMixedSobolevJet a b J) {w v : List (Fin 3)}
    (hw : w.length ≤ a) (hv : v.length ≤ b) {θ : ℕ → Phys × Phys → ℝ}
    (hθ : ∀ k, ContDiff ℝ ∞ (θ k))
    (bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ k (t : List (Fin 3)), t.length ≤ w.length →
      ∀ z, |dX t (θ k) z| ≤ A)
    (zero : ∀ (k : ℕ) z, ‖z‖ < (k:ℝ) + 1 → θ k z = 0) :
    Tendsto (fun k => eLpNorm (dX w (fun z => θ k z • mol k (J [] v) z)) 2 volume)
      atTop (𝓝 0) := by
  obtain ⟨A, hA0, hA⟩ := bound
  have len {u : List (Fin 3)} (hu : u.Sublist w) : u.length ≤ a := hu.length_le.trans hw
  exact tendsto_vanishing hθ (fun k => contDiff_mol k (hJ.memLp [] v (Nat.zero_le _) hv)) w
    hA0 hA zero (J := fun u => J u v) (fun u hu => hJ.memLp u v (len hu) hv)
    (fun k u hu => memLp_dX_mol hJ k (len hu) hv) (fun u hu => tendsto_dX_mol hJ (len hu) hv)

/-- The derivatives of the approximants converge to the entries of the jet. -/
theorem tendsto_approx (hJ : IsMixedSobolevJet a b J) {w v : List (Fin 3)}
    (hw : w.length ≤ a) (hv : v.length ≤ b) :
    Tendsto (fun k => eLpNorm (dX w (approx k (J [] v)) - J w v) 2 volume) atTop (𝓝 0) := by
  have hf := hJ.memLp [] v (Nat.zero_le _) hv
  have rest := tendsto_vanishing_mol hJ hw hv (θ := fun k z => cut k z - 1)
    (fun k => (contDiff_cut k).sub contDiff_const) (exists_cut_sub_one_bound _)
    cut_sub_one_eq_zero
  have main := tendsto_dX_mol hJ hw hv
  have sum := main.add rest
  rw [add_zero] at sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds sum
    (fun _ => zero_le) fun k => ?_
  have mc := contDiff_mol k hf
  have rc : ContDiff ℝ ∞ (fun z => (cut k z - 1) • mol k (J [] v) z) :=
    ((contDiff_cut k).sub contDiff_const).smul mc
  have e : dX w (approx k (J [] v)) - J w v =
      (dX w (mol k (J [] v)) - J w v) + dX w (fun z => (cut k z - 1) • mol k (J [] v) z) := by
    rw [approx_split, dX_add mc rc]
    abel
  rw [e]
  exact eLpNorm_add_le (by norm_num)

end Approx

end ThermalCrystals.Ground.RadialLift

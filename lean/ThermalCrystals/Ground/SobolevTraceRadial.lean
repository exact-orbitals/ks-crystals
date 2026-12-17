import ThermalCrystals.Ground.SobolevTraceEmbedding
import ThermalCrystals.Ground.PartialWaveLift

/-!
# Even and radial Hilbert-valued jets

For a complex Hilbert space `H` whose real structure is the restriction of the complex one, and
a jet `J` of order `p` on `ℝⁿ` (`IsHilbertSobolevJet p J`), this file proves:

* B1 `jet_even` (`2p = n + 3`, `J []` even almost everywhere): the representative
  `hilbertRep (J [])` is even at every point, `hilbertRep (J [j]) 0 = 0` for every `j`, and
  `‖rep X - rep 0‖² ≤ C ‖X‖³ hilbertJetNormSq J p`.
* B2 `jet_radial` (`n < 2p`, `J []` almost everywhere a function of `‖x‖`): the representative
  takes equal values at points of equal norm.
* `even_of_radial`: the radial hypothesis of B2 implies the even hypothesis of B1.
* B3 `jet_partialWave_littleO`: for an even jet of order `d + 3` on `PartialWaveSpace d`,
  `rep X - rep 0 = o(‖X‖^{3/2})` at `0`. `jet_partialWave_littleO_of_radial` is the radial form.

Evenness of the representative is the uniqueness `hilbertRep_eq_of_continuous` applied to
`X ↦ rep (-X)`. The gradient vanishes at `0` without any differentiability: the weak identity
tested with `φ` and with `x ↦ φ (-x)` shows that `J [j]` is odd almost everywhere, the level
`J [j]` is a jet of order `p - 1` with `n < 2 (p - 1)`, so its representative is continuous and
odd, hence zero at `0`. The `‖X‖³` bound is TN's `CriticalFourier.even_remainder_of_bessel` with
the Bessel row of `jet_memSobolev`, whose squared norm is at most `2^p` times the full norm.
Radiality uses the reflection `reflection (ℝ ∙ (X - Y))ᗮ`, which maps `X` to `Y` when
`‖X‖ = ‖Y‖` and preserves the volume.
-/

noncomputable section
open MeasureTheory Filter Topology FourierTransform TemperedDistribution
open scoped ContDiff FourierTransform SchwartzMap LineDeriv ENNReal

universe u

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-! ## Reflections of `ℝⁿ` -/

section Reflection

variable {n : ℕ}

private theorem sobolevRadial_neg_measurePreserving :
    MeasurePreserving (fun x : Euc n => -x) (volume : Measure (Euc n)) volume :=
  (LinearIsometryEquiv.neg ℝ (E := Euc n)).measurePreserving

private theorem sobolevRadial_integral_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Euc n → E) :
    ∫ x, g (-x) ∂(volume : Measure (Euc n)) = ∫ x, g x ∂(volume : Measure (Euc n)) :=
  sobolevRadial_neg_measurePreserving.integral_comp (Homeomorph.neg (Euc n)).measurableEmbedding g

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- A function that is even almost everywhere and whose representative is a continuous version
of it has an even representative. -/
private theorem sobolevRadial_rep_even {f : Euc n → H} (hc : Continuous (hilbertRep f))
    (hae : hilbertRep f =ᵐ[(volume : Measure (Euc n))] f)
    (he : ∀ᵐ x ∂(volume : Measure (Euc n)), f (-x) = f x) (X : Euc n) :
    hilbertRep f (-X) = hilbertRep f X := by
  have h1 := sobolevRadial_neg_measurePreserving.quasiMeasurePreserving.ae_eq_comp hae
  have h := hilbertRep_eq_of_continuous f (fun X => hilbertRep f (-X)) (hc.comp continuous_neg)
    (by
      filter_upwards [h1, he] with x hx1 hx2
      simp only [Function.comp_apply] at hx1
      rw [hx1, hx2])
  exact (congrFun h X).symm

/-- A function that is odd almost everywhere and whose representative is a continuous version
of it has a representative that vanishes at `0`. -/
private theorem sobolevRadial_rep_odd_zero {f : Euc n → H} (hc : Continuous (hilbertRep f))
    (hae : hilbertRep f =ᵐ[(volume : Measure (Euc n))] f)
    (ho : ∀ᵐ x ∂(volume : Measure (Euc n)), f (-x) = -f x) :
    hilbertRep f 0 = 0 := by
  have h1 := sobolevRadial_neg_measurePreserving.quasiMeasurePreserving.ae_eq_comp hae
  have h := hilbertRep_eq_of_continuous f (fun X => -hilbertRep f (-X))
    (hc.comp continuous_neg).neg
    (by
      filter_upwards [h1, ho] with x hx1 hx2
      simp only [Function.comp_apply] at hx1
      rw [hx1, hx2, neg_neg])
  have h0 := congrFun h 0
  simp only [neg_zero] at h0
  have h2 : (2 : ℝ) • hilbertRep f 0 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h0]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end Reflection

/-! ## Oddness of the first levels of an even jet -/

section Odd

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The derivative of `x ↦ φ (-x)` in a direction `v` is `-(Dφ (-x) v)`. -/
private theorem sobolevRadial_fderiv_comp_neg {φ : Euc n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x v : Euc n) :
    fderiv ℝ (fun y : Euc n => φ (-y)) x v = -(fderiv ℝ φ (-x) v) := by
  have hd : HasFDerivAt (fun y : Euc n => φ (-y))
      ((fderiv ℝ φ (-x)).comp (-ContinuousLinearMap.id ℝ (Euc n))) x :=
    ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x (hasFDerivAt_id x).neg
  rw [hd.fderiv]
  simp

/-- If the base of a jet of positive order is even almost everywhere, each first level `J [j]` is
odd almost everywhere. -/
private theorem sobolevRadial_level_odd {J : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) (hp : 0 < p)
    (he : ∀ᵐ x ∂(volume : Measure (Euc n)), J [] (-x) = J [] x) (j : Fin n) :
    ∀ᵐ x ∂(volume : Measure (Euc n)), J [j] (-x) = -J [j] x := by
  have hw := hJ.weak [] (by simpa using hp)
  have hG : MemLp (J [j]) 2 (volume : Measure (Euc n)) :=
    hJ.memLp [j] (by simp only [List.length_singleton]; omega)
  have hGl : LocallyIntegrable (J [j]) (volume : Measure (Euc n)) :=
    hG.locallyIntegrable (by norm_num)
  have hGn : LocallyIntegrable (fun x => J [j] (-x)) (volume : Measure (Euc n)) :=
    (hG.comp_measurePreserving sobolevRadial_neg_measurePreserving).locallyIntegrable
      (by norm_num)
  set e : Euc n := EuclideanSpace.single j (1 : ℝ) with he_def
  have hsum : ∀ x, ∑ i, e i • J [i] x = J [j] x := fun x => by
    simp [he_def, PiLp.single_apply]
  have key : ∀ᵐ x ∂(volume : Measure (Euc n)), J [j] (-x) + J [j] x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hGn.add hGl) fun φ hφ hcs => ?_
    have hψ : ContDiff ℝ ∞ (fun x : Euc n => φ (-x)) := hφ.comp contDiff_neg
    have hψc : HasCompactSupport (fun x : Euc n => φ (-x)) :=
      hcs.comp_homeomorph (Homeomorph.neg (Euc n))
    have h1 := hw φ hφ hcs e
    have h2 := hw _ hψ hψc e
    simp only [hsum] at h1 h2
    -- the left side of `h2`, by evenness of `J []` and the reflection
    have hl : ∫ x, fderiv ℝ (fun y : Euc n => φ (-y)) x e • J [] x ∂(volume : Measure (Euc n)) =
        -∫ x, fderiv ℝ φ x e • J [] x ∂(volume : Measure (Euc n)) := by
      calc ∫ x, fderiv ℝ (fun y : Euc n => φ (-y)) x e • J [] x ∂(volume : Measure (Euc n))
          = ∫ x, -(fderiv ℝ φ (-x) e • J [] (-x)) ∂(volume : Measure (Euc n)) := by
            refine integral_congr_ae ?_
            filter_upwards [he] with x hx
            rw [sobolevRadial_fderiv_comp_neg hφ, hx, neg_smul]
        _ = ∫ x, -(fderiv ℝ φ x e • J [] x) ∂(volume : Measure (Euc n)) :=
            sobolevRadial_integral_neg (fun x => -(fderiv ℝ φ x e • J [] x))
        _ = _ := integral_neg _
    -- the right side of `h2`, by the reflection
    have hr : ∫ x, φ (-x) • J [j] x ∂(volume : Measure (Euc n)) =
        ∫ x, φ x • J [j] (-x) ∂(volume : Measure (Euc n)) := by
      rw [← sobolevRadial_integral_neg (fun x => φ (-x) • J [j] x)]
      simp only [neg_neg]
    rw [hl, h1, hr, neg_neg] at h2
    have i1 := hGn.integrable_smul_left_of_hasCompactSupport hφ.continuous hcs
    have i2 := hGl.integrable_smul_left_of_hasCompactSupport hφ.continuous hcs
    simp only [smul_add]
    rw [integral_add i1 i2, h2, add_neg_cancel]
  filter_upwards [key] with x hx
  exact eq_neg_of_add_eq_zero_left hx

end Odd

/-! ## The bound through TN's critical even remainder -/

section Bound

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] in
/-- The squared norm of the Bessel row of `jet_memSobolev` is at most `2^p` times the full norm. -/
private theorem sobolevRadial_bessel_le {J : List (Fin n) → Euc n → H}
    {b : Lp H 2 (volume : Measure (Euc n))}
    (hb : ‖b‖ ^ 2 = ∑ k ∈ Finset.range (p + 1),
      (p.choose k : ℝ) * hardyJetIntegral J k [] / (2 * Real.pi) ^ (2 * k)) :
    ‖b‖ ^ 2 ≤ 2 ^ p * hilbertJetNormSq J p := by
  rw [hb, hilbertJetNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hE := hardyJetIntegral_nonneg J k []
  have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * k) := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have h2 : (p.choose k : ℝ) ≤ 2 ^ p := by exact_mod_cast Nat.choose_le_two_pow p k
  calc (p.choose k : ℝ) * hardyJetIntegral J k [] / (2 * Real.pi) ^ (2 * k)
      ≤ (p.choose k : ℝ) * hardyJetIntegral J k [] := div_le_self (by positivity) h1
    _ ≤ 2 ^ p * hardyJetIntegral J k [] := mul_le_mul_of_nonneg_right h2 hE

/-- The critical even bound with the full norm. -/
private theorem sobolevRadial_even_bound (hnp : 2 * p = n + 3) {J : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) (hev : ∀ X, hilbertRep (J []) (-X) = hilbertRep (J []) X)
    (X : Euc n) :
    ‖hilbertRep (J []) X - hilbertRep (J []) 0‖ ^ 2 ≤
      CriticalFourier.absoluteConstant ^ 2 * 2 ^ p * ‖X‖ ^ 3 * hilbertJetNormSq J p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, hb, hbn⟩ := jet_memSobolev J hJ
  have hs : CriticalFourier.order m = (p : ℝ) := by
    unfold CriticalFourier.order
    have h : ((2 * p : ℕ) : ℝ) = ((m + 1 + 3 : ℕ) : ℝ) := by rw [hnp]
    push_cast at h
    linarith
  have hu := jet_represents m p (by omega) H J hJ
  have hc := (sobolevEmbed_continuous_ae hJ (by omega)).1
  have key := (CriticalFourier.even_remainder_of_bessel (n := m) (by rw [hs]; exact hb) hc hu
    hev).1 X
  have hX : (‖X‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖X‖ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  calc ‖hilbertRep (J []) X - hilbertRep (J []) 0‖ ^ 2
      ≤ (CriticalFourier.absoluteConstant * ‖b‖ * ‖X‖ ^ (3 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) key 2
    _ = CriticalFourier.absoluteConstant ^ 2 * ‖b‖ ^ 2 * ‖X‖ ^ 3 := by
        rw [mul_pow, mul_pow, hX]
    _ ≤ CriticalFourier.absoluteConstant ^ 2 * (2 ^ p * hilbertJetNormSq J p) * ‖X‖ ^ 3 := by
        gcongr
        exact sobolevRadial_bessel_le hbn
    _ = _ := by ring

end Bound

/-! ## The exported statements -/

/-- B1. Even jets: the gradient of the representative vanishes at `0`, and
`‖f(X) - f(0)‖² ≤ C ‖X‖³ ‖J‖²` with the full norm. -/
theorem jet_even (n p : ℕ) (hnp : 2 * p = n + 3) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin n) → Euc n → H),
      IsHilbertSobolevJet p J →
      (∀ᵐ x ∂(volume : Measure (Euc n)), J [] (-x) = J [] x) →
        (∀ X, hilbertRep (J []) (-X) = hilbertRep (J []) X) ∧
        (∀ j, hilbertRep (J [j]) 0 = 0) ∧
        ∀ X, ‖hilbertRep (J []) X - hilbertRep (J []) 0‖ ^ 2 ≤
          C * ‖X‖ ^ 3 * hilbertJetNormSq J p := by
  refine ⟨CriticalFourier.absoluteConstant ^ 2 * 2 ^ p, by positivity,
    fun H _ _ _ _ _ J hJ he => ?_⟩
  obtain ⟨hc, hae⟩ := sobolevEmbed_continuous_ae hJ (by omega)
  have hev := sobolevRadial_rep_even hc hae he
  refine ⟨hev, fun j => ?_, sobolevRadial_even_bound hnp hJ hev⟩
  have hJj : IsHilbertSobolevJet (p - 1) (fun z => J (z ++ [j])) :=
    hJ.from_component [j] (by simp only [List.length_singleton]; omega)
  obtain ⟨hcj, haej⟩ := sobolevEmbed_continuous_ae hJj (by omega)
  exact sobolevRadial_rep_odd_zero hcj haej (sobolevRadial_level_odd hJ (by omega) he j)

/-- B2. Radial jets (a.e. a function of the radius) have a radial representative;
they are even, so B1 applies. -/
theorem jet_radial (n p : ℕ) (hnp : n < 2 * p) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (J : List (Fin n) → Euc n → H) (hJ : IsHilbertSobolevJet p J)
    (hV : ∃ V : ℝ → H, J [] =ᵐ[(volume : Measure (Euc n))] fun x => V ‖x‖) :
    ∀ X Y : Euc n, ‖X‖ = ‖Y‖ → hilbertRep (J []) X = hilbertRep (J []) Y := by
  intro X Y hXY
  obtain ⟨V, hV⟩ := hV
  obtain ⟨hc, hae⟩ := sobolevEmbed_continuous_ae hJ hnp
  set O : Euc n ≃ₗᵢ[ℝ] Euc n := Submodule.reflection (ℝ ∙ (X - Y))ᗮ with hO
  have hm : MeasurePreserving O (volume : Measure (Euc n)) volume := O.measurePreserving
  have h1 := hm.quasiMeasurePreserving.ae_eq_comp hae
  have h2 := hm.quasiMeasurePreserving.ae_eq_comp hV
  have h := hilbertRep_eq_of_continuous (J []) (fun x => hilbertRep (J []) (O x))
    (hc.comp O.continuous)
    (by
      filter_upwards [h1, h2, hV] with x hx1 hx2 hx3
      simp only [Function.comp_apply, LinearIsometryEquiv.norm_map] at hx1 hx2
      rw [hx1, hx2, hx3])
  rw [congrFun h X, hO, Submodule.reflection_sub hXY]

section Checks

variable {n : ℕ}

/-- The radial hypothesis gives the even hypothesis of B1, B3 and D5. -/
theorem even_of_radial {H : Type*} {f : Euc n → H}
    (hf : ∃ V : ℝ → H, f =ᵐ[(volume : Measure (Euc n))] fun x => V ‖x‖) :
    ∀ᵐ x ∂(volume : Measure (Euc n)), f (-x) = f x := by
  obtain ⟨V, hV⟩ := hf
  have hm : MeasurePreserving (fun x : Euc n => -x) (volume : Measure (Euc n)) volume :=
    (LinearIsometryEquiv.neg ℝ (E := Euc n)).measurePreserving
  have hneg := hm.quasiMeasurePreserving.ae_eq_comp hV
  filter_upwards [hV, hneg] with x h1 h2
  simp only [Function.comp_apply, norm_neg] at h2
  rw [h2, h1]

end Checks

/-- B3. The little-o of S2b.E2 on jets: for an even (in particular a radial) jet of order `d + 3`
on `PartialWaveSpace d`, `rep(X) - rep(0) = o(‖X‖^{3/2})`. This is TN's
`CriticalFourier.even_remainder_of_bessel` applied to the exports F4 (`jet_memSobolev`), A1
(`jet_embedding`), `jet_represents` and B1 (`jet_even`). -/
theorem jet_partialWave_littleO (d : ℕ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (J : List (Fin (2 * d + 3)) → PartialWaveSpace d → H) (hJ : IsHilbertSobolevJet (d + 3) J)
    (he : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), J [] (-x) = J [] x) :
    (fun X => hilbertRep (J []) X - hilbertRep (J []) 0) =o[𝓝 0] fun X => ‖X‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨b, hb, -⟩ := jet_memSobolev J hJ
  have hs : CriticalFourier.order (2 * d + 2) = ((d + 3 : ℕ) : ℝ) := by
    unfold CriticalFourier.order
    push_cast
    ring
  obtain ⟨C, -, hC⟩ := jet_embedding.{u} (2 * d + 3) (d + 3) (by omega)
  have hu := jet_represents (2 * d + 2) (d + 3) (by omega) H J hJ
  obtain ⟨C', -, hC'⟩ := jet_even.{u} (2 * d + 3) (d + 3) (by ring)
  have hev : Function.Even (hilbertRep (J [])) := fun X => (hC' H J hJ he).1 X
  exact (CriticalFourier.even_remainder_of_bessel (n := 2 * d + 2) (hs ▸ hb) (hC H J hJ).1 hu
    hev).2

/-- B3 for radial jets: `rep(X) - rep(0) = o(‖X‖^{3/2})`. -/
theorem jet_partialWave_littleO_of_radial (d : ℕ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (J : List (Fin (2 * d + 3)) → PartialWaveSpace d → H) (hJ : IsHilbertSobolevJet (d + 3) J)
    (hV : ∃ V : ℝ → H, J [] =ᵐ[(volume : Measure (PartialWaveSpace d))] fun x => V ‖x‖) :
    (fun X => hilbertRep (J []) X - hilbertRep (J []) 0) =o[𝓝 0] fun X => ‖X‖ ^ (3 / 2 : ℝ) :=
  jet_partialWave_littleO d H J hJ (even_of_radial hV)

end ThermalCrystals.Ground

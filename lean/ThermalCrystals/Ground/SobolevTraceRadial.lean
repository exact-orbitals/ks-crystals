module

public import ThermalCrystals.Ground.SobolevTraceEmbedding
public import ThermalCrystals.Ground.PartialWaveLift
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-!
# Even and radial Hilbert-valued jets

For a complex Hilbert space `H` whose real structure is the restriction of the complex one, and
a jet `J` of order `p` on `ℝⁿ` (`IsHilbertSobolevJet p J`):

* `jet_even` (`2p = n + 3`, `J []` even almost everywhere): the representative
  `hilbertRep (J [])` is even at every point, and
  `‖rep X - rep 0‖² ≤ C ‖X‖³ hilbertJetNormSq J p`.
* `jet_radial` (`n < 2p`, `J []` almost everywhere a function of `‖x‖`): the representative
  takes equal values at points of equal norm.
* `even_of_radial`: the radial hypothesis implies the even one.
* `jet_partialWave_littleO`: for an even jet of order `d + 3` on `PartialWaveSpace d`,
  `rep X - rep 0 = o(‖X‖^{3/2})` at `0`. `jet_partialWave_littleO_of_radial` is the radial form.

Evenness of the representative is the uniqueness `hilbertRep_eq_of_continuous` applied to
`X ↦ rep (-X)`. The `‖X‖³` bound is `EvenFourier.even_remainder_of_bessel` with
the Bessel row of `jet_memSobolev`, whose squared norm is at most `2^p` times the full norm.
Radiality uses the reflection `reflection (ℝ ∙ (X - Y))ᗮ`, which maps `X` to `Y` when
`‖X‖ = ‖Y‖` and preserves the volume.
-/

@[expose] public noncomputable section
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

end Reflection

/-! ## The bound through the critical even remainder -/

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
      EvenFourier.absoluteConstant ^ 2 * 2 ^ p * ‖X‖ ^ 3 * hilbertJetNormSq J p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, hb, hbn⟩ := jet_memSobolev J hJ
  have hs : EvenFourier.order m = (p : ℝ) := by
    unfold EvenFourier.order
    have h : ((2 * p : ℕ) : ℝ) = ((m + 1 + 3 : ℕ) : ℝ) := by rw [hnp]
    push_cast at h
    linarith
  have hu := jet_represents m p (by omega) H J hJ
  have hc := (sobolevEmbed_continuous_ae hJ (by omega)).1
  have key := (EvenFourier.even_remainder_of_bessel (n := m) (by rw [hs]; exact hb) hc hu
    hev).1 X
  have hX : (‖X‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖X‖ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  calc ‖hilbertRep (J []) X - hilbertRep (J []) 0‖ ^ 2
      ≤ (EvenFourier.absoluteConstant * ‖b‖ * ‖X‖ ^ (3 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) key 2
    _ = EvenFourier.absoluteConstant ^ 2 * ‖b‖ ^ 2 * ‖X‖ ^ 3 := by
        rw [mul_pow, mul_pow, hX]
    _ ≤ EvenFourier.absoluteConstant ^ 2 * (2 ^ p * hilbertJetNormSq J p) * ‖X‖ ^ 3 := by
        gcongr
        exact sobolevRadial_bessel_le hbn
    _ = _ := by ring

end Bound

/-! ## Even and radial jets -/

/-- The representative `f` of an even jet is even, and `‖f(X) - f(0)‖² ≤ C ‖X‖³ ‖J‖²` with the
full norm. -/
theorem jet_even (n p : ℕ) (hnp : 2 * p = n + 3) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin n) → Euc n → H),
      IsHilbertSobolevJet p J →
      (∀ᵐ x ∂(volume : Measure (Euc n)), J [] (-x) = J [] x) →
        (∀ X, hilbertRep (J []) (-X) = hilbertRep (J []) X) ∧
        ∀ X, ‖hilbertRep (J []) X - hilbertRep (J []) 0‖ ^ 2 ≤
          C * ‖X‖ ^ 3 * hilbertJetNormSq J p := by
  refine ⟨EvenFourier.absoluteConstant ^ 2 * 2 ^ p, by positivity,
    fun H _ _ _ _ _ J hJ he => ?_⟩
  obtain ⟨hc, hae⟩ := sobolevEmbed_continuous_ae hJ (by omega)
  have hev := sobolevRadial_rep_even hc hae he
  exact ⟨hev, sobolevRadial_even_bound hnp hJ hev⟩

/-- A jet that is almost everywhere a function of the radius has a radial representative. -/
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

/-- A function that is radial almost everywhere is even almost everywhere. -/
theorem even_of_radial {n : ℕ} {H : Type*} {f : Euc n → H}
    (hf : ∃ V : ℝ → H, f =ᵐ[(volume : Measure (Euc n))] fun x => V ‖x‖) :
    ∀ᵐ x ∂(volume : Measure (Euc n)), f (-x) = f x := by
  obtain ⟨V, hV⟩ := hf
  have hm : MeasurePreserving (fun x : Euc n => -x) (volume : Measure (Euc n)) volume :=
    (LinearIsometryEquiv.neg ℝ (E := Euc n)).measurePreserving
  have hneg := hm.quasiMeasurePreserving.ae_eq_comp hV
  filter_upwards [hV, hneg] with x h1 h2
  simp only [Function.comp_apply, norm_neg] at h2
  rw [h2, h1]

/-- For an even jet of order `d + 3` on `MixedSobolev.PartialWaveSpace d`,
`rep(X) - rep(0) = o(‖X‖^{3/2})`, by the bound of the even remainder of a Bessel potential. -/
theorem jet_partialWave_littleO (d : ℕ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (J : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → H) (hJ : IsHilbertSobolevJet (d + 3) J)
    (he : ∀ᵐ x ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), J [] (-x) = J [] x) :
    (fun X => hilbertRep (J []) X - hilbertRep (J []) 0) =o[𝓝 0] fun X => ‖X‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨b, hb, -⟩ := jet_memSobolev J hJ
  have hs : EvenFourier.order (2 * d + 2) = ((d + 3 : ℕ) : ℝ) := by
    unfold EvenFourier.order
    push_cast
    ring
  obtain ⟨C, -, hC⟩ := jet_embedding.{u} (2 * d + 3) (d + 3) (by omega)
  have hu := jet_represents (2 * d + 2) (d + 3) (by omega) H J hJ
  obtain ⟨C', -, hC'⟩ := jet_even.{u} (2 * d + 3) (d + 3) (by ring)
  have hev : Function.Even (hilbertRep (J [])) := fun X => (hC' H J hJ he).1 X
  exact (EvenFourier.even_remainder_of_bessel (n := 2 * d + 2) (hs ▸ hb) (hC H J hJ).1 hu
    hev).2

/-- For radial jets: `rep(X) - rep(0) = o(‖X‖^{3/2})`. -/
theorem jet_partialWave_littleO_of_radial (d : ℕ) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (J : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → H) (hJ : IsHilbertSobolevJet (d + 3) J)
    (hV : ∃ V : ℝ → H, J [] =ᵐ[(volume : Measure (MixedSobolev.PartialWaveSpace d))] fun x => V ‖x‖) :
    (fun X => hilbertRep (J []) X - hilbertRep (J []) 0) =o[𝓝 0] fun X => ‖X‖ ^ (3 / 2 : ℝ) :=
  jet_partialWave_littleO d H J hJ (even_of_radial hV)

end ThermalCrystals.Ground

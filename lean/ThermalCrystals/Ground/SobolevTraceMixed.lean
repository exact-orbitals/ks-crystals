import ThermalCrystals.Ground.SobolevTraceBase
import ThermalCrystals.Ground.TaggedCurry

/-!
# Mixed weak jets on a product and the curried tower

On `ℝⁿ × ℝᵐ` a mixed jet `IsMixedSobolevJet a b J` is a family `J w v` indexed by an `X`-word `w`
and a `y`-word `v`: every member of the rectangle `|w| ≤ a`, `|v| ≤ b` is square integrable, and
prepending a letter to `w` (to `v`) is a weak derivative in `X` (in `y`).

* `mixed_curry` (D2): for each `y`-level `v` with `|v| ≤ b`, the slices `X ↦ mixedSlice (J w v) X`
  form a jet of order `a` on `ℝⁿ` with values in `L²(ℝᵐ; K)`, with the same ordered seminorms.
  No separability of `K` is assumed: the slices of a strongly measurable function are reduced to
  the closed span of its range, which is separable.
* `mixed_even_slices` (D8): if the base `J [] []` is even in `X` almost everywhere, so is every
  `y`-level `J [] v` with `|v| ≤ b`, and so are its slices.
* The mixed seminorms satisfy the `y`-recursion
  `mixedJetIntegral_succ_right` at every `X`-order, and the full norm of a curried level is a sum
  of mixed seminorms (`hilbertJetNormSq_mixedSlice`).
-/

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-! ## Definitions -/

section Defs

variable {n m : ℕ}

section Mixed
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Weak gradient in the first factor `X ∈ ℝⁿ` of the product `ℝⁿ × ℝᵐ`, tested against real
smooth compactly supported functions on the product. -/
def HasMixedWeakGradientX (f : Euc n × Euc m → K) (g : Fin n → Euc n × Euc m → K) : Prop :=
  ∀ φ : Euc n × Euc m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Euc n,
    ∫ z, (fderiv ℝ φ z (v, 0)) • f z ∂(volume : Measure (Euc n × Euc m)) =
      -∫ z, φ z • ∑ j, v j • g j z ∂(volume : Measure (Euc n × Euc m))

/-- Weak gradient in the second factor `y ∈ ℝᵐ` of the product `ℝⁿ × ℝᵐ`. -/
def HasMixedWeakGradientY (f : Euc n × Euc m → K) (g : Fin m → Euc n × Euc m → K) : Prop :=
  ∀ φ : Euc n × Euc m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Euc m,
    ∫ z, (fderiv ℝ φ z (0, v)) • f z ∂(volume : Measure (Euc n × Euc m)) =
      -∫ z, φ z • ∑ k, v k • g k z ∂(volume : Measure (Euc n × Euc m))

/-- A mixed jet of orders `(a, b)` on `ℝⁿ × ℝᵐ`: `J w v` represents `∂_X^w ∂_y^v` of `J [] []`
with ordered words; prepending a letter to `w` (to `v`) differentiates in `X` (in `y`). Every
member of the rectangle `|w| ≤ a`, `|v| ≤ b` is square integrable on the product, and the
weak-gradient identities in each factor hold inside the rectangle. -/
structure IsMixedSobolevJet (a b : ℕ) (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) :
    Prop where
  memLp : ∀ w v, w.length ≤ a → v.length ≤ b →
    MemLp (J w v) 2 (volume : Measure (Euc n × Euc m))
  weakX : ∀ w v, w.length < a → v.length ≤ b →
    HasMixedWeakGradientX (J w v) (fun j => J (j :: w) v)
  weakY : ∀ w v, w.length ≤ a → v.length < b →
    HasMixedWeakGradientY (J w v) (fun k => J w (k :: v))

/-- Ordered mixed seminorms: `mixedJetIntegral J i l w v` is the sum of `∫ ‖J (z ++ w) (t ++ v)‖²`
over all words `z` of length `i` and `t` of length `l`. -/
def mixedJetIntegral (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) :
    ℕ → ℕ → List (Fin n) → List (Fin m) → ℝ
  | 0, 0, w, v => ∫ z, ‖J w v z‖ ^ 2 ∂(volume : Measure (Euc n × Euc m))
  | 0, l + 1, w, v => ∑ k, mixedJetIntegral J 0 l w (k :: v)
  | i + 1, l, w, v => ∑ j, mixedJetIntegral J i l (j :: w) v

/-- The full squared mixed norm of `H_X^a H_y^b`. -/
def mixedJetNormSq (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) (a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1), mixedJetIntegral J i l [] []

open Classical in
/-- The slice `y ↦ f (X, y)` as an element of `L²(ℝᵐ; K)`, and `0` when it is not square
integrable. -/
def mixedSlice (f : Euc n × Euc m → K) (X : Euc n) : Lp K 2 (volume : Measure (Euc m)) :=
  if h : MemLp (fun y => f (X, y)) 2 (volume : Measure (Euc m)) then h.toLp _ else 0

end Mixed

end Defs

/-! ## Checks -/

section Checks

variable {n : ℕ}

/-- Restricting a mixed jet to `X`-words ending in a fixed word lowers the `X`-order. -/
theorem IsMixedSobolevJet.shiftX {m a b : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K} (hJ : IsMixedSobolevJet a b J)
    (w₀ : List (Fin n)) (i : ℕ) (hi : i + w₀.length ≤ a) :
    IsMixedSobolevJet i b (fun w v => J (w ++ w₀) v) where
  memLp w v hw hv := hJ.memLp (w ++ w₀) v (by simp only [List.length_append]; omega) hv
  weakX w v hw hv := hJ.weakX (w ++ w₀) v (by simp only [List.length_append]; omega) hv
  weakY w v hw hv := hJ.weakY (w ++ w₀) v (by simp only [List.length_append]; omega) hv

/-- Restricting a mixed jet to `y`-words ending in a fixed word lowers the `y`-order. -/
theorem IsMixedSobolevJet.shiftY {m a b : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K} (hJ : IsMixedSobolevJet a b J)
    (v₀ : List (Fin m)) (l : ℕ) (hl : l + v₀.length ≤ b) :
    IsMixedSobolevJet a l (fun w v => J w (v ++ v₀)) where
  memLp w v hw hv := hJ.memLp w (v ++ v₀) hw (by simp only [List.length_append]; omega)
  weakX w v hw hv := hJ.weakX w (v ++ v₀) hw (by simp only [List.length_append]; omega)
  weakY w v hw hv := hJ.weakY w (v ++ v₀) hw (by simp only [List.length_append]; omega)

end Checks

/-! ## Weak identities on the product under linear operations -/

section MixedWeak

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- One tested weak identity on the product, with an arbitrary direction `u` and coefficients
`c`, is carried by a bounded real-linear map. -/
private theorem sobolevMixed_identity_map_clm [CompleteSpace K] {K' : Type*}
    [NormedAddCommGroup K'] [NormedSpace ℝ K'] [CompleteSpace K'] {ι : Type*} [Fintype ι]
    {f : Euc n × Euc m → K} {g : ι → Euc n × Euc m → K} {φ : Euc n × Euc m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (u : Euc n × Euc m) (c : ι → ℝ)
    (hf : LocallyIntegrable f (volume : Measure (Euc n × Euc m)))
    (hg : ∀ j, LocallyIntegrable (g j) (volume : Measure (Euc n × Euc m)))
    (h : ∫ z, fderiv ℝ φ z u • f z ∂(volume : Measure (Euc n × Euc m)) =
      -∫ z, φ z • ∑ j, c j • g j z ∂(volume : Measure (Euc n × Euc m)))
    (T : K →L[ℝ] K') :
    ∫ z, fderiv ℝ φ z u • T (f z) ∂(volume : Measure (Euc n × Euc m)) =
      -∫ z, φ z • ∑ j, c j • T (g j z) ∂(volume : Measure (Euc n × Euc m)) := by
  have hA : Integrable (fun z => fderiv ℝ φ z u • f z) (volume : Measure (Euc n × Euc m)) :=
    hf.integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ u)
  have hB : Integrable (fun z => φ z • ∑ j, c j • g j z) (volume : Measure (Euc n × Euc m)) :=
    LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (locallyIntegrable_finsetSum _ fun j _ => (hg j).smul (c j)) hφ.continuous hc
  have e1 : ∫ z, fderiv ℝ φ z u • T (f z) ∂(volume : Measure (Euc n × Euc m)) =
      T (∫ z, fderiv ℝ φ z u • f z ∂(volume : Measure (Euc n × Euc m))) := by
    rw [← T.integral_comp_comm hA]
    simp only [map_smul]
  have e2 : ∫ z, φ z • ∑ j, c j • T (g j z) ∂(volume : Measure (Euc n × Euc m)) =
      T (∫ z, φ z • ∑ j, c j • g j z ∂(volume : Measure (Euc n × Euc m))) := by
    rw [← T.integral_comp_comm hB]
    simp only [map_smul, map_sum]
  rw [e1, e2, h, map_neg]

/-- The sum of two tested weak identities on the product. -/
private theorem sobolevMixed_identity_add {ι : Type*} [Fintype ι]
    {f f' : Euc n × Euc m → K} {g g' : ι → Euc n × Euc m → K} {φ : Euc n × Euc m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (u : Euc n × Euc m) (c : ι → ℝ)
    (hf : LocallyIntegrable f (volume : Measure (Euc n × Euc m)))
    (hf' : LocallyIntegrable f' (volume : Measure (Euc n × Euc m)))
    (hg : ∀ j, LocallyIntegrable (g j) (volume : Measure (Euc n × Euc m)))
    (hg' : ∀ j, LocallyIntegrable (g' j) (volume : Measure (Euc n × Euc m)))
    (h : ∫ z, fderiv ℝ φ z u • f z ∂(volume : Measure (Euc n × Euc m)) =
      -∫ z, φ z • ∑ j, c j • g j z ∂(volume : Measure (Euc n × Euc m)))
    (h' : ∫ z, fderiv ℝ φ z u • f' z ∂(volume : Measure (Euc n × Euc m)) =
      -∫ z, φ z • ∑ j, c j • g' j z ∂(volume : Measure (Euc n × Euc m))) :
    ∫ z, fderiv ℝ φ z u • (f z + f' z) ∂(volume : Measure (Euc n × Euc m)) =
      -∫ z, φ z • ∑ j, c j • (g j z + g' j z) ∂(volume : Measure (Euc n × Euc m)) := by
  have hA (F : Euc n × Euc m → K) (hF : LocallyIntegrable F (volume : Measure (Euc n × Euc m))) :
      Integrable (fun z => fderiv ℝ φ z u • F z) (volume : Measure (Euc n × Euc m)) :=
    hF.integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ u)
  have hB (G : ι → Euc n × Euc m → K)
      (hG : ∀ j, LocallyIntegrable (G j) (volume : Measure (Euc n × Euc m))) :
      Integrable (fun z => φ z • ∑ j, c j • G j z) (volume : Measure (Euc n × Euc m)) :=
    LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (locallyIntegrable_finsetSum _ fun j _ => (hG j).smul (c j)) hφ.continuous hc
  simp only [smul_add, Finset.sum_add_distrib, integral_add (hA f hf) (hA f' hf'),
    integral_add (hB g hg) (hB g' hg'), h, h', neg_add]

/-- A real multiple of a tested weak identity on the product. -/
private theorem sobolevMixed_identity_smul {ι : Type*} [Fintype ι]
    {f : Euc n × Euc m → K} {g : ι → Euc n × Euc m → K} {φ : Euc n × Euc m → ℝ}
    (u : Euc n × Euc m) (c : ι → ℝ)
    (h : ∫ z, fderiv ℝ φ z u • f z ∂(volume : Measure (Euc n × Euc m)) =
      -∫ z, φ z • ∑ j, c j • g j z ∂(volume : Measure (Euc n × Euc m))) (r : ℝ) :
    ∫ z, fderiv ℝ φ z u • (r • f z) ∂(volume : Measure (Euc n × Euc m)) =
      -∫ z, φ z • ∑ j, c j • (r • g j z) ∂(volume : Measure (Euc n × Euc m)) := by
  calc ∫ z, fderiv ℝ φ z u • (r • f z) ∂(volume : Measure (Euc n × Euc m))
        = ∫ z, r • (fderiv ℝ φ z u • f z) ∂(volume : Measure (Euc n × Euc m)) := by
        congr 1
        funext z
        exact smul_comm _ _ _
    _ = r • -∫ z, φ z • ∑ j, c j • g j z ∂(volume : Measure (Euc n × Euc m)) := by
        rw [integral_smul, h]
    _ = -∫ z, r • (φ z • ∑ j, c j • g j z) ∂(volume : Measure (Euc n × Euc m)) := by
        rw [integral_smul, smul_neg]
    _ = -∫ z, φ z • ∑ j, c j • (r • g j z) ∂(volume : Measure (Euc n × Euc m)) := by
        congr 2
        funext z
        rw [smul_comm r (φ z), Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => (smul_comm _ _ _).symm

/-- A bounded real-linear map carries an `X`-weak gradient identity of locally integrable
functions to the identity of the images. -/
theorem HasMixedWeakGradientX.map_clm [CompleteSpace K] {K' : Type*} [NormedAddCommGroup K']
    [NormedSpace ℝ K'] [CompleteSpace K'] {f : Euc n × Euc m → K} {g : Fin n → Euc n × Euc m → K}
    (hw : HasMixedWeakGradientX f g) (hf : LocallyIntegrable f (volume : Measure (Euc n × Euc m)))
    (hg : ∀ j, LocallyIntegrable (g j) (volume : Measure (Euc n × Euc m))) (T : K →L[ℝ] K') :
    HasMixedWeakGradientX (fun z => T (f z)) (fun j z => T (g j z)) :=
  fun φ hφ hc v => sobolevMixed_identity_map_clm hφ hc (v, 0) (fun j => v j) hf hg (hw φ hφ hc v) T

/-- A bounded real-linear map carries a `y`-weak gradient identity of locally integrable
functions to the identity of the images. -/
theorem HasMixedWeakGradientY.map_clm [CompleteSpace K] {K' : Type*} [NormedAddCommGroup K']
    [NormedSpace ℝ K'] [CompleteSpace K'] {f : Euc n × Euc m → K} {g : Fin m → Euc n × Euc m → K}
    (hw : HasMixedWeakGradientY f g) (hf : LocallyIntegrable f (volume : Measure (Euc n × Euc m)))
    (hg : ∀ k, LocallyIntegrable (g k) (volume : Measure (Euc n × Euc m))) (T : K →L[ℝ] K') :
    HasMixedWeakGradientY (fun z => T (f z)) (fun k z => T (g k z)) :=
  fun φ hφ hc v => sobolevMixed_identity_map_clm hφ hc (0, v) (fun k => v k) hf hg (hw φ hφ hc v) T

/-- The sum of two `X`-weak gradient identities of locally integrable functions. -/
theorem HasMixedWeakGradientX.add {f f' : Euc n × Euc m → K} {g g' : Fin n → Euc n × Euc m → K}
    (hw : HasMixedWeakGradientX f g) (hw' : HasMixedWeakGradientX f' g')
    (hf : LocallyIntegrable f (volume : Measure (Euc n × Euc m)))
    (hf' : LocallyIntegrable f' (volume : Measure (Euc n × Euc m)))
    (hg : ∀ j, LocallyIntegrable (g j) (volume : Measure (Euc n × Euc m)))
    (hg' : ∀ j, LocallyIntegrable (g' j) (volume : Measure (Euc n × Euc m))) :
    HasMixedWeakGradientX (fun z => f z + f' z) (fun j z => g j z + g' j z) :=
  fun φ hφ hc v => sobolevMixed_identity_add hφ hc (v, 0) (fun j => v j) hf hf' hg hg'
    (hw φ hφ hc v) (hw' φ hφ hc v)

/-- The sum of two `y`-weak gradient identities of locally integrable functions. -/
theorem HasMixedWeakGradientY.add {f f' : Euc n × Euc m → K} {g g' : Fin m → Euc n × Euc m → K}
    (hw : HasMixedWeakGradientY f g) (hw' : HasMixedWeakGradientY f' g')
    (hf : LocallyIntegrable f (volume : Measure (Euc n × Euc m)))
    (hf' : LocallyIntegrable f' (volume : Measure (Euc n × Euc m)))
    (hg : ∀ k, LocallyIntegrable (g k) (volume : Measure (Euc n × Euc m)))
    (hg' : ∀ k, LocallyIntegrable (g' k) (volume : Measure (Euc n × Euc m))) :
    HasMixedWeakGradientY (fun z => f z + f' z) (fun k z => g k z + g' k z) :=
  fun φ hφ hc v => sobolevMixed_identity_add hφ hc (0, v) (fun k => v k) hf hf' hg hg'
    (hw φ hφ hc v) (hw' φ hφ hc v)

/-- A real multiple of an `X`-weak gradient identity. No integrability is needed. -/
theorem HasMixedWeakGradientX.smul {f : Euc n × Euc m → K} {g : Fin n → Euc n × Euc m → K}
    (hw : HasMixedWeakGradientX f g) (r : ℝ) :
    HasMixedWeakGradientX (fun z => r • f z) (fun j z => r • g j z) :=
  fun φ hφ hc v => sobolevMixed_identity_smul (v, 0) (fun j => v j) (hw φ hφ hc v) r

/-- A real multiple of a `y`-weak gradient identity. No integrability is needed. -/
theorem HasMixedWeakGradientY.smul {f : Euc n × Euc m → K} {g : Fin m → Euc n × Euc m → K}
    (hw : HasMixedWeakGradientY f g) (r : ℝ) :
    HasMixedWeakGradientY (fun z => r • f z) (fun k z => r • g k z) :=
  fun φ hφ hc v => sobolevMixed_identity_smul (0, v) (fun k => v k) (hw φ hφ hc v) r

end MixedWeak

/-! ## Mixed jets under linear operations (D1) -/

section MixedJets

variable {n m a b : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

private theorem IsMixedSobolevJet.locInt {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K}
    (hJ : IsMixedSobolevJet a b J) {w : List (Fin n)} {v : List (Fin m)} (hw : w.length ≤ a)
    (hv : v.length ≤ b) : LocallyIntegrable (J w v) (volume : Measure (Euc n × Euc m)) :=
  (hJ.memLp w v hw hv).locallyIntegrable (by norm_num)

/-- A real multiple of a mixed jet is a mixed jet. -/
theorem IsMixedSobolevJet.smul {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K}
    (hJ : IsMixedSobolevJet a b J) (c : ℝ) : IsMixedSobolevJet a b (fun w v z => c • J w v z) where
  memLp w v hw hv := (hJ.memLp w v hw hv).const_smul c
  weakX w v hw hv := (hJ.weakX w v hw hv).smul c
  weakY w v hw hv := (hJ.weakY w v hw hv).smul c

/-- The sum of two mixed jets is a mixed jet. -/
theorem IsMixedSobolevJet.add {J J' : List (Fin n) → List (Fin m) → Euc n × Euc m → K}
    (hJ : IsMixedSobolevJet a b J) (hJ' : IsMixedSobolevJet a b J') :
    IsMixedSobolevJet a b (fun w v z => J w v z + J' w v z) where
  memLp w v hw hv := (hJ.memLp w v hw hv).add (hJ'.memLp w v hw hv)
  weakX w v hw hv := (hJ.weakX w v hw hv).add (hJ'.weakX w v hw hv) (hJ.locInt hw.le hv)
    (hJ'.locInt hw.le hv) (fun _ => hJ.locInt (by simp only [List.length_cons]; omega) hv)
    (fun _ => hJ'.locInt (by simp only [List.length_cons]; omega) hv)
  weakY w v hw hv := (hJ.weakY w v hw hv).add (hJ'.weakY w v hw hv) (hJ.locInt hw hv.le)
    (hJ'.locInt hw hv.le) (fun _ => hJ.locInt hw (by simp only [List.length_cons]; omega))
    (fun _ => hJ'.locInt hw (by simp only [List.length_cons]; omega))

/-- The negative of a mixed jet is a mixed jet. -/
theorem IsMixedSobolevJet.neg {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K}
    (hJ : IsMixedSobolevJet a b J) : IsMixedSobolevJet a b (fun w v z => -J w v z) := by
  simpa only [neg_one_smul] using hJ.smul (-1)

/-- The difference of two mixed jets is a mixed jet. -/
theorem IsMixedSobolevJet.sub {J J' : List (Fin n) → List (Fin m) → Euc n × Euc m → K}
    (hJ : IsMixedSobolevJet a b J) (hJ' : IsMixedSobolevJet a b J') :
    IsMixedSobolevJet a b (fun w v z => J w v z - J' w v z) := by
  simpa only [sub_eq_add_neg] using hJ.add hJ'.neg

/-- A bounded real-linear map carries a mixed jet to a mixed jet. -/
theorem IsMixedSobolevJet.map_clm [CompleteSpace K] {K' : Type*} [NormedAddCommGroup K']
    [NormedSpace ℝ K'] [CompleteSpace K'] {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K}
    (hJ : IsMixedSobolevJet a b J) (T : K →L[ℝ] K') :
    IsMixedSobolevJet a b (fun w v z => T (J w v z)) where
  memLp w v hw hv := T.comp_memLp' (hJ.memLp w v hw hv)
  weakX w v hw hv := (hJ.weakX w v hw hv).map_clm (hJ.locInt hw.le hv)
    (fun _ => hJ.locInt (by simp only [List.length_cons]; omega) hv) T
  weakY w v hw hv := (hJ.weakY w v hw hv).map_clm (hJ.locInt hw hv.le)
    (fun _ => hJ.locInt hw (by simp only [List.length_cons]; omega)) T

omit [NormedSpace ℝ K] in
/-- The ordered mixed seminorms are nonnegative. -/
theorem mixedJetIntegral_nonneg (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) :
    ∀ (i l : ℕ) (w : List (Fin n)) (v : List (Fin m)), 0 ≤ mixedJetIntegral J i l w v
  | 0, 0, w, v => by
    rw [mixedJetIntegral]
    exact integral_nonneg fun _ => sq_nonneg _
  | 0, l + 1, w, v => by
    rw [mixedJetIntegral]
    exact Finset.sum_nonneg fun k _ => mixedJetIntegral_nonneg J 0 l w (k :: v)
  | i + 1, l, w, v => by
    rw [mixedJetIntegral]
    exact Finset.sum_nonneg fun j _ => mixedJetIntegral_nonneg J i l (j :: w) v

omit [NormedSpace ℝ K] in
/-- The full mixed norm is nonnegative. -/
theorem mixedJetNormSq_nonneg (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) (a b : ℕ) :
    0 ≤ mixedJetNormSq J a b :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => mixedJetIntegral_nonneg J i l [] []

/-- The ordered mixed seminorms of the image of a mixed jet under a bounded real-linear map, at
every level inside the rectangle of the jet. -/
theorem mixedJetIntegral_map_clm_le {K' : Type*} [NormedAddCommGroup K'] [NormedSpace ℝ K']
    {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K} (hJ : IsMixedSobolevJet a b J)
    (T : K →L[ℝ] K') :
    ∀ (i l : ℕ) (w : List (Fin n)) (v : List (Fin m)), i + w.length ≤ a → l + v.length ≤ b →
      mixedJetIntegral (fun w v z => T (J w v z)) i l w v ≤ ‖T‖ ^ 2 * mixedJetIntegral J i l w v
  | 0, 0, w, v, hw, hv => by
    rw [mixedJetIntegral, mixedJetIntegral, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
      (((hJ.memLp w v (by omega) (by omega)).integrable_norm_pow (by norm_num)).const_mul _)
      (ae_of_all _ fun z => ?_)
    change ‖T (J w v z)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖J w v z‖ ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  | 0, l + 1, w, v, hw, hv => by
    rw [mixedJetIntegral, mixedJetIntegral, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mixedJetIntegral_map_clm_le hJ T 0 l w (k :: v) hw (by simp only [List.length_cons]; omega)
  | i + 1, l, w, v, hw, hv => by
    rw [mixedJetIntegral, mixedJetIntegral, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mixedJetIntegral_map_clm_le hJ T i l (j :: w) v (by simp only [List.length_cons]; omega) hv

/-- The full mixed norm of the image of a mixed jet under a bounded real-linear map. -/
theorem mixedJetNormSq_map_clm_le {K' : Type*} [NormedAddCommGroup K'] [NormedSpace ℝ K']
    {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K} (hJ : IsMixedSobolevJet a b J)
    (T : K →L[ℝ] K') :
    mixedJetNormSq (fun w v z => T (J w v z)) a b ≤ ‖T‖ ^ 2 * mixedJetNormSq J a b := by
  rw [mixedJetNormSq, mixedJetNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hl' : l ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  exact mixedJetIntegral_map_clm_le hJ T i l [] [] (by simpa using hi') (by simpa using hl')

omit [NormedSpace ℝ K] in
/-- Each mixed seminorm inside the rectangle is bounded by the full mixed norm. -/
theorem mixedJetIntegral_le_mixedJetNormSq (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K)
    {i l : ℕ} (hi : i ≤ a) (hl : l ≤ b) : mixedJetIntegral J i l [] [] ≤ mixedJetNormSq J a b := by
  rw [mixedJetNormSq]
  calc mixedJetIntegral J i l [] []
        ≤ ∑ l' ∈ Finset.range (b + 1), mixedJetIntegral J i l' [] [] :=
        Finset.single_le_sum (fun l' _ => mixedJetIntegral_nonneg J i l' [] [])
          (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
    _ ≤ _ := Finset.single_le_sum
        (f := fun i' => ∑ l' ∈ Finset.range (b + 1), mixedJetIntegral J i' l' [] [])
        (fun i' _ => Finset.sum_nonneg fun l' _ => mixedJetIntegral_nonneg J i' l' [] [])
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

omit [NormedSpace ℝ K] in
/-- The `y`-recursion of the mixed seminorms at every `X`-order: one `y`-letter is peeled off
first, whatever the `X`-order. -/
theorem mixedJetIntegral_succ_right (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) :
    ∀ (i l : ℕ) (w : List (Fin n)) (v : List (Fin m)),
      mixedJetIntegral J i (l + 1) w v = ∑ k, mixedJetIntegral J i l w (k :: v)
  | 0, l, w, v => by rw [mixedJetIntegral]
  | i + 1, l, w, v => by
    have h1 : mixedJetIntegral J (i + 1) (l + 1) w v =
        ∑ j, mixedJetIntegral J i (l + 1) (j :: w) v := by
      rw [mixedJetIntegral]
    have h2 : ∀ k, mixedJetIntegral J (i + 1) l w (k :: v) =
        ∑ j, mixedJetIntegral J i l (j :: w) (k :: v) := fun k => by
      rw [mixedJetIntegral]
    rw [h1, Finset.sum_congr rfl fun j _ => mixedJetIntegral_succ_right J i l (j :: w) v,
      Finset.sum_comm, Finset.sum_congr rfl fun k _ => (h2 k).symm]

end MixedJets

/-! ## Slices -/

section Slices

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K]

/-- A square integrable slice is the `L²` class of `y ↦ f (X, y)`. -/
theorem mixedSlice_of_memLp {f : Euc n × Euc m → K} {X : Euc n}
    (h : MemLp (fun y => f (X, y)) 2 (volume : Measure (Euc m))) :
    mixedSlice f X = h.toLp _ := by
  simp only [mixedSlice, h, ↓reduceDIte]

/-- A slice that is not square integrable is `0`. -/
theorem mixedSlice_of_not_memLp {f : Euc n × Euc m → K} {X : Euc n}
    (h : ¬ MemLp (fun y => f (X, y)) 2 (volume : Measure (Euc m))) : mixedSlice f X = 0 := by
  simp only [mixedSlice, h, ↓reduceDIte]

/-- A square integrable slice is a.e. the function `y ↦ f (X, y)`. -/
theorem coeFn_mixedSlice {f : Euc n × Euc m → K} {X : Euc n}
    (h : MemLp (fun y => f (X, y)) 2 (volume : Measure (Euc m))) :
    ⇑(mixedSlice f X) =ᵐ[(volume : Measure (Euc m))] fun y => f (X, y) := by
  rw [mixedSlice_of_memLp h]
  exact h.coeFn_toLp

/-- The slices of a square integrable function on the product are square integrable for almost
every `X`. -/
theorem ae_memLp_mixedSlice {f : Euc n × Euc m → K}
    (hf : MemLp f 2 (volume : Measure (Euc n × Euc m))) :
    ∀ᵐ X ∂(volume : Measure (Euc n)), MemLp (fun y => f (X, y)) 2 (volume : Measure (Euc m)) := by
  have hi : Integrable (fun z => ‖f z‖ ^ 2)
      ((volume : Measure (Euc n)).prod (volume : Measure (Euc m))) :=
    hf.integrable_norm_pow (by norm_num)
  have hm : AEStronglyMeasurable f ((volume : Measure (Euc n)).prod (volume : Measure (Euc m))) :=
    hf.aestronglyMeasurable
  filter_upwards [hi.prod_right_ae, hm.prodMk_left] with X h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).2 h1

/-- Slices of a.e. equal functions on the product agree for almost every `X`. -/
theorem mixedSlice_ae_eq {f g : Euc n × Euc m → K}
    (h : f =ᵐ[(volume : Measure (Euc n × Euc m))] g) :
    ∀ᵐ X ∂(volume : Measure (Euc n)), mixedSlice f X = mixedSlice g X := by
  have h' : ∀ᵐ z ∂((volume : Measure (Euc n)).prod (volume : Measure (Euc m))), f z = g z := h
  filter_upwards [Measure.ae_ae_of_ae_prod h'] with X hX
  by_cases hf : MemLp (fun y => f (X, y)) 2 (volume : Measure (Euc m))
  · have hg : MemLp (fun y => g (X, y)) 2 (volume : Measure (Euc m)) := hf.ae_eq hX
    rw [mixedSlice_of_memLp hf, mixedSlice_of_memLp hg]
    exact MemLp.toLp_congr hf hg hX
  · have hg : ¬ MemLp (fun y => g (X, y)) 2 (volume : Measure (Euc m)) :=
      fun hg => hf (hg.ae_eq (hX.mono fun _ hy => hy.symm))
    rw [mixedSlice_of_not_memLp hf, mixedSlice_of_not_memLp hg]

/-- The coefficient function of a finite sum in `Lp` is a.e. the sum of the coefficient
functions. -/
private theorem sobolevMixed_coeFn_sum {ι : Type*} (s : Finset ι)
    (u : ι → Lp K 2 (volume : Measure (Euc m))) :
    ⇑(∑ i ∈ s, u i) =ᵐ[(volume : Measure (Euc m))] ∑ i ∈ s, ⇑(u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero K 2 _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.rfl.add ih)

/-- Slices commute with finite real linear combinations, for almost every `X`. -/
theorem mixedSlice_sum_smul [NormedSpace ℝ K] {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {g : ι → Euc n × Euc m → K}
    (hg : ∀ j, MemLp (g j) 2 (volume : Measure (Euc n × Euc m))) :
    ∀ᵐ X ∂(volume : Measure (Euc n)),
      ∑ j, c j • mixedSlice (g j) X = mixedSlice (fun z => ∑ j, c j • g j z) X := by
  have hall : ∀ᵐ X ∂(volume : Measure (Euc n)),
      ∀ j, MemLp (fun y => g j (X, y)) 2 (volume : Measure (Euc m)) := by
    classical
    exact ae_all_iff.2 fun j => ae_memLp_mixedSlice (hg j)
  filter_upwards [hall] with X hX
  have hS : MemLp (fun y => ∑ j, c j • g j (X, y)) 2 (volume : Measure (Euc m)) :=
    memLp_finsetSum _ fun j _ => (hX j).const_smul (c j)
  rw [mixedSlice_of_memLp (f := fun z => ∑ j, c j • g j z) hS]
  refine Lp.ext ((sobolevMixed_coeFn_sum _ _).trans
    (Filter.EventuallyEq.trans ?_ hS.coeFn_toLp.symm))
  have hj : ∀ᵐ y ∂(volume : Measure (Euc m)),
      ∀ j, (c j • mixedSlice (g j) X) y = c j • g j (X, y) := by
    classical
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [Lp.coeFn_smul (c j) (mixedSlice (g j) X), coeFn_mixedSlice (hX j)]
      with y h1 h2
    rw [h1, Pi.smul_apply, h2]
  filter_upwards [hj] with y hy
  simp only [Finset.sum_apply, hy]

/-- The slice at `-X` is the slice at `X` of the reflected function. -/
theorem mixedSlice_comp_neg (f : Euc n × Euc m → K) (X : Euc n) :
    mixedSlice (fun z => f (-z.1, z.2)) X = mixedSlice f (-X) := by
  unfold mixedSlice
  rfl

end Slices

section SliceNorm

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The `L²` inner product of a square integrable slice with `u` is the integral over `y`. -/
theorem inner_mixedSlice {f : Euc n × Euc m → K} {X : Euc n}
    (h : MemLp (fun y => f (X, y)) 2 (volume : Measure (Euc m)))
    (u : Lp K 2 (volume : Measure (Euc m))) :
    inner ℝ (mixedSlice f X) u = ∫ y, inner ℝ (f (X, y)) (u y) ∂(volume : Measure (Euc m)) := by
  rw [L2.inner_def]
  exact integral_congr_ae ((coeFn_mixedSlice h).mono fun y hy => by simp only [hy])

/-- The squared `L²` norm of a square integrable slice is the integral over `y`. -/
theorem norm_sq_mixedSlice {f : Euc n × Euc m → K} {X : Euc n}
    (h : MemLp (fun y => f (X, y)) 2 (volume : Measure (Euc m))) :
    ‖mixedSlice f X‖ ^ 2 = ∫ y, ‖f (X, y)‖ ^ 2 ∂(volume : Measure (Euc m)) := by
  rw [← real_inner_self_eq_norm_sq, inner_mixedSlice h]
  refine integral_congr_ae ((coeFn_mixedSlice h).mono fun y hy => ?_)
  simp only [hy, real_inner_self_eq_norm_sq]

end SliceNorm

/-! ## Measurability of the slices -/

section SliceMeasurable

variable {n m : ℕ}

/-- The slices of a strongly measurable function with values in a separable space form a strongly
measurable map into `L²(ℝᵐ; K)`. -/
private theorem sobolevMixed_stronglyMeasurable_slice {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [TopologicalSpace.SeparableSpace K] {g : Euc n × Euc m → K}
    (hg : StronglyMeasurable g) : StronglyMeasurable (mixedSlice g) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : MeasurableSpace (Lp K 2 (volume : Measure (Euc m))) := borel _
  have : BorelSpace (Lp K 2 (volume : Measure (Euc m))) := ⟨rfl⟩
  refine Measurable.stronglyMeasurable (measurable_of_dist fun b => ?_)
  set A := {X : Euc n | MemLp (fun y => g (X, y)) 2 (volume : Measure (Euc m))}
  have hsl : ∀ X, StronglyMeasurable fun y => g (X, y) := fun X =>
    hg.comp_measurable measurable_prodMk_left
  have hA : MeasurableSet A := by
    have hAeq : A = {X | Integrable (fun y => ‖g (X, y)‖ ^ 2) (volume : Measure (Euc m))} := by
      ext X
      exact memLp_two_iff_integrable_sq_norm (hsl X).aestronglyMeasurable
    rw [hAeq]
    exact measurableSet_integrable (f := fun X y => ‖g (X, y)‖ ^ 2) (hg.norm.pow 2)
  have hN : Measurable fun X => ∫ y, ‖g (X, y)‖ ^ 2 ∂(volume : Measure (Euc m)) :=
    ((hg.norm.pow 2).integral_prod_right' (ν := (volume : Measure (Euc m)))).measurable
  have hb : StronglyMeasurable fun z : Euc n × Euc m => b z.2 :=
    (Lp.stronglyMeasurable b).comp_measurable measurable_snd
  have hgb : StronglyMeasurable fun z : Euc n × Euc m => inner ℝ (g z) (b z.2) :=
    StronglyMeasurable.inner (𝕜 := ℝ) hg hb
  have hI : Measurable fun X => ∫ y, inner ℝ (g (X, y)) (b y) ∂(volume : Measure (Euc m)) :=
    (hgb.integral_prod_right' (ν := (volume : Measure (Euc m)))).measurable
  let G : Euc n → ℝ := fun X => Real.sqrt ((∫ y, ‖g (X, y)‖ ^ 2 ∂(volume : Measure (Euc m))) -
      2 * (∫ y, inner ℝ (g (X, y)) (b y) ∂(volume : Measure (Euc m))) + ‖b‖ ^ 2)
  have hG : Measurable G := ((hN.sub (measurable_const.mul hI)).add measurable_const).sqrt
  have heq : (fun X => dist (mixedSlice g X) b) = A.piecewise G (fun _ => ‖b‖) := by
    funext X
    by_cases hX : X ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hX, dist_eq_norm]
      have hsq : ‖mixedSlice g X - b‖ ^ 2 = (∫ y, ‖g (X, y)‖ ^ 2 ∂(volume : Measure (Euc m))) -
          2 * (∫ y, inner ℝ (g (X, y)) (b y) ∂(volume : Measure (Euc m))) + ‖b‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sq_mixedSlice hX, inner_mixedSlice hX]
      simp only [G, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hX, mixedSlice_of_not_memLp hX, dist_zero_left]
  rw [heq]
  exact Measurable.piecewise hA hG measurable_const

/-- The slices of an a.e. strongly measurable function on the product form an a.e. strongly
measurable map into `L²(ℝᵐ; K)`. No separability of `K` is needed: a strongly measurable version
takes values in the closed span of its range, which is separable. -/
theorem aestronglyMeasurable_mixedSlice {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {f : Euc n × Euc m → K}
    (hf : AEStronglyMeasurable f (volume : Measure (Euc n × Euc m))) :
    AEStronglyMeasurable (mixedSlice f) (volume : Measure (Euc n)) := by
  classical
  set g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  let K₀ : Submodule ℝ K := (Submodule.span ℝ (Set.range g)).topologicalClosure
  have hsep : TopologicalSpace.IsSeparable (K₀ : Set K) := by
    rw [Submodule.topologicalClosure_coe]
    exact hg.isSeparable_range.span.closure
  have : TopologicalSpace.SeparableSpace K₀ := hsep.separableSpace
  have hmem : ∀ z, g z ∈ K₀ := fun z =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self z))
  let g₀ : Euc n × Euc m → K₀ := fun z => ⟨g z, hmem z⟩
  have hg₀ : AEStronglyMeasurable g₀ (volume : Measure (Euc n × Euc m)) :=
    (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).1 hg.aestronglyMeasurable
  set g₁ := hg₀.mk g₀
  have hg₁ : StronglyMeasurable g₁ := hg₀.stronglyMeasurable_mk
  have hfg : f =ᵐ[(volume : Measure (Euc n × Euc m))] fun z => ((g₁ z : K₀) : K) := by
    filter_upwards [hf.ae_eq_mk, hg₀.ae_eq_mk] with z h1 h2
    rw [h1]
    exact congrArg Subtype.val h2
  let ι : Lp K₀ 2 (volume : Measure (Euc m)) →L[ℝ] Lp K 2 (volume : Measure (Euc m)) :=
    K₀.subtypeL.compLpL 2 _
  have hslice : ∀ X, mixedSlice (fun z => ((g₁ z : K₀) : K)) X = ι (mixedSlice g₁ X) := by
    intro X
    have hsm : AEStronglyMeasurable (fun y => g₁ (X, y)) (volume : Measure (Euc m)) :=
      (hg₁.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    by_cases h : MemLp (fun y => g₁ (X, y)) 2 (volume : Measure (Euc m))
    · have h' : MemLp (fun y => ((g₁ (X, y) : K₀) : K)) 2 (volume : Measure (Euc m)) :=
        K₀.subtypeL.comp_memLp' h
      rw [mixedSlice_of_memLp (f := fun z => ((g₁ z : K₀) : K)) h', mixedSlice_of_memLp h]
      refine Lp.ext (h'.coeFn_toLp.trans ?_)
      filter_upwards [K₀.subtypeL.coeFn_compLpL (μ := (volume : Measure (Euc m))) (h.toLp _),
        h.coeFn_toLp] with y h1 h2
      rw [h1, h2]
      rfl
    · have h' : ¬ MemLp (fun y => ((g₁ (X, y) : K₀) : K)) 2 (volume : Measure (Euc m)) :=
        fun h' => h (h'.of_le hsm (ae_of_all _ fun y => le_of_eq (Submodule.norm_coe _).symm))
      rw [mixedSlice_of_not_memLp (f := fun z => ((g₁ z : K₀) : K)) h',
        mixedSlice_of_not_memLp h, map_zero]
  refine ⟨fun X => ι (mixedSlice g₁ X),
    ι.continuous.comp_stronglyMeasurable (sobolevMixed_stronglyMeasurable_slice hg₁), ?_⟩
  filter_upwards [mixedSlice_ae_eq hfg] with X hX
  rw [hX, hslice]

/-- The slices of a square integrable function on the product form a square integrable map into
`L²(ℝᵐ; K)`. -/
theorem memLp_mixedSlice {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {f : Euc n × Euc m → K} (hf : MemLp f 2 (volume : Measure (Euc n × Euc m))) :
    MemLp (mixedSlice f) 2 (volume : Measure (Euc n)) := by
  refine (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_mixedSlice hf.aestronglyMeasurable)).2 ?_
  have hi : Integrable (fun z => ‖f z‖ ^ 2)
      ((volume : Measure (Euc n)).prod (volume : Measure (Euc m))) :=
    hf.integrable_norm_pow (by norm_num)
  refine hi.integral_prod_left.congr ?_
  filter_upwards [ae_memLp_mixedSlice hf] with X hX
  exact (norm_sq_mixedSlice hX).symm

/-- Energy of the slices: `∫ ‖f(X, ·)‖²_{L²} dX = ∫ ‖f‖²`. -/
theorem integral_norm_sq_mixedSlice {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {f : Euc n × Euc m → K} (hf : MemLp f 2 (volume : Measure (Euc n × Euc m))) :
    ∫ X, ‖mixedSlice f X‖ ^ 2 ∂(volume : Measure (Euc n)) =
      ∫ z, ‖f z‖ ^ 2 ∂(volume : Measure (Euc n × Euc m)) := by
  have hi : Integrable (fun z => ‖f z‖ ^ 2)
      ((volume : Measure (Euc n)).prod (volume : Measure (Euc m))) :=
    hf.integrable_norm_pow (by norm_num)
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_memLp_mixedSlice hf] with X hX
  exact norm_sq_mixedSlice hX

end SliceMeasurable

/-! ## The curried tower (D2) -/

section ProductTests

variable {n m : ℕ}

/-- The product test function `φ(X) ψ(y)` has compact support. -/
private theorem sobolevMixed_hasCompactSupport_prod {φ : Euc n → ℝ} {ψ : Euc m → ℝ}
    (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun z : Euc n × Euc m => φ z.1 * ψ z.2) := by
  refine HasCompactSupport.intro (hφ.isCompact.prod hψ.isCompact) fun z hz => ?_
  rcases not_and_or.1 (Set.mem_prod.not.1 hz) with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

/-- The derivative of the product test function `φ(X) ψ(y)`. -/
private theorem sobolevMixed_fderiv_prod {φ : Euc n → ℝ} {ψ : Euc m → ℝ}
    (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ) (z : Euc n × Euc m) (e : Euc n)
    (e' : Euc m) :
    fderiv ℝ (fun z : Euc n × Euc m => φ z.1 * ψ z.2) z (e, e') =
      fderiv ℝ φ z.1 e * ψ z.2 + φ z.1 * fderiv ℝ ψ z.2 e' := by
  have : ContinuousSMul ℝ (Euc n × Euc m) := Prod.continuousSMul
  have h1 : HasFDerivAt (fun z : Euc n × Euc m => φ z.1)
      ((fderiv ℝ φ z.1).comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc m))) z :=
    (hφ z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : Euc n × Euc m => ψ z.2)
      ((fderiv ℝ ψ z.2).comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc m))) z :=
    (hψ z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h3 : HasFDerivAt (fun z : Euc n × Euc m => φ z.1 * ψ z.2)
      (φ z.1 • (fderiv ℝ ψ z.2).comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc m)) +
        ψ z.2 • (fderiv ℝ φ z.1).comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc m))) z :=
    h1.mul h2
  rw [h3.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

end ProductTests

section Curry

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Pairing with the test vector `ψ ⊗ k` of `L²(ℝᵐ; K)`. -/
private theorem sobolevMixed_test {ψ : Euc m → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (k : K) :
    ∃ t : Lp K 2 (volume : Measure (Euc m)), ∀ u : Lp K 2 (volume : Measure (Euc m)),
      inner ℝ t u = ∫ y, ψ y * inner ℝ k (u y) ∂(volume : Measure (Euc m)) := by
  have hm : MemLp (fun y => ψ y • k) 2 (volume : Measure (Euc m)) :=
    (hψ.smul continuous_const).memLp_of_hasCompactSupport (hc.smul_right (f' := fun _ => k))
  refine ⟨hm.toLp _, fun u => ?_⟩
  rw [L2.inner_def]
  refine integral_congr_ae (hm.coeFn_toLp.mono fun y hy => ?_)
  dsimp only at hy ⊢
  rw [hy, real_inner_smul_left]

variable [CompleteSpace K]

/-- Two elements of `L²(ℝᵐ; K)` agree when their pairings with all test vectors `ψ ⊗ k` agree. -/
private theorem sobolevMixed_Lp_ext {D₁ D₂ : Lp K 2 (volume : Measure (Euc m))}
    (h : ∀ ψ : Euc m → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ k : K,
      ∫ y, ψ y * inner ℝ k (D₁ y) ∂(volume : Measure (Euc m)) =
        ∫ y, ψ y * inner ℝ k (D₂ y) ∂(volume : Measure (Euc m))) : D₁ = D₂ := by
  have hl₁ : LocallyIntegrable (⇑D₁) (volume : Measure (Euc m)) :=
    (Lp.memLp D₁).locallyIntegrable (by norm_num)
  have hl₂ : LocallyIntegrable (⇑D₂) (volume : Measure (Euc m)) :=
    (Lp.memLp D₂).locallyIntegrable (by norm_num)
  refine Lp.ext (ae_eq_of_integral_contDiff_smul_eq hl₁ hl₂ fun ψ hψ hc => ?_)
  have hi₁ : Integrable (fun y => ψ y • D₁ y) (volume : Measure (Euc m)) :=
    hl₁.integrable_smul_left_of_hasCompactSupport hψ.continuous hc
  have hi₂ : Integrable (fun y => ψ y • D₂ y) (volume : Measure (Euc m)) :=
    hl₂.integrable_smul_left_of_hasCompactSupport hψ.continuous hc
  refine ext_inner_left ℝ fun k => ?_
  rw [← integral_inner (𝕜 := ℝ) hi₁ k, ← integral_inner (𝕜 := ℝ) hi₂ k]
  simp only [real_inner_smul_right]
  exact h ψ hψ hc k

/-- Pairing the integral of the weighted slices with a test vector `ψ ⊗ k` is the integral on the
product against the test function `c(X) ψ(y)`. -/
private theorem sobolevMixed_pairing {F : Euc n × Euc m → K}
    (hF : MemLp F 2 (volume : Measure (Euc n × Euc m))) {c : Euc n → ℝ} (hc : Continuous c)
    (hcc : HasCompactSupport c) {ψ : Euc m → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (k : K) :
    ∫ y, ψ y * inner ℝ k ((∫ X, c X • mixedSlice F X ∂(volume : Measure (Euc n))) y)
        ∂(volume : Measure (Euc m)) =
      inner ℝ k (∫ z, (c z.1 * ψ z.2) • F z ∂(volume : Measure (Euc n × Euc m))) := by
  obtain ⟨t, ht⟩ := sobolevMixed_test hψ hψc k
  have hS : Integrable (fun X => c X • mixedSlice F X) (volume : Measure (Euc n)) :=
    ((memLp_mixedSlice hF).locallyIntegrable
      (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hcc
  have hΘ : Continuous (fun z : Euc n × Euc m => c z.1 * ψ z.2) :=
    (hc.comp continuous_fst).mul (hψ.comp continuous_snd)
  have hP : Integrable (fun z => (c z.1 * ψ z.2) • F z) (volume : Measure (Euc n × Euc m)) :=
    (hF.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hΘ
      (sobolevMixed_hasCompactSupport_prod hcc hψc)
  have hP' : Integrable (fun z => inner ℝ k ((c z.1 * ψ z.2) • F z))
      ((volume : Measure (Euc n)).prod (volume : Measure (Euc m))) :=
    hP.const_inner k
  rw [← ht (∫ X, c X • mixedSlice F X ∂(volume : Measure (Euc n))),
    ← integral_inner (𝕜 := ℝ) hS t, ← integral_inner (𝕜 := ℝ) hP k,
    Measure.volume_eq_prod (Euc n) (Euc m), integral_prod _ hP']
  refine integral_congr_ae ?_
  filter_upwards [ae_memLp_mixedSlice hF] with X hX
  rw [real_inner_smul_right, ht, ← integral_const_mul]
  refine integral_congr_ae ((coeFn_mixedSlice hX).mono fun y hy => ?_)
  simp only [hy, real_inner_smul_right]
  ring

/-- An `X`-weak gradient on the product is a weak gradient of the slices, as functions on `ℝⁿ`
with values in `L²(ℝᵐ; K)`. -/
theorem HasMixedWeakGradientX.hasHilbertWeakGradientN_mixedSlice {f : Euc n × Euc m → K}
    {g : Fin n → Euc n × Euc m → K} (hw : HasMixedWeakGradientX f g)
    (hf : MemLp f 2 (volume : Measure (Euc n × Euc m)))
    (hg : ∀ j, MemLp (g j) 2 (volume : Measure (Euc n × Euc m))) :
    HasHilbertWeakGradientN (mixedSlice f) (fun j => mixedSlice (g j)) := by
  intro φ hφ hcφ e
  have hB : ∫ X, φ X • ∑ j, e j • mixedSlice (g j) X ∂(volume : Measure (Euc n)) =
      ∫ X, φ X • mixedSlice (fun z => ∑ j, e j • g j z) X ∂(volume : Measure (Euc n)) := by
    refine integral_congr_ae ?_
    filter_upwards [mixedSlice_sum_smul (fun j => e j) hg] with X hX
    rw [hX]
  rw [hB]
  refine sobolevMixed_Lp_ext fun ψ hψ hcψ k => ?_
  have hG : MemLp (fun z => ∑ j, e j • g j z) 2 (volume : Measure (Euc n × Euc m)) :=
    memLp_finsetSum _ fun j _ => (hg j).const_smul (e j)
  have hΦ := hw (fun z => φ z.1 * ψ z.2) ((hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd))
    (sobolevMixed_hasCompactSupport_prod hcφ hcψ) e
  simp only [sobolevMixed_fderiv_prod (hφ.differentiable (by simp)) (hψ.differentiable (by simp)),
    map_zero, mul_zero, add_zero] at hΦ
  have hneg : ∀ u : Lp K 2 (volume : Measure (Euc m)),
      ∫ y, ψ y * inner ℝ k ((-u) y) ∂(volume : Measure (Euc m)) =
        -∫ y, ψ y * inner ℝ k (u y) ∂(volume : Measure (Euc m)) := by
    intro u
    rw [← integral_neg]
    refine integral_congr_ae ((Lp.coeFn_neg u).mono fun y hy => ?_)
    simp only [hy, Pi.neg_apply, inner_neg_right, mul_neg]
  rw [hneg, sobolevMixed_pairing hf ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hcφ.fderiv_apply ℝ e) hψ.continuous hcψ k,
    sobolevMixed_pairing hG hφ.continuous hcφ hψ.continuous hcψ k, hΦ, inner_neg_right]

end Curry

/-- D2. The curried tower: for each `y`-level `v` with `|v| ≤ b`, the `X`-tower of slices is a jet
of order `a` with values in `L²(ℝᵐ; K)`, with the same ordered seminorms. -/
theorem mixed_curry {n m a b : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K)
    (hJ : IsMixedSobolevJet a b J) (v : List (Fin m)) (hv : v.length ≤ b) :
    IsHilbertSobolevJet a (fun w => mixedSlice (J w v)) ∧
      ∀ k ≤ a,
        hardyJetIntegral (fun w => mixedSlice (J w v)) k [] = mixedJetIntegral J k 0 [] v := by
  refine ⟨⟨fun w hw => memLp_mixedSlice (hJ.memLp w v hw hv), fun w hw =>
    (hJ.weakX w v hw hv).hasHilbertWeakGradientN_mixedSlice (hJ.memLp w v hw.le hv)
      (fun j => hJ.memLp (j :: w) v (by simp only [List.length_cons]; omega) hv)⟩, fun k hk => ?_⟩
  have key : ∀ (k : ℕ) (w : List (Fin n)), k + w.length ≤ a →
      hardyJetIntegral (fun w => mixedSlice (J w v)) k w = mixedJetIntegral J k 0 w v := by
    intro k
    induction k with
    | zero =>
      intro w hw
      rw [hardyJetIntegral, mixedJetIntegral]
      exact integral_norm_sq_mixedSlice (hJ.memLp w v (by omega) hv)
    | succ k ih =>
      intro w hw
      rw [hardyJetIntegral, mixedJetIntegral]
      exact Finset.sum_congr rfl fun j _ => ih (j :: w) (by simp only [List.length_cons]; omega)
  exact key k [] (by simpa using hk)

/-- The full norm of the curried jet of the level `v` is the sum of the mixed seminorms of `y`-order
`0` at that level. -/
theorem hilbertJetNormSq_mixedSlice {n m a b : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K)
    (hJ : IsMixedSobolevJet a b J) (v : List (Fin m)) (hv : v.length ≤ b) :
    hilbertJetNormSq (fun w => mixedSlice (J w v)) a =
      ∑ k ∈ Finset.range (a + 1), mixedJetIntegral J k 0 [] v :=
  Finset.sum_congr rfl fun k hk =>
    (mixed_curry J hJ v hv).2 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

/-! ## Evenness in `X` (D8) -/

section Even

variable {n m : ℕ}

/-- The reflection `(X, y) ↦ (-X, y)` of the product. -/
private def sobolevMixedReflect (n m : ℕ) : (Euc n × Euc m) ≃L[ℝ] (Euc n × Euc m) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ (Euc m))

private theorem sobolevMixedReflect_apply (z : Euc n × Euc m) :
    sobolevMixedReflect n m z = (-z.1, z.2) := rfl

private theorem sobolevMixedReflect_measurePreserving :
    MeasurePreserving (sobolevMixedReflect n m) (volume : Measure (Euc n × Euc m))
      (volume : Measure (Euc n × Euc m)) :=
  ((LinearIsometryEquiv.neg ℝ (E := Euc n)).measurePreserving).prod
    (MeasurePreserving.id (volume : Measure (Euc m)))

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

/-- If `f` is even in `X` and `g` is its weak `y`-gradient, then every `g k` is even in `X`. -/
private theorem sobolevMixed_even_gradY {f : Euc n × Euc m → K} {g : Fin m → Euc n × Euc m → K}
    (hw : HasMixedWeakGradientY f g) (hg : ∀ k, MemLp (g k) 2 (volume : Measure (Euc n × Euc m)))
    (he : ∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), f (-z.1, z.2) = f z) (k : Fin m) :
    ∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), g k (-z.1, z.2) = g k z := by
  set R := sobolevMixedReflect n m
  have hR : MeasurePreserving R (volume : Measure (Euc n × Euc m))
      (volume : Measure (Euc n × Euc m)) := sobolevMixedReflect_measurePreserving
  have hRe : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have hRR : ∀ z, R (R z) = z := fun z => by
    simp only [R, sobolevMixedReflect_apply, neg_neg]
  have hgR : LocallyIntegrable (fun z => g k (R z)) (volume : Measure (Euc n × Euc m)) :=
    ((hg k).comp_measurePreserving hR).locallyIntegrable (by norm_num)
  have hgl : LocallyIntegrable (g k) (volume : Measure (Euc n × Euc m)) :=
    (hg k).locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq hgR hgl fun Φ hΦ hcΦ => ?_
  set e : Euc m := EuclideanSpace.single k 1
  have hsum : ∀ G : Fin m → K, ∑ j, e j • G j = G k := by
    intro G
    simp [e, EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq']
  have hd : ∀ z, fderiv ℝ (fun z => Φ (R z)) z (0, e) = fderiv ℝ Φ (R z) (0, e) := by
    intro z
    have h := R.comp_right_fderiv (f := Φ) (x := z)
    rw [show (fun z => Φ (R z)) = Φ ∘ R from rfl, h]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, R,
      sobolevMixedReflect_apply, neg_zero]
  have h1 := hw (fun z => Φ (R z)) (hΦ.comp R.contDiff) (hcΦ.comp_homeomorph R.toHomeomorph) e
  have h2 := hw Φ hΦ hcΦ e
  simp only [hd, hsum] at h1 h2
  have c1 : ∫ z, fderiv ℝ Φ (R z) (0, e) • f z ∂(volume : Measure (Euc n × Euc m)) =
      ∫ z, fderiv ℝ Φ z (0, e) • f (R z) ∂(volume : Measure (Euc n × Euc m)) := by
    rw [← hR.integral_comp hRe (fun z => fderiv ℝ Φ z (0, e) • f (R z))]
    simp only [hRR]
  have c2 : ∫ z, fderiv ℝ Φ z (0, e) • f (R z) ∂(volume : Measure (Euc n × Euc m)) =
      ∫ z, fderiv ℝ Φ z (0, e) • f z ∂(volume : Measure (Euc n × Euc m)) :=
    integral_congr_ae (he.mono fun z hz => by simp only [R, sobolevMixedReflect_apply, hz])
  have c3 : ∫ z, Φ (R z) • g k z ∂(volume : Measure (Euc n × Euc m)) =
      ∫ z, Φ z • g k (R z) ∂(volume : Measure (Euc n × Euc m)) := by
    rw [← hR.integral_comp hRe (fun z => Φ z • g k (R z))]
    simp only [hRR]
  rw [c1, c2, h2, c3] at h1
  exact (neg_inj.1 h1).symm

/-- Evenness in `X` passes from the base of a mixed jet to every `y`-level. -/
private theorem sobolevMixed_even_levels {a b : ℕ}
    {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K} (hJ : IsMixedSobolevJet a b J)
    (he : ∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), J [] [] (-z.1, z.2) = J [] [] z) :
    ∀ v : List (Fin m), v.length ≤ b →
      ∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), J [] v (-z.1, z.2) = J [] v z
  | [], _ => he
  | k :: v, hv => by
    have hv' : v.length < b := by
      simp only [List.length_cons] at hv
      omega
    exact sobolevMixed_even_gradY (hJ.weakY [] v (Nat.zero_le a) hv')
      (fun k => hJ.memLp [] (k :: v) (Nat.zero_le a) (by simpa using hv'))
      (sobolevMixed_even_levels hJ he v hv'.le) k

end Even

/-- D8. Evenness in `X` passes from the base of a mixed jet to every `y`-level and to its slices. -/
theorem mixed_even_slices {n m a b : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K]
    (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) (hJ : IsMixedSobolevJet a b J)
    (he : ∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), J [] [] (-z.1, z.2) = J [] [] z) :
    ∀ v : List (Fin m), v.length ≤ b →
      ∀ᵐ X ∂(volume : Measure (Euc n)), mixedSlice (J [] v) (-X) = mixedSlice (J [] v) X :=
  fun v hv => (mixedSlice_ae_eq (sobolevMixed_even_levels hJ he v hv)).mono fun X hX => by
    rw [← hX, mixedSlice_comp_neg]

end ThermalCrystals.Ground

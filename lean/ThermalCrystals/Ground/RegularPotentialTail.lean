module

public import ThermalCrystals.Ground.TailClass
public import ThermalCrystals.Ground.HadamardFamily

/-! # Angular tails of a product with a smooth field

Let the tails of degree `e ≤ d` of a function `v` vanish on the axis to the order `min J (e + 1)`.
Then so does the tail of degree `d` of `m v`, for every smooth field `m` of operators
(`exists_regular_tail`). By Hadamard's formula `m = m₀(y) + ∑ xᵢ Rᵢ`. The tail commutes with `m₀`.
In the other terms a coordinate `xᵢ` raises the angular degree by at most one, so only the tail of
degree `d - 1` of `Rᵢ v` enters, and `xᵢ` gives back the missing order. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {U : Set (Euclid 6)} {d : ℕ} {B B' : ℝ} {f g : Euclid 6 → H}

/-- The tail of a function on the region `U`. -/
def regionTail (U : Set (Euclid 6)) (d : ℕ) (f : Euclid 6 → H) : Euclid 6 → H :=
  twoTagTail d (columnOn U f)

theorem columnOn_congr (hf : SquareBound U B f) (hg : SquareBound U B' g) (mU : MeasurableSet U)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → f z = g z) : columnOn U f = columnOn U
        g := by
  refine Lp.ext ?_
  filter_upwards [columnOn_ae hf mU, columnOn_ae hg mU, same] with z h₁ h₂ h₃
  rw [h₁, h₂]
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz, indicator_of_mem hz, h₃ hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

theorem regionTail_congr (hf : SquareBound U B f) (hg : SquareBound U B' g) (mU : MeasurableSet U)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → f z = g z) :
    regionTail U d f = regionTail U d g := by
  rw [regionTail, regionTail, columnOn_congr hf hg mU same]

/-- The tail commutes with a bounded operator of the fibre. -/
theorem twoTagTail_fibre (K : H →L[ℝ] H) (u : Column 6 H) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), twoTagTail d (K.compLpL 2 volume u) z =
        K (twoTagTail d u z) :=
  twoTagTail_field d (A := fun _ => K) aestronglyMeasurable_const (fun _ => le_rfl)
    (K.coeFn_compLpL u)

theorem regionTail_zero (hf : SquareBound U B f) (mU : MeasurableSet U) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → regionTail U 0 f z = f z := by
  filter_upwards [columnOn_eq hf mU] with z h hz
  rw [regionTail, twoTagTail_zero, h hz]

theorem regionTail_add (hf : SquareBound U B f) (hg : SquareBound U B' g) (mU : MeasurableSet U) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      regionTail U d (fun z => f z + g z) z = regionTail U d f z + regionTail U d g z := by
  have split : columnOn U (fun z => f z + g z) = columnOn U f + columnOn U g := by
    refine Lp.ext ?_
    filter_upwards [columnOn_ae hf mU, columnOn_ae hg mU, columnOn_ae (hf.add hg) mU,
      Lp.coeFn_add (columnOn U f) (columnOn U g)] with z h₁ h₂ h₃ h₄
    rw [h₃, h₄, Pi.add_apply, h₁, h₂]
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, indicator_of_notMem hz, add_zero]
  simp only [regionTail, split, map_add]
  exact Lp.coeFn_add _ _

/-- The tail of a function on a product region is a function on that region. -/
theorem columnOn_regionTail (hU : TagProduct U) (hf : SquareBound U B f) :
    columnOn U (regionTail U d f) = twoTagTail d (columnOn U f) := by
  classical
  have mU := hU.measurableSet
  have eq := columnOn_ae (Lp.squareBound (U := U) (twoTagTail d (columnOn U f))) mU
  obtain ⟨X, Y, mX, mY, rfl⟩ := hU
  have key := twoTagTail_product (d := d) (η := X.indicator 1) (θ := Y.indicator 1) (M := 1)
    (measurable_one.indicator mX) (measurable_one.indicator mY)
    (fun y => by by_cases h : y ∈ Y <;> simp [h]) (u := columnOn _ f) (v := columnOn _ f) (by
      filter_upwards [columnOn_ae hf mU] with z h
      rw [h]
      by_cases hx : ‖tagX z‖ ∈ X
      · by_cases hy : tagY z ∈ Y
        · simp [hx, hy]
        · simp [hy]
      · simp [hx])
  refine Lp.ext ?_
  filter_upwards [eq, key] with z h₁ h₂
  refine h₁.trans ?_
  by_cases hz : z ∈ {z : Euclid 6 | ‖tagX z‖ ∈ X ∧ tagY z ∈ Y}
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz, h₂]
    by_cases hx : ‖tagX z‖ ∈ X
    · have hy : tagY z ∉ Y := fun hy => hz ⟨hx, hy⟩
      simp [hy]
    · simp [hx]

theorem SquareBound.coordinate {ρ σ : ℝ} (hρ : ρ ≤ 1) (hf : SquareBound (punctured ρ σ) B f)
    (i : Fin 3) : SquareBound (punctured ρ σ) B fun z => tagX z i • f z := by
  rw [← one_mul B]
  refine hf.of_norm_le zero_le_one ((((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).comp
    tagX).continuous.aestronglyMeasurable).smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (isOpen_punctured ρ σ).measurableSet] with z hz
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right
    ((PiLp.norm_apply_le (tagX z) i).trans (hz.1.1.le.trans hρ)) (norm_nonneg _)

/-- A coordinate of the first tag raises the angular degree by at most one. -/
theorem regionTail_coordinate {ρ σ : ℝ} (hρ : ρ ≤ 1) (hf : SquareBound (punctured ρ σ) B f)
    (i : Fin 3) : regionTail (punctured ρ σ) (d + 1) (fun z => tagX z i • f z) =
      regionTail (punctured ρ σ) (d + 1) fun z => tagX z i • regionTail (punctured ρ σ) d f z := by
  have hU := tagProduct_punctured ρ σ
  have mU := hU.measurableSet
  have hT : SquareBound (punctured ρ σ) _ (regionTail (punctured ρ σ) d f) :=
    Lp.squareBound (twoTagTail d (columnOn (punctured ρ σ) f))
  have zero (z : Euclid 6) (hz : z ∉ punctured ρ σ) (h : Euclid 6 → H) :
      (punctured ρ σ).indicator h z = 0 := indicator_of_notMem hz _
  have ident {h : Euclid 6 → H} {B : ℝ} (hh : SquareBound (punctured ρ σ) B h) :
      ∀ᵐ z ∂(volume : Measure (Euclid 6)), columnOn (punctured ρ σ) (fun z => tagX z i • h z) z =
        tagX z i • columnOn (punctured ρ σ) h z := by
    filter_upwards [columnOn_ae hh mU, columnOn_ae (hh.coordinate hρ i) mU] with z h₁ h₂
    rw [h₁, h₂]
    by_cases hz : z ∈ punctured ρ σ
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [zero z hz, zero z hz, smul_zero]
  have second := ident hT
  rw [columnOn_regionTail hU hf] at second
  exact congrArg (fun u : Column 6 H => (u : Euclid 6 → H))
    (twoTagTail_coordinate d i (ident hf) second)

/-- The tail commutes with the operators that depend on the second tag only. -/
theorem regionTail_second {ρ σ M : ℝ} (hρ : 0 < ρ) (hf : SquareBound (punctured ρ σ) B f)
    {m : Euclid 6 → H →L[ℝ] H} (hM : 0 ≤ M) (cont : ContinuousOn m (tagBall ρ σ))
    (bound : ∀ z ∈ tagBall ρ σ, ‖m z‖ ≤ M) (only : ∀ z z', tagY z = tagY z' → m z = m z') :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ σ →
      regionTail (punctured ρ σ) d (fun z => m z (f z)) z =
        m z (regionTail (punctured ρ σ) d f z) := by
  classical
  have mU := (isOpen_punctured ρ σ).measurableSet
  let S : Set Phys := {y | ‖y‖ < σ}
  have openS : IsOpen S := isOpen_lt continuous_norm continuous_const
  let j (y : Phys) : Euclid 6 := jointTagCoords.symm (0, y)
  have jX (y) : tagX (j y) = 0 := congrArg Prod.fst (jointTagCoords.apply_symm_apply (0, y))
  have jY (y) : tagY (j y) = y := congrArg Prod.snd (jointTagCoords.apply_symm_apply (0, y))
  have inside {y : Phys} (hy : y ∈ S) : j y ∈ tagBall ρ σ := by
    refine ⟨?_, ?_⟩
    · rw [jX, norm_zero]; exact hρ
    · rw [jY]; exact hy
  let A : Phys → H →L[ℝ] H := S.indicator fun y => m (j y)
  have contj : Continuous j := jointTagCoords.symm.continuous.comp (Continuous.prodMk_right _)
  have hA : AEStronglyMeasurable A (volume : Measure Phys) :=
    (aestronglyMeasurable_indicator_iff openS.measurableSet).mpr
      ((cont.comp contj.continuousOn fun y hy => inside hy).aestronglyMeasurable
          openS.measurableSet)
  have hAb (y) : ‖A y‖ ≤ M := by
    by_cases hy : y ∈ S
    · simp only [A, indicator_of_mem hy]; exact bound _ (inside hy)
    · simp only [A, indicator_of_notMem hy, norm_zero]; exact hM
  have value {z : Euclid 6} (hz : z ∈ punctured ρ σ) : A (tagY z) = m z := by
    have hy : tagY z ∈ S := hz.1.2
    simp only [A, indicator_of_mem hy]
    exact only _ _ (jY _)
  have hmf : SquareBound (punctured ρ σ) (M * B) fun z => m z (f z) := by
    refine hf.of_norm_le hM ?_ ?_
    · exact ((hf.locallyL2 mU).field (isOpen_punctured ρ σ)
        (cont.mono inter_subset_left)).aestronglyMeasurable (isOpen_punctured ρ σ)
    · filter_upwards [ae_restrict_mem mU] with z hz
      exact (m z).le_of_opNorm_le (bound z hz.1) _
  have key := twoTagTail_field d hA hAb (u := columnOn (punctured ρ σ) f)
    (v := columnOn (punctured ρ σ) fun z => m z (f z)) (by
      filter_upwards [columnOn_ae hf mU, columnOn_ae hmf mU] with z h₁ h₂
      rw [h₁, h₂]
      by_cases hz : z ∈ punctured ρ σ
      · rw [indicator_of_mem hz, indicator_of_mem hz, value hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, map_zero])
  filter_upwards [key] with z h hz
  rw [regionTail, h, value hz]
  rfl

theorem SmoothFamily.lower {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Euclid n)} {N N' : ℕ} {C : ℝ} {m : Multiset (Fin n) → Euclid n → E}
    (h : SmoothFamily U N C m) (le : N' ≤ N) : SmoothFamily U N' C m :=
  ⟨fun c hc => h.cont c (hc.trans le), fun c hc => h.bound c (hc.trans le),
    fun i c hc => h.deriv i c (hc.trans_le le)⟩

/-- The product of a smooth field and a square-integrable function. -/
theorem SquareBound.smooth {ρ σ M : ℝ} {N : ℕ} {m : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] H}
    (hm : SmoothFamily (tagBall ρ σ) N M m) (hM : 0 ≤ M) (hf : SquareBound (punctured ρ σ) B f) :
    SquareBound (punctured ρ σ) (M * B) fun z => m 0 z (f z) := by
  have openU := isOpen_punctured ρ σ
  refine hf.of_norm_le hM ?_ ?_
  · exact ((hf.locallyL2 openU.measurableSet).field openU
      ((hm.cont 0 N.zero_le).mono inter_subset_left)).aestronglyMeasurable openU
  · filter_upwards [ae_restrict_mem openU.measurableSet] with z hz
    exact (m 0 z).le_of_opNorm_le (hm.bound 0 N.zero_le z hz.1) _

/-- **The regular potential.** If the tails of degree `e ≤ d` of `v` vanish on the axis to the order
`min J (e + 1)`, then the tail of degree `d` of `m v` vanishes to the order `min J (d + 1)`. -/
theorem exists_regular_tail.{u} (J p s d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {ρ σ M B B₀ : ℝ} {N : ℕ}
      {m : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] H} {v : Euclid 6 → H}, 0 < ρ → ρ ≤ 1 → 0 ≤ M →
      p + s + d ≤ N → SmoothFamily (tagBall ρ σ) N M m → SquareBound (punctured ρ σ) B₀ v →
      (∀ e ≤ d, Weighted ρ σ (min J (e + 1) : ℕ) p s B (regionTail (punctured ρ σ) e v)) →
        Weighted ρ σ (min J (d + 1) : ℕ) p s (C * (M * B))
          (regionTail (punctured ρ σ) d fun z => m 0 z (v z)) := by
  induction d with
  | zero =>
    refine ⟨2 ^ (p + s), by positivity, ?_⟩
    intro H _ _ _ _ ρ σ M B B₀ N m v hρ hρ₁ hM hN hm hv h
    have mU := (isOpen_punctured ρ σ).measurableSet
    refine ((h 0 le_rfl).smooth hρ₁ hM hm hN).congr ?_
    filter_upwards [regionTail_zero hv mU, regionTail_zero (hv.smooth hm hM) mU] with z h₁ h₂ hz
    rw [h₁ hz, h₂ hz]
  | succ d ih =>
    obtain ⟨C, hC₀, hC⟩ := ih
    obtain ⟨D, hD₀, hD⟩ := exists_coordinate_bound.{u} p s
    obtain ⟨T, hT₀, hT⟩ := exists_weighted_tail.{u} p s
    refine ⟨2 ^ (p + s) + T * (D * C) + T * (D * C) + T * (D * C), by positivity, ?_⟩
    intro H _ _ _ _ ρ σ M B B₀ N m v hρ hρ₁ hM hN hm hv h
    have openU := isOpen_punctured ρ σ
    have mU := openU.measurableSet
    obtain ⟨m₀, R, hm₀, hR, only, value⟩ := SmoothFamily.hadamard (N := p + s + d) (hm.lower hN)
    have low := h (d + 1) le_rfl
    have hv₀ := hv.smooth hm₀ hM
    have hvR (i) := (hv.smooth (hR i) hM).coordinate hρ₁ i
    -- the terms with a coordinate
    have term (i : Fin 3) : Weighted ρ σ (min J (d + 1 + 1) : ℕ) p s (T * (D * C) * (M * B))
        (regionTail (punctured ρ σ) (d + 1) fun z => tagX z i • R i 0 z (v z)) := by
      rw [regionTail_coordinate hρ₁ (hv.smooth (hR i) hM) i]
      have one := hD i (hC hρ hρ₁ hM le_rfl (hR i) hv fun e he => h e (he.trans d.le_succ))
      have two := hT (d + 1) hρ₁ (Int.natCast_nonneg _)
        (one.lower hρ₁ (q' := (min J (d + 1 + 1) : ℕ)) (by push_cast; omega))
      exact two.mono le_rfl le_rfl le_rfl le_rfl (by linarith)
    have zero : Weighted ρ σ (min J (d + 1 + 1) : ℕ) p s (2 ^ (p + s) * (M * B))
        (regionTail (punctured ρ σ) (d + 1) fun z => m₀ 0 z (v z)) := by
      refine (low.smooth hρ₁ hM hm₀ (by omega)).congr ?_
      exact regionTail_second hρ hv hM (hm₀.cont 0 (Nat.zero_le _))
        (hm₀.bound 0 (Nat.zero_le _)) (only 0)
    have total := ((zero.add (term 0)).add (term 1)).add (term 2)
    refine (total.congr ?_).mono le_rfl le_rfl le_rfl le_rfl (by linarith)
    have split : regionTail (punctured ρ σ) (d + 1) (fun z => m 0 z (v z)) =
        regionTail (punctured ρ σ) (d + 1) fun z => m₀ 0 z (v z) + tagX z 0 • R 0 0 z (v z) +
          tagX z 1 • R 1 0 z (v z) + tagX z 2 • R 2 0 z (v z) := by
      refine regionTail_congr (hv.smooth hm hM) (((hv₀.add (hvR 0)).add (hvR 1)).add (hvR 2)) mU
        (.of_forall fun z hz => ?_)
      rw [value z hz.1, Fin.sum_univ_three]
      simp only [_root_.add_apply, _root_.smul_apply, add_assoc]
    filter_upwards [regionTail_add (d := d + 1) ((hv₀.add (hvR 0)).add (hvR 1)) (hvR 2) mU,
      regionTail_add (d := d + 1) (hv₀.add (hvR 0)) (hvR 1) mU,
      regionTail_add (d := d + 1) hv₀ (hvR 0) mU] with z h₁ h₂ h₃ _
    rw [split, h₁, h₂, h₃]

end ThermalCrystals.Ground.LiftRegularity

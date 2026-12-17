import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientRow
import ThermalCrystals.Ground.TwoHoleTailWordInputs
import ThermalCrystals.Ground.TwoHoleTailYConstantSource

/-!
# One constant source at a twice-masked y-quotient test

The drift form is constant in the first tag. Exactly one path through the
coefficient product rule leaves it undifferentiated. That path puts the
entire x-word on the previous y-layer column. The same reduction works
for the real mass used to pay the source and for the complex pairing.

The source rewrite below leaves the quotient row and the pad assembly to
their callers. Its agreement input is the conclusion of
`TransverseDomain.physical_yQuotient_agree_twice` at each test.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

private theorem ySource_zero_step {M : Type*} [AddMonoid M]
    (v : ConormalGenerator) (f : List ConormalGenerator → M)
    (xs : List ConormalWordSource)
    (h : ∀ s ∈ xs, ∃ w, s.kind = .coefficient w) :
    ((xs.flatMap (fun s => s.differentiate v)).map (fun s =>
      if sourceFormWord s = [] then f s.column else 0)).sum =
    (xs.map (fun s => if sourceFormWord s = [] then f (v :: s.column) else 0)).sum := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    have tail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [tail]
    obtain ⟨w, hw⟩ := h s (List.mem_cons_self ..)
    rcases s with ⟨c, k, col⟩
    change k = .coefficient w at hw
    subst k
    cases w <;> simp [ConormalWordSource.differentiate, sourceFormWord]

/-- Summing an order-zero coefficient cost gives precisely the cost of the
same word on the root family, including for a nonempty word. -/
theorem ySources_order_zero_sum {M : Type*} [AddMonoid M] (word : List ConormalGenerator)
    (f : List ConormalGenerator → M) :
    ((ySources word).map (fun s => if sourceFormWord s = [] then f s.column else 0)).sum =
      f word := by
  induction word generalizing f with
  | nil => simp [ySources, sourceFormWord]
  | cons v w ih =>
    have shape : ∀ s ∈ ySources w, ∃ u, s.kind = .coefficient u := by
      intro s hs
      obtain ⟨_, u, hu, _⟩ := ySources_shape w s hs
      exact ⟨u, hu⟩
    rw [ySources, ySource_zero_step v f (ySources w) shape]
    exact ih (fun u => f (v :: u))

/-- The two source sums of the literal quotient become the ordinary word
sources of the varying part, the kernel y-sources and one graph
summand with a plus sign. The first readout feeds
`physical_drift_source_paid` directly. The second identifies the only
column its payment needs. -/
theorem masked_ySource_graph
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {E : F →L[ℂ] H} {N : ℕ}
    (Cr C : ConormalChartColumns E N) {U : Set Phys} {R : ℝ} (ho : IsOpen U)
    (ball : ∀ x ∈ U, ‖x‖ ≤ R) (F₀ Gy Glit : ConormalChartForm F U)
    (T B : F →L⋆[ℂ] F →L[ℂ] ℂ) (J : F →L[ℂ] F)
    (agree : ∀ f y b, Glit.val y (J (J f)) b = (Gy.addConstant ho B).val y (J (J f)) b)
    (Z : ℝ) (word : List ConormalGenerator) (legal : word.length < N) :
    ∃ Lc : ProductChartGraph 3 F H →L⋆[ℂ] ℂ,
      (∀ p : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x ∉ U → p.1 x = 0) →
        Lc p = ((ySources word).map (fun s => s.factor • (if sourceFormWord s = [] then
          ∫ x : Phys, B (p.1 x) (Cr.column s.column x) else 0))).sum) ∧
      (∀ p : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x ∉ U → p.1 x = 0) →
        Lc p = ∫ x : Phys, B (p.1 x) (Cr.column word x)) ∧
      ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ U → ∀ f,
        ((conormalWordSources word).map (fun s =>
          C.term (F₀.addConstant ho T) Z s φ (J (J f)))).sum +
        ((ySources word).map (fun s => Cr.term Glit Z s φ (J (J f)))).sum =
        ((conormalWordSources word).map (fun s => C.term F₀ Z s φ (J (J f)))).sum +
        ((ySources word).map (fun s => Cr.term Gy Z s φ (J (J f)))).sum +
        Lc (realChartTensor E hs hc (J (J f))) := by
  obtain ⟨Lc, graph, tensor⟩ := ySource_constant_graph Cr ho ball Gy B Z word legal
  refine ⟨Lc, graph, ?_, ?_⟩
  · intro p hp
    rw [graph p hp]
    refine Eq.trans ?_ (ySources_order_zero_sum word
      (fun u => ∫ x : Phys, B (p.1 x) (Cr.column u x)))
    refine congrArg List.sum (List.map_congr_left ?_)
    intro s hs
    rw [(ySources_shape word s hs).1, one_smul]
  · intro φ hs hc hu f
    rw [C.terms_addConstant F₀ ho T Z word φ (J (J f)),
      Cr.sum_term_congr_test Glit (Gy.addConstant ho B) Z (J (J f)) (agree f) (ySources word) φ,
      tensor φ hs hc hu (J (J f)), add_assoc]

end ThermalCrystals.Ground.ColumnEngine.ConormalChartColumns

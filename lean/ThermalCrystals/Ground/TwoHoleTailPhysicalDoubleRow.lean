import ThermalCrystals.Ground.TwoHoleTailYWordRow

/-! The row of two finite shifts of the same conormal family. There is
no assumption that a first derivative still solves the homogeneous row.
The two single differences enter with plus signs. The iterated form
difference enters with a minus sign. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

private theorem transported_difference {V : Type*} {U : Set Phys}
    (S A B : (Phys → ℝ) → V → ℂ) (a : V)
    (eq : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      S ψ a = A ψ a - B ψ a) (word : List ConormalGenerator) :
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      conormalTransportedSource S word φ a =
        conormalTransportedSource A word φ a - conormalTransportedSource B word φ a := by
  induction word with
  | nil => exact eq
  | cons X w ih =>
    intro φ hs hc hu
    have hc' : HasCompactSupport (X.adjointTest φ) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (X.adjointTest_support φ)
    simp only [conormalTransportedSource]
    rw [ih _ (X.adjointTest_smooth hs) hc' ((X.adjointTest_support φ).trans hu)]
    abel

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]

/-- Transpose a second finite difference out of the test. The new
coefficient is the difference of the first coefficient, including
the order of the two reverse shifts. -/
theorem physical_shifted_pair_difference {U : Set Phys} (ho : IsOpen U)
    (G : ConormalChartForm F U) (d : ℝ) (T T' : F →L[ℂ] F)
    (u : Lp F 2 μ) (a : F) (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ U) :
    (d : ℂ) • ((∫ x : Phys, φ x • G.val x (T' a) (u x)) -
      ∫ x : Phys, φ x • G.val x a (u x)) =
    (∫ x : Phys, φ x • G.val x a ((d • (T.compLp u - u) : Lp F 2 μ) x)) -
      ∫ x : Phys, φ x • (yQuotientChartForm ho G d T T').val x a (u x) := by
  have i₁ := chartForm_test_integrable G ho.measurableSet φ hs hc hu (T' a) u
  have i₂ := chartForm_test_integrable G ho.measurableSet φ hs hc hu a u
  have i₃ := chartForm_test_integrable G ho.measurableSet φ hs hc hu a
    (d • (T.compLp u - u) : Lp F 2 μ)
  have i₄ := chartForm_test_integrable (yQuotientChartForm ho G d T T')
    ho.measurableSet φ hs hc hu a u
  rw [← integral_sub i₁ i₂, ← integral_smul, ← integral_sub i₃ i₄]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul d (T.compLp u - u), Lp.coeFn_sub (T.compLp u) u,
    T.coeFn_compLp u] with x h₁ h₂ h₃
  have hv : (d • (T.compLp u - u) : Lp F 2 μ) x = (d : ℂ) • (T (u x) - u x) := by
    simp only [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, Complex.coe_smul]
  have e : (yQuotientChartForm ho G d T T').val x a (u x) =
      (d : ℂ) • (G.val x a (T (u x)) - G.val x (T' a) (u x)) :=
    yQuotientForm_apply G.val d T T' x a (u x)
  simp only [Pi.sub_apply, Pi.smul_apply, hv, e, map_smul, map_sub, Complex.real_smul, smul_eq_mul]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- The exact finite second row at a test on which the four original
rows vanish. No commutation of cut shifts is used. -/
theorem physical_double_quotient_row {E : F →L[ℂ] H} (inj : Function.Injective E)
    {N : ℕ} (C : ConormalChartColumns E N) {U : Set Phys} {R : ℝ} (ho : IsOpen U)
    (ball : ∀ x∈U, ‖x‖≤R) (Z c d : ℝ) (Fm : ConormalChartForm F U)
    (S S' T T' : F →L[ℂ] F) (L M : H →L[ℂ] H)
    (hS : ∀ w, E (S w) = L (E w)) (hT : ∀ w, E (T w) = M (E w))
    (adjS : ∀ a w, ⟪E a, E (S w)⟫_ℂ = ⟪E (S' a), E w⟫_ℂ)
    (adjT : ∀ a w, ⟪E a, E (T w)⟫_ℂ = ⟪E (T' a), E w⟫_ℂ)
    (hN : 0 < N) (word : List ConormalGenerator) (legal : word.length ≤ N) (a : F)
    (zero : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      let src := tagFormRow E Z Fm.val (C.column []) ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0)
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ U) :
    let Ci := C.quotient c S L hS
    let Cj := C.quotient d T M hT
    let Cij := Ci.quotient d T M hT
    let Gi := yQuotientChartForm ho Fm c S S'
    let Gj := yQuotientChartForm ho Fm d T T'
    let Gij := yQuotientChartForm ho Gi d T T'
    tagFormRow E Z Fm.val (Cij.column word) φ a =
      ((conormalWordSources word).map (fun s => Cij.term Fm Z s φ a)).sum +
      ((ySources word).map (fun s => Ci.term Gj Z s φ a)).sum +
      (((ySources word).map (fun s => Cj.term Gi Z s φ a)).sum -
       ((ySources word).map (fun s => C.term Gij Z s φ a)).sum) := by
  intro Ci Cj Cij Gi Gj Gij
  let src : (Phys → ℝ) → F → ℂ := tagFormRow E Z Fm.val (C.column [])
  let src₁ := fun (ψ : Phys → ℝ) (b : F) =>
    (c : ℂ) • (src ψ (S' b) - src ψ b) +
      ∫ x : Phys, ψ x • yQuotientForm Fm.val c S S' x b (C.column [] x)
  have base : TagFormEquation E U Z Fm.val (Ci.column []) src₁ :=
    quotient_root_equation ho E Fm Z c S S' L hS adjS (C.column []) (C.dx [])
      (C.weak [] hN) src (fun _ _ _ _ _ => rfl)
  let D := fun (ψ : Phys → ℝ) (b : F) => (d : ℂ) • (src₁ ψ (T' b) - src₁ ψ b)
  let A := fun ψ b => Cj.term Gi Z ⟨1, .coefficient [], []⟩ ψ b
  let B := fun ψ b => C.term Gij Z ⟨1, .coefficient [], []⟩ ψ b
  have diff (ψ : Phys → ℝ) (hp : ContDiff ℝ ∞ ψ) (hq : HasCompactSupport ψ)
      (hr : tsupport ψ ⊆ U) : D ψ a = A ψ a - B ψ a := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := zero ψ hp hq hr
    change src ψ a = 0 at h₀
    change src ψ (S' a) = 0 at h₁
    change src ψ (T' a) = 0 at h₂
    change src ψ (S' (T' a)) = 0 at h₃
    simp only [D, src₁, h₀, h₁, h₂, h₃, sub_self, smul_zero, zero_add,
      A, B, term_ySource_base]
    exact physical_shifted_pair_difference ho Gi d T T' (C.column []) a ψ hp hq hr
  have eq := yquotient_word_equation inj Ci ho ball Z d Fm T T' M hT adjT hN src₁ base
    word legal φ hs hc hu a
  have res := transported_difference D A B a diff word φ hs hc hu
  have ra := transported_ySource inj Cj ho ball Gi Z word legal φ hs hc hu a
  have rb := transported_ySource inj C ho ball Gij Z word legal φ hs hc hu a
  change conormalTransportedSource A word φ a = _ at ra
  change conormalTransportedSource B word φ a = _ at rb
  rw [ra, rb] at res
  refine eq.trans ?_
  change conormalTransportedSource D word φ a + _ + _ = _
  rw [res]
  have reorder (x y z : ℂ) : x + y + z = z + y + x := by abel
  exact reorder _ _ _

end ThermalCrystals.Ground.ColumnEngine

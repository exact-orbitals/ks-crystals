import ThermalCrystals.Ground.TwoHoleTailYQuotientPair
import ThermalCrystals.Ground.GenericConormalOriginalWordEquation

/-!
# The y-difference quotient of an x-word column family

x-letters commute with y-shifts. For a bounded operator `S` on the energy domain with kinetic
image `E ∘ S = L ∘ E` (the cut-off y-shift), the y-difference quotients
`c • (S w − w)` of the columns of an x-word family `C` form again an x-word family
(`ConormalChartColumns.quotient`): the quotient of the `v`-successor is the `v`-successor of the
quotient. `original_word_equation` therefore applies to the quotient family with the quotient
root row as base (`quotient_word_equation`); the base source is the y-difference of the chart form
paired with the root (`quotient_root_equation`), transported along the word.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace H] [InnerProductSpace ℂ F]
  [CompleteSpace F] [CompleteSpace H] in
/-- `ofGradient` commutes with pointwise affine combinations `c • (L g − g)`. -/
theorem ofGradient_quotient (V : ConormalGenerator) (L : H →L[ℂ] H) (c : ℝ) (g : Fin 3 → Phys → H) (x : Phys) :
    V.ofGradient (fun j y => (c : ℂ) • (L (g j y) - g j y)) x = (c : ℂ) • (L (V.ofGradient g x) - V.ofGradient g x) := by
  simp only [ConormalGenerator.ofGradient, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L.map_smul_of_tower, ← smul_sub, smul_comm]

namespace ConormalChartColumns

omit [TopologicalSpace.SeparableSpace H] in
/-- **The quotient family.** The y-difference quotients of the columns of an x-word family,
with the y-difference quotients of their x-gradients, form an x-word family. -/
def quotient {E : F →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N) (c : ℝ) (S : F →L[ℂ] F) (L : H →L[ℂ] H)
    (hES : ∀ w, E (S w) = L (E w)) : ConormalChartColumns E N where
  column w := c • (S.compLp (C.column w) - C.column w)
  dx w j := c • (L.compLp (C.dx w j) - C.dx w j)
  weak w h := quotient_weak E S L hES c (C.column w) (C.dx w) (C.weak w h)
  successor v w h := by
    have base := C.successor v w h
    have gae : ∀ᵐ x ∂μ, ∀ j, (c • (L.compLp (C.dx w j) - C.dx w j) : Lp H 2 μ) x =
        (c : ℂ) • (L (C.dx w j x) - C.dx w j x) := by
      refine ae_all_iff.2 fun j => ?_
      filter_upwards [Lp.coeFn_smul c (L.compLp (C.dx w j) - C.dx w j),
        Lp.coeFn_sub (L.compLp (C.dx w j)) (C.dx w j), L.coeFn_compLp (C.dx w j)] with x h1 h2 h3
      rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Complex.coe_smul]
    filter_upwards [base, gae, Lp.coeFn_smul c (S.compLp (C.column (v::w)) - C.column (v::w)),
      Lp.coeFn_sub (S.compLp (C.column (v::w))) (C.column (v::w)), S.coeFn_compLp (C.column (v::w))]
      with x hb hg h1 h2 h3
    have og : v.ofGradient (fun j => ⇑(c • (L.compLp (C.dx w j) - C.dx w j) : Lp H 2 μ)) x =
        v.ofGradient (fun j y => (c : ℂ) • (L (C.dx w j y) - C.dx w j y)) x := by
      simp only [ConormalGenerator.ofGradient, hg]
    rw [og, ofGradient_quotient, ← hb, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, ← Complex.coe_smul,
      map_smul, map_sub, hES]

omit [TopologicalSpace.SeparableSpace H] in
theorem quotient_column {E : F →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N) (c : ℝ) (S : F →L[ℂ] F)
    (L : H →L[ℂ] H) (hES : ∀ w, E (S w) = L (E w)) (w : List ConormalGenerator) :
    (C.quotient c S L hES).column w = c • (S.compLp (C.column w) - C.column w) := rfl

end ConormalChartColumns

/-- **The root row of the quotient family.** If the root column satisfies the original row with a
source `S₀` at every test, the quotient root satisfies it with the source
`c • (S₀(S' a) − S₀(a)) + ∫ φ • yQuotientForm (a, u)`. -/
theorem quotient_root_equation {U : Set Phys} (ho : IsOpen U) (E : F →L[ℂ] H) (Fm : ConormalChartForm F U)
    (Z c : ℝ) (S S' : F →L[ℂ] F) (L : H →L[ℂ] H) (hES : ∀ w, E (S w) = L (E w))
    (hk : ∀ a w, ⟪E a, E (S w)⟫_ℂ = ⟪E (S' a), E w⟫_ℂ)
    (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient (fun x => E (u x)) (fun j x => du j x))
    (S₀ : (Phys → ℝ) → F → ℂ) (base : TagFormEquation E U Z Fm.val u S₀) :
    TagFormEquation E U Z Fm.val (c • (S.compLp u - u) : Lp F 2 μ) (fun φ a =>
      (c : ℂ) • (S₀ φ (S' a) - S₀ φ a) + ∫ x : Phys, φ x • yQuotientForm Fm.val c S S' x a (u x)) := by
  intro φ hs hc hu a
  -- reduce to the homogeneous case by subtracting the root sources
  obtain ⟨C, hC, jet⟩ := Fm.bound 0
  have cap (x : Phys) (hx : x ∈ U) : ‖Fm.val x‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro f
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro b
    simpa only [norm_iteratedFDeriv_zero] using jet 0 le_rfl x hx f b
  let v := S.compLp u
  have wv : HasHilbertWeakGradient (fun x => E (v x)) (fun j x => (L.compLp (du j)) x) := by
    have wl := weakGradient_map L (E.comp_memLp' (Lp.memLp u)) (fun j => Lp.memLp (du j)) weak
    refine TransverseDomain.hasHilbertWeakGradient_congr_ae wl ?_ ?_
    · filter_upwards [S.coeFn_compLp u] with x hx
      rw [hx, hES]
      rfl
    · intro j
      filter_upwards [L.coeFn_compLp (du j)] with x hx
      rw [hx]
  have law := tagFormEquation_difference ho E Fm.val Fm.val Fm.smooth Fm.smooth cap cap Z Z c u v du
    (fun j => L.compLp (du j)) weak wv S₀
    (fun φ a => tagFormRow E Z Fm.val v φ a) base (fun _ _ _ _ _ => rfl) φ hs hc hu a
  have qae : ⇑(c • (S.compLp u - u) : Lp F 2 μ) =ᵐ[μ] fun x => c • (v x - u x) := by
    filter_upwards [Lp.coeFn_smul c (S.compLp u - u), Lp.coeFn_sub (S.compLp u) u] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
    rfl
  have vae : ⇑v =ᵐ[μ] fun x => S (u x) := S.coeFn_compLp u
  have law' : tagFormRow E Z Fm.val (fun x => c • (v x - u x)) φ a =
      c • (tagFormRow E Z Fm.val v φ a - S₀ φ a +
        (Z - Z) • (∫ x : Phys, φ x • (‖x‖⁻¹ • ⟪E a, E (v x)⟫_ℂ)) -
        ∫ x : Phys, φ x • (Fm.val x - Fm.val x) a (v x)) := law
  change tagFormRow E Z Fm.val (c • (S.compLp u - u) : Lp F 2 μ) φ a = _
  rw [tagFormRow_congr_ae E Z Fm.val qae, law', tagFormRow_congr_ae E Z Fm.val vae,
    tagFormRow_shift E Z Fm.val u φ S S' a (hk a)]
  have r1 : tagFormRow E Z Fm.val u φ (S' a) = S₀ φ (S' a) := base φ hs hc hu (S' a)
  rw [r1]
  have z : (∫ x : Phys, φ x • (Fm.val x - Fm.val x) a (v x)) = 0 :=
    integral_eq_zero_of_ae (.of_forall fun x => by simp)
  rw [z]
  have i1 : Integrable (fun x => φ x • Fm.val x a (S (u x))) μ := by
    refine (chartForm_test_integrable Fm ho.measurableSet φ hs hc hu a (S.compLp u)).congr ?_
    filter_upwards [S.coeFn_compLp u] with x hx
    rw [hx]
  have i2 := chartForm_test_integrable Fm ho.measurableSet φ hs hc hu (S' a) u
  have e : (∫ x : Phys, φ x • yQuotientForm Fm.val c S S' x a (u x)) =
      (c : ℂ) • ((∫ x : Phys, φ x • Fm.val x a (S (u x))) - ∫ x : Phys, φ x • Fm.val x (S' a) (u x)) := by
    rw [← integral_sub i1 i2, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [yQuotientForm_apply]
    simp only [Complex.real_smul, smul_eq_mul]
    ring
  beta_reduce
  rw [e]
  simp only [sub_self, zero_smul, add_zero, sub_zero, Complex.real_smul, smul_eq_mul]
  ring

/-- **The word equation of the quotient family.** `original_word_equation` for the quotient family,
with the quotient root equation as base. -/
theorem quotient_word_equation {E : F →L[ℂ] H} (inj : Function.Injective E) {N : ℕ} (C : ConormalChartColumns E N)
    {U : Set Phys} {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R) (Z c : ℝ) (Fm : ConormalChartForm F U)
    (S S' : F →L[ℂ] F) (L : H →L[ℂ] H) (hES : ∀ w, E (S w) = L (E w))
    (hk : ∀ a w, ⟪E a, E (S w)⟫_ℂ = ⟪E (S' a), E w⟫_ℂ) (hN : 0 < N)
    (S₀ : (Phys → ℝ) → F → ℂ) (base : TagFormEquation E U Z Fm.val (C.column []) S₀)
    (word : List ConormalGenerator) (legal : word.length ≤ N) :
    TagFormEquation E U Z Fm.val ((C.quotient c S L hES).column word) (fun φ a =>
      conormalTransportedSource (fun φ a => (c : ℂ) • (S₀ φ (S' a) - S₀ φ a) +
        ∫ x : Phys, φ x • yQuotientForm Fm.val c S S' x a (C.column [] x)) word φ a +
      ((conormalWordSources word).map (fun s => (C.quotient c S L hES).term Fm Z s φ a)).sum) :=
  (C.quotient c S L hES).original_word_equation inj ho ball Z Fm _
    (quotient_root_equation ho E Fm Z c S S' L hES hk (C.column []) (C.dx []) (C.weak [] hN) S₀ base) word legal

end ThermalCrystals.Ground.ColumnEngine

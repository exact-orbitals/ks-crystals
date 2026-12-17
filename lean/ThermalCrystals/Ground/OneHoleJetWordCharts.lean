import ThermalCrystals.Ground.OneHoleJetRowInterior
import ThermalCrystals.Ground.GenericConormalNestedPlateau
import ThermalCrystals.Ground.GenericAngularExteriorPlateau

/-! # Nested one-hole interior steps (J3a)

The conormal words of the cut one-hole column come from a list of nested interior
steps (`ConormalInteriorStep.advance_list`). This file provides the steps and their
nesting.

* `ConormalChartForm.restrict` restricts a chart form to a smaller set. Its values are
  unchanged.
* `OneTagPhysicalRow.toInteriorStepOn` is the order-0 interior step of a physical row on
  a smaller ball `ball 0 ρ'`.
* `GroundCell.oneHoleRegularFormPair_squared_plateau` shows that the one-hole regular
  pair against a squared inner gate does not see an outer gate equal to one on the
  inner gate.
* `oneHole_steps_nested`: two one-tag interior steps whose masks are gate masks with
  nested gates, whose outer radial cutoff is one on the inner chart, and whose inner
  chart form is twice the regular pair plus a multiple of the inner product, are
  nested.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground

local notation "μ" => (volume : Measure Phys)

namespace ColumnEngine

/-- Restrict a conormal chart form to a smaller set. The values are unchanged. -/
def ConormalChartForm.restrict {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {U O : Set Phys} (F : ConormalChartForm Q U) (hO : O ⊆ U) : ConormalChartForm Q O where
  val := F.val
  smooth f h := (F.smooth f h).mono hO
  bound m := by
    obtain ⟨C, hC, cap⟩ := F.bound m
    exact ⟨C, hC, fun j hj x hx f h => cap j hj x (hO hx) f h⟩

@[simp] theorem ConormalChartForm.restrict_val {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {U O : Set Phys} (F : ConormalChartForm Q U) (hO : O ⊆ U) :
    (F.restrict hO).val = F.val := rfl

end ColumnEngine

namespace OneTagPhysicalRow

open ColumnEngine

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {G : AngularChartDomain Q Q H 0} {k : ℕ} {ρ Z κ σ C₁ C₂ : ℝ} {u : Lp Q 2 μ}

/-- **The order-0 interior step of a physical row on a smaller ball.** For radii
`0 ≤ r < b < R < ρ' ≤ ρ` and a radial cutoff supported in `closedBall 0 r`, the row on
`ball 0 ρ` gives a conormal interior step with outer set `ball 0 ρ'`, chart set
`ball 0 b`, no radial drift, and the row's chart form lowered to order 0. -/
def toInteriorStepOn (Rw : OneTagPhysicalRow G k (isOpen_ball (x := (0 : Phys)) (ε := ρ)) Z κ σ C₁ C₂ u)
    (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    {ρ' r b R : ℝ} (hρ' : ρ' ≤ ρ) (hr : 0 ≤ r) (hrb : r < b) (hbR : b < R) (hRρ : R < ρ')
    (χ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (compact : HasCompactSupport (fun x : Phys => χ ‖x‖))
    (outside : ∀ s > r, χ s = 0) (diff : ∀ s > 0, DifferentiableAt ℝ χ s) :
    ConormalInteriorStep G where
  J := Rw.J
  vel := Rw.vel
  U := ball 0 ρ'
  O := ball 0 b
  openU := isOpen_ball
  convex := convex_ball 0 ρ'
  openO := isOpen_ball
  R := R
  r := r
  b := b
  hR := hr.trans (hrb.le.trans hbR.le)
  hr := hr
  gap := hbR
  padded := ball_subset_closedBall
  outer := closedBall_subset_ball hRρ
  inner := closedBall_subset_ball hrb
  radius := ρ'
  bounded _ hx := (mem_ball_zero_iff.mp hx).le
  Z := Z
  ζ := 0
  κ := κ
  σ := σ
  C₁ := C₁
  C₂ := C₂
  hZ := hZ
  hζ := le_rfl
  hκ := hκ
  hσ := hσ
  h₁ := h₁
  h₂ := h₂
  m := Rw.m
  A := Rw.A.restrictOrder (ball_subset_ball ((hbR.trans hRρ).le.trans hρ')) (Nat.zero_le k)
  F₀ := Rw.F₀.restrict (ball_subset_ball hρ')
  same x hx := Rw.same x (ball_subset_ball ((hbR.trans hRρ).le.trans hρ') hx)
  cost := Rw.cost
  χ := χ
  smooth := smooth
  compact := compact
  outside := outside
  diff := diff

variable (Rw : OneTagPhysicalRow G k (isOpen_ball (x := (0 : Phys)) (ε := ρ)) Z κ σ C₁ C₂ u)
  (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
  {ρ' r b R : ℝ} (hρ' : ρ' ≤ ρ) (hr : 0 ≤ r) (hrb : r < b) (hbR : b < R) (hRρ : R < ρ')
  (χ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
  (compact : HasCompactSupport (fun x : Phys => χ ‖x‖))
  (outside : ∀ s > r, χ s = 0) (diff : ∀ s > 0, DifferentiableAt ℝ χ s)

end OneTagPhysicalRow

namespace GroundCell

open GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n_spec" => spectators M l

omit E in
/-- An outer gate equal to one on an inner gate fixes the inner gated column. -/
theorem columnMult_plateau {a b : Rep n_spec} (fix : ∀ q, a q * b q = b q)
    (v : ColumnSpace S n_spec) : columnMult S a (columnMult S b v) = columnMult S b v := by
  apply Lp.ext
  filter_upwards [columnMult_ae a (columnMult S b v), columnMult_ae b v] with p h e
  rw [h, e, ← mul_assoc, ← Complex.ofReal_mul, fix]

/-- **Squared plateau of the one-hole regular pair.** Against a squared inner gate in the
first slot, an outer gate equal to one on the inner gate does not change the regular pair.
Both columns need only `H¹` slices. -/
theorem oneHoleRegularFormPair_squared_plateau (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (Z : ℝ) (x : Phys) {a b : Rep n_spec} (A : FirstDerivatives S a)
    (B : FirstDerivatives S b) (fix : ∀ q, a q * b q = b q) {v w : ColumnSpace S n_spec}
    (hv : ∀ k σ, sectorMemH1 S (columnSlice v k σ)) (hw : ∀ k σ, sectorMemH1 S (columnSlice w k σ)) :
    E.oneHoleRegularFormPair g c_cell Z x (columnMult S b (columnMult S b v)) (columnMult S a w) =
      E.oneHoleRegularFormPair g c_cell Z x (columnMult S b (columnMult S b v)) w := by
  unfold oneHoleRegularFormPair oneHoleKineticPair
  apply congrArg₂ (·+·)
  · apply tsum_congr
    intro k
    apply Finset.sum_congr rfl
    intro σ _
    rw [columnSlice_columnMult, columnSlice_columnMult, columnSlice_columnMult,
      ← sectorKin_conj S (mult S a (columnSlice w k σ)),
      sectorKin_squared_plateau A B fix (hw k σ) (hv k σ), sectorKin_conj]
  · apply integral_congr_ae
    filter_upwards [columnMult_ae a w, columnMult_ae b (columnMult S b v),
      columnMult_ae b v] with p wa wb wc
    rw [wa, wb, wc, map_mul, map_mul, Complex.conj_ofReal]
    have e : (a p.2.2 : ℂ) * b p.2.2 = b p.2.2 := by exact_mod_cast fix p.2.2
    linear_combination (norm := ring) (E.oneHoleRegularPotential g c_cell Z x p.2.2 : ℂ) *
      (b p.2.2 : ℂ) * conj (v p) * w p * e

end GroundCell

open ColumnEngine GateKinetic in
/-- **Nested one-hole interior steps.** Two one-tag interior steps over a one-hole
realization are nested when:
* their masks are the gate masks of gates `a` (outer) and `b` (inner) with `a * b = b`;
* the outer radial cutoff is one on the inner outer set;
* the inner chart form is twice the regular pair plus `κ` times the inner product on its
  outer set. -/
theorem oneHole_steps_nested {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X : Cell} {width shift : ℝ} {Q : E.OneHoleShiftedExteriorForm g X width shift}
    {inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)}
    (s t : ConormalInteriorStep (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj))
    {a b : Rep (spectators M l)} (A : FirstDerivatives (Λ.supercell l hl) a)
    (σa : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, a (q ∘ π) = a q)
    (B : FirstDerivatives (Λ.supercell l hl) b)
    (σb : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, b (q ∘ π) = b q)
    (hs : s.J = gateMask Q inj A σa) (ht : t.J = gateMask Q inj B σb)
    (fix : ∀ q, a q * b q = b q) (scalar : ∀ x ∈ t.U, s.χ ‖x‖ = 1) (Zc κ : ℝ)
    (formula : ∀ x ∈ t.U, ∀ p q, t.F₀.val x p q =
      2 * (E.oneHoleRegularFormPair g X Zc x (Q.evaluation p) (Q.evaluation q) +
        (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ)) :
    s.Nested t := by
  have ea : ∀ f, Q.evaluation ((gateMask Q inj A σa).full f) =
      columnMult (Λ.supercell l hl) a (Q.evaluation f) := fun f => gateMask_form Q inj A σa f
  have eb : ∀ f, Q.evaluation ((gateMask Q inj B σb).full f) =
      columnMult (Λ.supercell l hl) b (Q.evaluation f) := fun f => gateMask_form Q inj B σb f
  apply ConormalInteriorStep.nested_of_spectator
  · exact scalar
  · intro h
    rw [hs, ht, gateMask_value, gateMask_value]
    exact GroundCell.columnMult_plateau fix h
  · intro i
    exact i.elim0
  · intro x hx f h
    have h1 := formula x hx (t.J.full (t.J.full f)) (s.J.full h)
    have h2 := formula x hx (t.J.full (t.J.full f)) h
    refine h1.trans (Eq.trans ?_ h2.symm)
    have k1 : Q.evaluation (t.J.full (t.J.full f)) = columnMult (Λ.supercell l hl) b
        (columnMult (Λ.supercell l hl) b (Q.evaluation f)) := by
      rw [ht]
      exact (eb _).trans (congrArg _ (eb f))
    have k2 : Q.evaluation (s.J.full h) = columnMult (Λ.supercell l hl) a (Q.evaluation h) := by
      rw [hs]
      exact ea h
    have dv := (GroundCell.OneHoleShiftedExteriorForm.evaluation_mem Q f).memH1
    have dw := (GroundCell.OneHoleShiftedExteriorForm.evaluation_mem Q h).memH1
    have k3 := E.oneHoleRegularFormPair_squared_plateau g X Zc x A B fix dv dw
    have k4 : ⟪columnMult (Λ.supercell l hl) b (columnMult (Λ.supercell l hl) b (Q.evaluation f)),
        columnMult (Λ.supercell l hl) a (Q.evaluation h)⟫_ℂ =
        ⟪columnMult (Λ.supercell l hl) b (columnMult (Λ.supercell l hl) b (Q.evaluation f)),
          Q.evaluation h⟫_ℂ := by
      rw [← gateCLM_apply a (Q.evaluation h), ← ContinuousLinearMap.adjoint_inner_left,
        gateCLM_adjoint, gateCLM_apply, GroundCell.columnMult_plateau fix]
    rw [k1, k2, k3, k4]

/-- Hole masks at two scales are nested once the inner hole is at least twice the outer
one: the narrower mask equals one wherever the wider mask is nonzero. -/
theorem oneHoleSmoothRep_mul_of_scale (c : Cell) {w w' : ℝ} (hw : 0 < w) (hww : 2 * w ≤ w')
    (n : ℕ) (q : SectorConfig n) :
    oneHoleSmoothRep c w n q * oneHoleSmoothRep c w' n q = oneHoleSmoothRep c w' n q := by
  let p : ColumnIndex n := (0, 0, q)
  change oneHoleSmoothSymbol c w n p * oneHoleSmoothSymbol c w' n p = oneHoleSmoothSymbol c w' n p
  have hw' : 0 < w' := by linarith
  by_cases hm : p ∈ oneHoleSupport c w' n
  · have hp : p ∈ oneHoleSupport c (2 * w) n := fun i => by have := hm i; linarith
    rw [oneHoleSmoothSymbol_eq_one hw hp, one_mul]
  · rw [oneHoleSmoothSymbol_eq_zero hw' hm, mul_zero]

open ColumnEngine GateKinetic in
/-- **Conormal words of the cut one-hole column (J3a).** A finite family of one-tag
interior steps over a one-hole realization gives conormal graph families of the column
`u` through order `N`, whose root is the successively cropped column, when:
* the column has a weak chart gradient and vanishes outside `closedBall 0 R₀`;
* each step's tested row holds for `u` and its mask is the gate mask of a symmetric gate;
* later gates sit inside the plateau of earlier ones;
* earlier radial cutoffs are one on later outer sets;
* the chart forms are twice the regular pair plus `κ` times the inner product. -/
theorem oneHole_word_family {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X : Cell} {width shift : ℝ} {Q : E.OneHoleShiftedExteriorForm g X width shift}
    {inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)} {N : ℕ}
    (steps : Fin N → ConormalInteriorStep
      (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj))
    (gate : Fin N → Rep (spectators M l)) (d : ∀ i, FirstDerivatives (Λ.supercell l hl) (gate i))
    (sym : ∀ i (π : Equiv.Perm (Fin (spectators M l))) q, gate i (q ∘ π) = gate i q)
    (hJ : ∀ i, (steps i).J = gateMask Q inj (d i) (sym i))
    (fix : ∀ i j, i < j → ∀ q, gate i q * gate j q = gate j q)
    (scalar : ∀ i j, i < j → ∀ x ∈ (steps j).U, (steps i).χ ‖x‖ = 1) (Zc κ : ℝ)
    (formula : ∀ i, ∀ x ∈ (steps i).U, ∀ p q, (steps i).F₀.val x p q =
      2 * (E.oneHoleRegularFormPair g X Zc x (Q.evaluation p) (Q.evaluation q) +
        (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ))
    (u : Lp Q.Carrier 2 μ) (du : Fin 3 → Lp (ColumnSpace (Λ.supercell l hl) (spectators M l)) 2 μ)
    (weak : HasHilbertWeakGradient
      ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp u)
      (fun j => du j))
    (R₀ : ℝ) (support : ∀ᵐ x ∂μ, x ∉ closedBall (0 : Phys) R₀ → u x = 0)
    (rows : ∀ i, (steps i).Row u) :
    ∃ C : ConormalGraphFamily
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic N,
      (C.level []).val.fst = (List.ofFn steps).foldl (fun w s => s.crop w) u := by
  have norming : ∀ f, ‖f‖ ^ 2 =
      ‖(AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).spectator f‖ ^ 2 +
        ∑ i, ‖(AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).dy i f‖ ^ 2 := by
    intro f
    simp [AngularChartDomain.oneTag]
  let w : TransverseDomain.graph (ContinuousLinearMap.compLpL 2 μ (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic) :=
    ⟨WithLp.toLp 2 (u, WithLp.toLp 2 du), (TransverseDomain.mem_graph_iff _ _).mpr weak⟩
  have nested : (List.ofFn steps).Pairwise ConormalInteriorStep.Nested := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact oneHole_steps_nested (steps i) (steps j) (d i) (sym i) (d j) (sym j) (hJ i) (hJ j)
      (fix i j hij) (scalar i j hij) Zc κ (formula j)
  have sp : ∀ᵐ x ∂μ, x ∉ closedBall (0 : Phys) R₀ →
      TransverseDomain.observed (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic ((ConormalGraphFamily.single (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic w).level []) x = 0 := by
    filter_upwards [support, (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.coeFn_compLp u] with x hx hc hout
    change ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp u) x = 0
    rw [hc, hx hout, map_zero]
  have rs : ∀ s ∈ List.ofFn steps,
      s.Row ((ConormalGraphFamily.single (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic w).level []).val.fst := by
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact rows i
  have key := ConormalInteriorStep.advance_list norming (List.ofFn steps) nested
    (ConormalGraphFamily.single _ w) R₀ sp rs
  have hw : ((ConormalGraphFamily.single
      (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic w).level []).val.fst = u :=
    rfl
  obtain ⟨C, hC⟩ := key
  refine ⟨⟨C.level, fun V w' h => C.next V w' (by simpa using h)⟩, ?_⟩
  exact hC.trans (congrArg (fun z => (List.ofFn steps).foldl (fun w s => s.crop w) z) hw)

end ThermalCrystals.Ground

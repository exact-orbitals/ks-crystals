import ThermalCrystals.Ground.TwoHoleTailPhysicalRootTailDilation
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedSuccessor
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns

/-! The high angular tail of the second kinetic target and its
dilation use the same axes, output gate and chart. The raw second
sequence only needs to agree after localization. -/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section tail

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem projected_first_limit (k : ℕ) (Ω : Set Phys) (u v z w : Lp H 2 μ)
    (L : ℕ → H →L[ℂ] H)
    (root : ConormalGenerator.dilation.WeakDerivativeOn Ω (angularTail k u) (angularTail k v))
    (first : WeakTo (fun m => (L m).compLp u) z)
    (second : WeakTo (fun m => (L m).compLp v) w) :
    ConormalGenerator.dilation.WeakDerivativeOn Ω (angularTail k z) (angularTail k w) := by
  refine physical_successor_weak_limit (first.map (angularTail k)) (second.map (angularTail k)) ?_
  intro m
  change ConormalGenerator.dilation.WeakDerivativeOn Ω
    (angularTail k ((L m).compLp u)) (angularTail k ((L m).compLp v))
  rw [angularTail_compLp, angularTail_compLp]
  exact physical_successor_comp (L m) root

private theorem projected_fixed_agreement (k : ℕ) (J T : H →L[ℂ] H) (χ : ℝ → ℝ)
    (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1) (u v : Lp H 2 μ)
    (same : ∀ᵐ x ∂μ, χ ‖x‖ • J (T.compLp u x) = χ ‖x‖ • J (v x)) :
    ∀ᵐ x ∂μ, χ ‖x‖ • J (T.compLp (angularTail k u) x) = χ ‖x‖ • J (angularTail k v x) := by
  have eq := physical_localized_tail_agree k J χ meas unit (u := T.compLp u) (v := v) same
  unfold localizedTail at eq
  rw [angularTail_compLp] at eq
  filter_upwards [eq, J.coeFn_compLp (T.compLp (angularTail k u)),
    J.coeFn_compLp (angularTail k v)] with x hx h₁ h₂
  simpa only [h₁, h₂, Complex.coe_smul] using hx

theorem physical_projected_second_limit (k : ℕ) (J : H →L[ℂ] H)
    (χ : ℝ → ℝ) (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1)
    (R : ℝ) (core : ∀ r ≤ R, χ r = 1) {u v : Lp H 2 μ}
    (first : ConormalGenerator.dilation.WeakDerivativeOn (ball (0:Phys) R)
      (angularTail k u) (angularTail k v))
    (L : ℕ → H →L[ℂ] H) {a b : ℕ → Lp H 2 μ} {z w : Lp H 2 μ}
    (wa : WeakTo a z) (wb : WeakTo b w)
    (ha : ∀ n, ∀ᵐ x ∂μ, χ ‖x‖ • J (((L n).compLp u) x) = χ ‖x‖ • J (a n x))
    (hb : ∀ n, ∀ᵐ x ∂μ, χ ‖x‖ • J (((L n).compLp v) x) = χ ‖x‖ • J (b n x)) :
    ConormalGenerator.dilation.WeakDerivativeOn (ball (0:Phys) R)
      (J.compLp (angularTail k z)) (J.compLp (angularTail k w)) :=
  physical_paired_successor_limit J χ R core first L
    (wa.map (angularTail k)) (wb.map (angularTail k))
    (fun n => projected_fixed_agreement k J (L n) χ meas unit u (a n) (ha n))
    (fun n => projected_fixed_agreement k J (L n) χ meas unit v (b n) (hb n))

end tail

namespace TransverseDomain

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

variable [TopologicalSpace.SeparableSpace K]

section columns

variable {F A : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]

/-- Apply with the two graphs returned by physical_paired_jet. -/
abbrev PhysicalPairedTailDilation (G : AngularChartDomain F A H 3)
    {top : ℕ} {b t : ℝ} (p₀ : PhysicalPairScales top b t) (i : Fin 3) : Prop :=
  ∀ {Ncol j₀ m₀ : ℕ} {ε E₁ C : ℝ} (Cr : ConormalChartColumns G.kinetic Ncol),
  1 ≤ j₀ → j₀ < Ncol →
  ∀ (J : ℕ → G.Mask) (B : H →L[ℂ] H) {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ),
  (∀ w : List ConormalGenerator, w.length ≤ j₀ →
    PhysicalPairedSections G J p₀.χ B (Cr.column w) i mη p₀.step m₀ ε E₁ C) →
  ∀ V V' : Lp F 2 μ,
  (∀ᵐ x ∂μ, (G.kinetic.compLp V) x =
    p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (Cr.column [])) x)) →
  (∀ᵐ x ∂μ, (G.kinetic.compLp V') x =
    p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (Cr.column [.dilation])) x)) →
  ∀ (j : Fin 3) (k : ℕ), ConormalGenerator.dilation.WeakDerivativeOn (ball (0:Phys) (t/(2*((top:ℝ)+2))))
    ((J 0).value.compLp (angularTail k (B.compLp ((G.dy j).compLp V))))
    ((J 0).value.compLp (angularTail k (B.compLp ((G.dy j).compLp V'))))

private theorem tail_dilation_of_weak (G : AngularChartDomain F A H 3)
    {top : ℕ} {b t : ℝ} (p₀ : PhysicalPairScales top b t) (i : Fin 3)
    (weak : ∀ u : Lp F 2 μ, WeakTo (fun m => (yQuot i (p₀.step m)).compLp (G.kinetic.compLp u))
      ((G.dy i).compLp u)) :
    PhysicalPairedTailDilation G p₀ i := by
  intro Ncol j₀ m₀ ε E₁ C Cr one room J B η mη paid V V' read read' j k
  have pos : 0 < Ncol := lt_of_le_of_lt (Nat.zero_le _) room
  have base := physical_paired_sequence G J p₀.χ B _ V i j mη p₀.step (paid [] (Nat.zero_le _)) read
  have succ := physical_paired_sequence G J p₀.χ B _ V' i j mη p₀.step (paid [.dilation] one) read'
  let R := t/(2*((top:ℝ)+2))
  have root := physical_root_tail_dilation Cr pos k (ball (0:Phys) R)
  -- Explicit columns: with placeholders, unification unfolds the difference quotients.
  have first := projected_first_limit k (ball (0:Phys) R)
    (G.kinetic.compLp (Cr.column [])) (G.kinetic.compLp (Cr.column [.dilation]))
    ((G.dy i).compLp (Cr.column [])) ((G.dy i).compLp (Cr.column [.dilation]))
    (fun m => yQuot i (p₀.step m)) root (weak (Cr.column [])) (weak (Cr.column [.dilation]))
  have unit (r : ℝ) : |p₀.χ 0 r| ≤ 1 :=
    (abs_of_nonneg (p₀.cuts.pos 0 r)).trans_le (p₀.cuts.unit 0 r)
  exact physical_projected_second_limit k (J 0).value (p₀.χ 0) (p₀.cuts.meas 0) unit R
    (p₀.cuts.core 0) first (physicalAxisOp (K := K) mη p₀.step j) base.1 succ.1 base.2 succ.2

end columns

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine

import ThermalCrystals.Ground.TwoHoleTailPhysicalTailSuccessor
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedTailDilation

/-! Pass an arbitrary conormal generator through the two transverse
limits. Only the second step needs a change of representative and
its equality is used behind the literal output gate. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain
open private projected_fixed_agreement from ThermalCrystals.Ground.TwoHoleTailPhysicalPairedTailDilation

local notation "μ" => (volume : Measure Phys)

section first

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem physical_tail_first_successor {X : ConormalGenerator} {Ω : Set Phys}
    {k : ℕ} {u v z w : Lp H 2 μ} (L : ℕ → H →L[ℂ] H)
    (root : X.WeakDerivativeOn Ω (angularTail k u) (angularTail k v))
    (left : WeakTo (fun m => (L m).compLp u) z)
    (right : WeakTo (fun m => (L m).compLp v) w) :
    X.WeakDerivativeOn Ω (angularTail k z) (angularTail k w) := by
  refine physical_successor_weak_limit (left.map (angularTail k)) (right.map (angularTail k)) ?_
  intro m
  change X.WeakDerivativeOn Ω (angularTail k ((L m).compLp u)) (angularTail k ((L m).compLp v))
  rw [angularTail_compLp, angularTail_compLp]
  exact physical_successor_comp (L m) root

end first

variable {K F Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

local notation "H₀" => Lp K 2 μ

/-- The first localized graphs V and V' are those retained for the
two adjacent x words. Their construction need not share a subsequence. -/
theorem physical_tail_second_successor (G : AngularChartDomain F Q H₀ 3)
    {X : ConormalGenerator} {k : ℕ} {top m₀ : ℕ} {b t ε E₁ C : ℝ}
    (p₀ : PhysicalPairScales top b t) (J : ℕ → G.Mask) (B : H₀ →L[ℂ] H₀)
    {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (i j : Fin 3) (U U' V V' : Lp F 2 μ)
    (left : PhysicalPairedSections G J p₀.χ B U i mη p₀.step m₀ ε E₁ C)
    (right : PhysicalPairedSections G J p₀.χ B U' i mη p₀.step m₀ ε E₁ C)
    (read : ∀ᵐ x ∂μ, (G.kinetic.compLp V) x = p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp U) x))
    (read' : ∀ᵐ x ∂μ, (G.kinetic.compLp V') x = p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp U') x))
    (first : X.WeakDerivativeOn (ball (0:Phys) (t/(2*((top:ℝ)+2))))
      (angularTail k ((G.dy i).compLp U)) (angularTail k ((G.dy i).compLp U'))) :
    X.WeakDerivativeOn (ball (0:Phys) (t/(2*((top:ℝ)+2))))
      ((J 0).value.compLp (angularTail k (B.compLp ((G.dy j).compLp V))))
      ((J 0).value.compLp (angularTail k (B.compLp ((G.dy j).compLp V')))) := by
  have a := physical_paired_sequence G J p₀.χ B U V i j mη p₀.step left read
  have b' := physical_paired_sequence G J p₀.χ B U' V' i j mη p₀.step right read'
  have unit (r : ℝ) : |p₀.χ 0 r| ≤ 1 :=
    (abs_of_nonneg (p₀.cuts.pos 0 r)).trans_le (p₀.cuts.unit 0 r)
  let L := physicalAxisOp (K := K) mη p₀.step j
  refine physical_paired_successor_limit (J 0).value (p₀.χ 0) _ (p₀.cuts.core 0) first L
    (a.1.map (angularTail k)) (b'.1.map (angularTail k)) ?_ ?_
  · exact fun n => projected_fixed_agreement k (J 0).value (L n) (p₀.χ 0)
      (p₀.cuts.meas 0) unit _ _ (a.2 n)
  · exact fun n => projected_fixed_agreement k (J 0).value (L n) (p₀.χ 0)
      (p₀.cuts.meas 0) unit _ _ (b'.2 n)

end ThermalCrystals.Ground.ColumnEngine

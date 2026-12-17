import ThermalCrystals.Ground.TwoHoleTailPhysicalAxisLocal
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedLimit
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootOrders

/-! Use the first axis at the base stage only once. In particular the
localized graph, convergent kinetic representative and its limit do
not depend on the regularizer or the angular order. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section axis

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

local notation "H" => Lp K 2 μ

def physicalAxisOp {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (step : ℕ → ℝ) (i : Fin 3) (m : ℕ) : H →L[ℂ] H :=
  physicalCutOp (cutShift _ mη (step m • EuclideanSpace.single i 1)) (step m)

/-- The two indices are independent. The input is the original kinetic
word. Both operators still include the physical shift cutoff. -/
def PhysicalPaidGrid (A : AngularEnergyFibre H Q 3) (J : H →L[ℂ] H) (χ : ℝ → ℝ)
    (u : Lp H 2 μ) {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (step : ℕ → ℝ) (i : Fin 3) (m₀ : ℕ) (ε C : ℝ) : Prop :=
  ∀ (j : Fin 3) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ st : ConormalStage, st.slot ≤ m₀+2 →
    ∀ m n : ℕ, PhysicalPaidValue A st.lemK (st.lemA ε) δ J χ
      ((physicalAxisOp (K := K) mη step j n).compLp ((physicalAxisOp (K := K) mη step i m).compLp u)) C

end axis

section paired

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

def PhysicalPairedSections (G : AngularChartDomain F Q H 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H →L[ℂ] H)
    (U : Lp F 2 μ) (i : Fin 3) {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (step : ℕ → ℝ) (m₀ : ℕ) (ε E₁ C : ℝ) : Prop :=
  ∃ Z : Lp F 2 μ, ‖Z‖^2 ≤ E₁ ∧
    (∀ᵐ x ∂μ, (G.kinetic.compLp Z) x = χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp U) x)) ∧
    ∀ (j : Fin 3) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ st : ConormalStage, st.slot ≤ m₀+2 →
      PhysicalPairedRead G.fibre st.lemK (st.lemA ε) δ (J 0).value (χ 0)
        (fun n => (physicalAxisOp (K := K) mη step j n).compLp ((G.dy i).compLp U))
        (fun n => B.compLp ((yQuot j (step n)).compLp (G.kinetic.compLp Z)))
        (B.compLp ((G.dy j).compLp Z)) C

private theorem paired_first_graph [TopologicalSpace.SeparableSpace F]
    (G : AngularChartDomain F Q H 3) (W : G.Mask)
    (norming : ∀ f, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i, ‖G.dy i f‖^2)
    (U : Lp F 2 μ) (i : Fin 3) {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (S : Phys → F →L[ℂ] F) (image : ∀ h f, G.kinetic (S h f) = cutShift _ mη h (G.kinetic f))
    (step : ℕ → ℝ) {χ : ℕ → ℝ → ℝ} {top : ℕ} {t c E₁ : ℝ}
    (cuts : PhysicalRootCutoffs top t c χ)
    (first : ∀ m u, W.value (physicalAxisOp (K := K) mη step i m u) = W.value (yQuot i (step m) u))
    (base : PhysicalAxisBase G W (χ 1) U (fun m => S (step m • EuclideanSpace.single i 1)) step E₁)
    (weak : WeakTo (fun m => (yQuot i (step m)).compLp (G.kinetic.compLp U))
      ((G.dy i).compLp U)) :
    ∃ Z : Lp F 2 μ, ‖Z‖^2 ≤ E₁ ∧
      ∀ᵐ x ∂μ, (G.kinetic.compLp Z) x = χ 1 ‖x‖ • W.value (((G.dy i).compLp U) x) := by
  have unit (r : ℝ) : |χ 1 r| ≤ 1 :=
    (abs_of_nonneg (cuts.pos 1 r)).trans_le (cuts.unit 1 r)
  have mem := (cuts.smooth 1).continuous.memLp_top_of_hasCompactSupport (cuts.compact 1) μ
  let h := fun m => step m • EuclideanSpace.single i (1:ℝ)
  exact physical_axis_local_graph (ipF := ipF) G W (χ 1) norming mem (cuts.meas 1) unit
    U i step (fun m => S (h m)) (fun m => cutShift _ mη (h m))
    (fun m => image (h m)) first base weak

end paired

namespace TransverseDomain

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [TopologicalSpace.SeparableSpace K]

local notation "H" => Lp K 2 μ

theorem physical_paired_chart {E : Q →L[ℂ] H} (inj : Function.Injective E)
    (U : Lp (graph E) 2 μ) (i : Fin 3)
    {η : Phys → ℝ} (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (S : Phys → ↥(graph E) →L[ℂ] ↥(graph E))
    (image : ∀ h f, (chart E inj).kinetic (S h f) = cutShift _ mη h ((chart E inj).kinetic f))
    (step : ℕ → ℝ) (nz : ∀ m, step m ≠ 0)
    (small : ∀ m, |step m| ≤ 1) (lim : Tendsto step atTop (𝓝 0))
    (J : ℕ → (chart E inj).Mask) (B : H →L[ℂ] H)
    {χ : ℕ → ℝ → ℝ} {top m₀ : ℕ} {t c ε E₁ C : ℝ}
    (cuts : PhysicalRootCutoffs top t c χ) (nest : ∀ r, χ 1 r * χ 0 r = χ 0 r)
    (hε : 0 < ε) (he : ε < 1/4)
    (first : ∀ m u, (J 1).value (physicalAxisOp (K := K) mη step i m u) = (J 1).value (yQuot i (step m) u))
    (gate : ∀ j n u, (J 0).value (physicalAxisOp (K := K) mη step j n u) =
      (J 0).value (B (yQuot j (step n) ((J 1).value u))))
    (base : PhysicalAxisBase
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph (Q := Q) (K := K) E)
      (chart E inj) (J 1) (χ 1) U (fun m => S (step m • EuclideanSpace.single i 1)) step E₁)
    (paid : PhysicalPaidGrid (physicalProjectedFibre E inj) (J 0).value (χ 0)
      ((chart E inj).kinetic.compLp U) mη step i m₀ ε C) :
    PhysicalPairedSections
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph (Q := Q) (K := K) E)
      (chart E inj) J χ B U i mη step m₀ ε E₁ C := by
  letI ip : InnerProductSpace ℂ ↥(graph E) :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph (Q := Q) (K := K) E
  letI : TopologicalSpace.SeparableSpace Q := separable_of_embedding E inj
  letI : TopologicalSpace.SeparableSpace ↥(graph E) :=
    separable_of_embedding (chart E inj).kinetic ((chart E inj).embed_inj.comp (chart E inj).spec_inj)
  have unit (r : ℝ) : |χ 0 r| ≤ 1 :=
    (abs_of_nonneg (cuts.pos 0 r)).trans_le (cuts.unit 0 r)
  have loc := paired_first_graph (ipF := ip) (chart E inj) (J 1) (chart_norming E inj)
    U i mη S image step cuts first base (chart_yQuot_weakTo_full inj U i step nz small lim)
  refine loc.elim fun Z hz => ⟨Z, hz.1, hz.2, ?_⟩
  intro j δ hδ hδ₁ st hs
  exact physical_paired_limit inj U Z i j step nz small lim (J 0).value (J 1).value B
    (physicalAxisOp (K := K) mη step i) (physicalAxisOp (K := K) mη step j) first (gate j)
    (χ 0) (χ 1) (cuts.meas 0) unit nest hz.2 (stage_hyps st hε he).1 hδ
    (paid j δ hδ hδ₁ st hs)

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine

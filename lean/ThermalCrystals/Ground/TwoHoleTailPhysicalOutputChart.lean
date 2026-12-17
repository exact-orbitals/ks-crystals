import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputLimit
import ThermalCrystals.Ground.TwoHoleTailPhysicalRetainedWeak
import ThermalCrystals.Ground.GenericAngularSupportedColumn

/-! Specialize the first-axis closure to the original physical step
sequence and the output mask. The selected root and its derivative
are the same kinetic columns for every regularizer. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

def PhysicalOutputSections {H Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (A : AngularEnergyFibre H Q 3) (J : H →L[ℂ] H) (χ : ℝ → ℝ)
    (u : Lp H 2 μ) (k : ℕ) (a C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ D : AngularEnergySection A k a δ,
    D.u = u ∧ D.J = J ∧ D.χ = χ ∧ D.energy ≤ C

/-- The specialization of the lower payments to one word and angular stage. -/
def PhysicalOutputPayments {F Q H : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain F Q H 3) (J : G.Mask) (χ : ℝ → ℝ)
    (U : Lp F 2 μ) (S : Phys → F →L[ℂ] F) (step : ℕ → ℝ)
    (k : ℕ) (a E₀ E₁ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalRootSection G J χ U k a δ E₀ ∧
    ∀ (i : Fin 3) (m : ℕ),
      let h := step m • EuclideanSpace.single i (1:ℝ)
      PhysicalRootSection G J χ ((step m)⁻¹ • ((S h).compLp U - U)) k a δ E₁

namespace TransverseDomain

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

private theorem output_sections_of_payments {F A B : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [TopologicalSpace.SeparableSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [TopologicalSpace.SeparableSpace (Lp B 2 μ)]
    (G : AngularChartDomain F A (Lp B 2 μ) 3) (closed : G.fibre.JetClosed)
    (J : G.Mask) (χ : ℝ → ℝ) (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1)
    (U : Lp F 2 μ) (S : Phys → F →L[ℂ] F) (T : Phys → Lp B 2 μ →L[ℂ] Lp B 2 μ)
    (image : ∀ h f, G.kinetic (S h f) = T h (G.kinetic f))
    (step : ℕ → ℝ)
    (gate : ∀ (i : Fin 3) (s : ℝ) v,
      J.value (physicalCutOp (T (s • EuclideanSpace.single i 1)) s v) = J.value (yQuot i s v))
    (weak : ∀ i : Fin 3, WeakTo (fun m => (yQuot i (step m)).compLp (G.kinetic.compLp U))
      ((G.dy i).compLp U))
    {k : ℕ} {a E₀ E₁ : ℝ} (ha : 0 ≤ a)
    (paid : PhysicalOutputPayments G J χ U S step k a E₀ E₁) :
    PhysicalOutputSections G.fibre J.value χ (G.kinetic.compLp U) k a E₀ ∧
    ∀ i, PhysicalOutputSections G.fibre J.value χ ((G.dy i).compLp U) k a (5 * E₁) := by
  constructor
  · intro δ hd small
    obtain ⟨D, u, j, c, _, bound⟩ := (paid δ hd small).1
    exact ⟨D, u, j, c, bound⟩
  intro i δ hd small
  let h := fun m => step m • EuclideanSpace.single i (1:ℝ)
  exact physical_output_axis_limit (ipF := ipF) G closed J χ meas unit U i step
    (fun m => S (h m)) (fun m => T (h m)) (fun m => image (h m))
    (fun m => gate i (step m)) (weak i) ha hd ((paid δ hd small).2 i)

theorem physical_output_chart (E : Q →L[ℂ] K) (inj : Function.Injective E)
    {b t : ℝ} (mY : MeasurableSet (ball (0:Phys) b)) {top : ℕ}
    (p₀ : PhysicalPairScales top b t) (e : PhysicalPairCut b)
    (J : (supportedChart E inj mY).Mask) (W : K →L[ℂ] K)
    (read : ∀ v, ⇑(J.value v) =ᵐ[μ] fun y => rootRadialCut p₀.h₀ 0 y • W (v y))
    (U : GraphColumn E mY) {k : ℕ} {a E₀ E₁ : ℝ} (ha : 0 ≤ a) :
    let G := supportedChart E inj mY
    let S := graphShift E mY e.η e.sm e.cp e.off
    PhysicalOutputPayments (ipF := physicalGraphIP E mY) G J (p₀.χ 0) U S p₀.step k a E₀ E₁ →
    PhysicalOutputSections G.fibre J.value (p₀.χ 0) (G.kinetic.compLp U) k a E₀ ∧
    ∀ i, PhysicalOutputSections G.fibre J.value (p₀.χ 0) ((G.dy i).compLp U) k a (5 * E₁) := by
  intro G S paid
  letI : TopologicalSpace.SeparableSpace ↥(supported Q mY) :=
    separable_of_embedding (embed E mY) (embed_injective E inj mY)
  let mη := cutMul e.η e.sm e.cp
  have hb : 0 < b := by linarith only [p₀.width, p₀.pos]
  have flat (y : Phys) (hy : rootRadialCut p₀.h₀ 0 y ≠ 0) : e.η y = 1 := by
    have core := physical_radial_root_support p₀.pos p₀.room 0 (Nat.zero_le _) (subset_tsupport _ hy)
    exact e.half (closedBall_subset_ball (by linarith only [hb] : b/4 < b/2) core)
  have unit (r : ℝ) : |p₀.χ 0 r| ≤ 1 :=
    (abs_of_nonneg (p₀.cuts.pos 0 r)).trans_le (p₀.cuts.unit 0 r)
  have closed : G.fibre.JetClosed := chart_jetClosed (embed E mY) (embed_injective E inj mY)
  exact output_sections_of_payments (ipF := physicalGraphIP E mY) G closed J (p₀.χ 0)
    (p₀.cuts.meas 0) unit U S (cutShift _ mη)
    (fun h => graphShift_kinetic E mY e.η e.sm e.cp e.off h inj) p₀.step
    (physical_inner_cut_read J.value (rootRadialCut p₀.h₀ 0) e.η mη W read flat)
    (fun i => chart_yQuot_weakTo_full (embed_injective E inj mY) U i p₀.step p₀.nz p₀.unit p₀.lim)
    ha paid

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine

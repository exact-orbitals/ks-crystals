import ThermalCrystals.Ground.TwoHoleTailAssemblyYBridge
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns
import ThermalCrystals.Ground.TwoHoleTailPhysicalGatedCut
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedScales
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairCut
import ThermalCrystals.Ground.GenericAngularWeightedProjection

/-! The wider first-axis payment is on the cut graph quotient. Its
projected kinetic row converges weakly in the whole y fibre behind
the first wider gate, with the original steps and no new extraction. -/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

private theorem retained_mask_eq (J P D : H →L[ℂ] H)
    (plain : ∀ v, J (P v) = J (D v)) (v : Lp H 2 μ) :
    J.compLp (P.compLp v) = J.compLp (D.compLp v) := by
  apply Lp.ext
  filter_upwards [J.coeFn_compLp (P.compLp v), J.coeFn_compLp (D.compLp v),
    P.coeFn_compLp v, D.coeFn_compLp v] with x hp hd a b
  exact hp.trans ((congrArg J a).trans ((plain (v x)).trans ((congrArg J b).symm.trans hd.symm)))

private theorem retained_tail_eq (J : H →L[ℂ] H) (k : ℕ) {u v : Lp H 2 μ}
    (eq : J.compLp u = J.compLp v) :
    J.compLp (angularTail k u) = J.compLp (angularTail k v) :=
  (angularTail_compLp k J u).symm.trans
    ((congrArg (fun w : Lp H 2 μ => angularTail k w) eq).trans (angularTail_compLp k J v))

section columns

variable {F A : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]

theorem physical_projected_cut_read (G : AngularChartDomain F A H 3)
    (S : F →L[ℂ] F) (T J : H →L[ℂ] H)
    (image : ∀ f, G.kinetic (S f) = T (G.kinetic f))
    (i : Fin 3) (s : ℝ) (plain : ∀ v, J (physicalCutOp T s v) = J (yQuot i s v))
    (u : Lp F 2 μ) (k : ℕ) :
    J.compLp (angularTail k (G.kinetic.compLp (s⁻¹ • (S.compLp u - u)))) =
      J.compLp (angularTail k ((yQuot i s).compLp (G.kinetic.compLp u))) := by
  have cut := physical_kinetic_cut_read G.kinetic S T image u s
  have masked := retained_mask_eq J (physicalCutOp T s) (yQuot i s) plain (G.kinetic.compLp u)
  exact retained_tail_eq J k ((congrArg (fun w : Lp H 2 μ => J.compLp w) cut).trans masked)

abbrev PhysicalRetainedWeak (G : AngularChartDomain F A H 3)
    (J : H →L[ℂ] H) (S : Phys → F →L[ℂ] F) (step : ℕ → ℝ) : Prop :=
  ∀ (u : Lp F 2 μ) (i : Fin 3) (k : ℕ),
    WeakTo (fun m =>
      let h := step m • EuclideanSpace.single i (1:ℝ)
      J.compLp (angularTail k (G.kinetic.compLp ((step m)⁻¹ • ((S h).compLp u - u)))))
      (J.compLp (angularTail k ((G.dy i).compLp u)))

private theorem retained_of_plain (G : AngularChartDomain F A H 3)
    (J : H →L[ℂ] H) (S : Phys → F →L[ℂ] F) (T : Phys → H →L[ℂ] H)
    (image : ∀ h f, G.kinetic (S h f) = T h (G.kinetic f))
    (step : ℕ → ℝ)
    (plain : ∀ (i : Fin 3) (s : ℝ) v,
      J (physicalCutOp (T (s • EuclideanSpace.single i 1)) s v) = J (yQuot i s v))
    (weak : ∀ u : Lp F 2 μ, ∀ i : Fin 3,
      WeakTo (fun m => (yQuot i (step m)).compLp (G.kinetic.compLp u)) ((G.dy i).compLp u)) :
    PhysicalRetainedWeak G J S step := by
  intro u i k
  have eq (m : ℕ) := physical_projected_cut_read G _ _ J
    (image (step m • EuclideanSpace.single i 1)) i (step m) (plain i (step m)) u k
  have changeSeq := funext eq
  rw [changeSeq]
  exact ((weak u i).map (angularTail k)).map (J.compLpL 2 μ)

end columns

theorem physical_retained_first_weak [TopologicalSpace.SeparableSpace K]
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E)
    {b t : ℝ} (mY : MeasurableSet (ball (0:Phys) b)) {top : ℕ} (one : 1 ≤ top)
    (p₀ : PhysicalPairScales top b t) (e : PhysicalPairCut b)
    (J : H →L[ℂ] H) (W : K →L[ℂ] K)
    (read : ∀ v, ⇑(J v) =ᵐ[μ] fun y => rootRadialCut p₀.h₀ 1 y • W (v y)) :
    PhysicalRetainedWeak (ipF := physicalGraphIP E mY) (supportedChart E inj mY) J
      (graphShift E mY e.η e.sm e.cp e.off) p₀.step := by
  letI : TopologicalSpace.SeparableSpace ↥(supported Q mY) :=
    separable_of_embedding (embed E mY) (embed_injective E inj mY)
  let mη := cutMul e.η e.sm e.cp
  have hb : 0 < b := by linarith only [p₀.width, p₀.pos]
  have flat (y : Phys) (hy : rootRadialCut p₀.h₀ 1 y ≠ 0) : e.η y = 1 := by
    have core := physical_radial_root_support p₀.pos p₀.room 1 one (subset_tsupport _ hy)
    exact e.half (closedBall_subset_ball (by linarith only [hb] : b/4 < b/2) core)
  exact retained_of_plain (ipF := physicalGraphIP E mY) (supportedChart E inj mY) J
    (graphShift E mY e.η e.sm e.cp e.off) (cutShift _ mη)
    (fun h => graphShift_kinetic E mY e.η e.sm e.cp e.off h inj) p₀.step
    (physical_inner_cut_read J (rootRadialCut p₀.h₀ 1) e.η mη W read flat)
    (fun u i => chart_yQuot_weakTo_full (embed_injective E inj mY) u i p₀.step p₀.nz p₀.unit p₀.lim)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleAgreement

/-! The three agreements and the three jet and mask bounds share one
mixed coefficient at each rung. This statement has no physical cell
parameters, so its all-rung use can be checked before the kernel. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {F A K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def PhysicalKernelBound {U : Set Phys} (Gy : ConormalChartForm F U)
    (J J₂ : F →L[ℂ] F) (t : ℝ) (K₂ : ℕ) (Cy : ℝ) : Prop :=
  (∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f w,
    ‖iteratedFDeriv ℝ i (fun y => Gy.val y f w) x‖ ≤ Cy * ‖f‖ * ‖w‖) ∧
  ∀ x ∈ ball (0:Phys) t, ∀ f w, Gy.val x (J (J f)) w = Gy.val x (J f) (J₂ w)

def PhysicalRungKernel (G : AngularChartDomain F A (Lp K 2 μ) 3)
    (J Jh Jk Jhk : G.Mask) (ζ κ c d : ℝ) (S S' T R : F →L[ℂ] F)
    (B B' : F →L⋆[ℂ] F →L[ℂ] ℂ) {U : Set Phys} (ho : IsOpen U)
    (F₀ : ConormalChartForm F U) (t : ℝ) (K₂ : ℕ) (Cy Cy₂ : ℝ) : Prop :=
    let D := angularTransverseForm G.kinetic G.dy
      ((radialVelocity 0).comp (ContinuousLinearMap.pi G.dy)) ζ κ
    let Fm := F₀.addConstant ho D
    let Hi := yQuotientChartForm ho Fm c S S'
    let Hj := yQuotientChartForm ho Fm d T R
    let Gi := yQuotientChartForm ho F₀ c S S'
    let Gj := yQuotientChartForm ho F₀ d T R
    ∃ Ghat : ConormalChartForm F U,
      PhysicalKernelBound Gi J.full Jh.full t K₂ Cy ∧
      PhysicalKernelBound Gj J.full Jk.full t K₂ Cy ∧
      PhysicalKernelBound Ghat J.full Jhk.full t K₂ Cy₂ ∧
      (∀ f x w, Hi.val x (J.full (J.full f)) w =
        (Gi.addConstant ho (((c:ℂ)*ζ) • B)).val x (J.full (J.full f)) w) ∧
      (∀ f x w, Hj.val x (J.full (J.full f)) w =
        (Gj.addConstant ho (((d:ℂ)*ζ) • B')).val x (J.full (J.full f)) w) ∧
      ∀ f x w, (yQuotientChartForm ho Hi d T R).val x (J.full (J.full f)) w =
        (Ghat.addConstant ho (physicalMixedForm B c d ζ T R)).val x (J.full (J.full f)) w

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

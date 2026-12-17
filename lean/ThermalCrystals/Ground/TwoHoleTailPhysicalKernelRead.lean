import ThermalCrystals.Ground.TwoHoleTailYWordEquation
import ThermalCrystals.Ground.TwoHoleTailYShift

/-! Separate the carrier identity from the two graph projections.
The quotient algebra uses only two maps between supported columns.
The graph instance is needed only when specializing the projections. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {Y : Set Phys} (mY : MeasurableSet Y)

/-- Use for the forward cutoff and, separately, the reverse test cutoff. -/
theorem physical_shift_spectator_value {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ Y, η y = 0) (h : Phys) (f : graph (embed E mY)) :
    ((supportedChart E inj mY).spectator (graphShift E mY η sm cp off h f)).val =
      cutShift _ (cutMul η sm cp) h ((supportedChart E inj mY).spectator f).val := by
  exact congrArg (fun q : supported Q mY => q.val)
    (graphShift_spectator E mY η sm cp off h inj f)

/-- The physical caller supplies the two scalar pairings and the
carrier change of variables. No integral or graph is unfolded here. -/
theorem physical_kernel_read_of_shift {V : Type*} [NormedAddCommGroup V] [ipV : InnerProductSpace ℂ V]
    {U : Set Phys} (ho : IsOpen U) (F₀ : ConormalChartForm V U)
    (c : ℝ) (S R : V →L[ℂ] V) (p : V → ↥(supported Q mY))
    (L T : Lp Q 2 μ →L[ℂ] Lp Q 2 μ)
    (forward : ∀ w, (p (S w)).val = L (p w).val)
    (reverse : ∀ f, (p (R f)).val = T (p f).val)
    (pair kernel : Lp Q 2 μ → Lp Q 2 μ → ℂ)
    (x : Phys) (read : ∀ f w, F₀.val x f w = pair (p f).val (p w).val)
    (move : ∀ u v : Lp Q 2 μ,
      (∀ᵐ y ∂μ, y ∉ Y → u y = 0) → (∀ᵐ y ∂μ, y ∉ Y → v y = 0) →
      (∀ᵐ y ∂μ, y ∉ Y → T u y = 0) →
      (c : ℂ) • (pair u (L v) - pair (T u) v) = kernel u (L v)) (f w : V) :
    (yQuotientChartForm ho F₀ c S R).val x f w = kernel (p f).val (L (p w).val) := by
  have supp (z : V) : ∀ᵐ y ∂μ, y ∉ Y → (p z).val y = 0 :=
    (mem_supported_iff mY _).mp (p z).property
  have back : ∀ᵐ y ∂μ, y ∉ Y → T (p f).val y = 0 := by
    rw [← reverse f]
    exact supp (R f)
  refine (yQuotientForm_apply F₀.val c S R x f w).trans ?_
  rw [read f (S w), read (R f) w, forward w, reverse f]
  exact move _ _ (supp f) (supp w) back

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

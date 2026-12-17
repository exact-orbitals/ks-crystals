import ThermalCrystals.Ground.TwoHoleTailPhysicalYForm
import ThermalCrystals.Ground.TwoHoleTailPhysicalPadCutoff

/-! Support for the reverse test in the ordered second difference.
The derivative of the reverse cutoff multiplies the translated kinetic
coordinate. Both summands therefore vanish outside the same collar. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem reverse_cut_support {S V : Set Phys} {k : Phys}
    (inside : ∀ y ∈ S, y+k ∈ V) (a : Phys → ℂ) (ma : MemLp a ⊤ μ)
    (u : Lp K 2 μ) (hu : ∀ᵐ y ∂μ, y ∉ S → u y = 0) :
    ∀ᵐ z ∂μ, z ∉ V → cutShift a ma (-k) u z = 0 := by
  have tr := (measurePreserving_add_right μ (-k)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [cutShift_ae a ma (-k) u, tr.eventually hu] with z hz hu' hv
  have hs : z + -k ∉ S := by
    intro hin
    exact hv (by simpa only [add_assoc, neg_add_cancel, add_zero] using inside _ hin)
  rw [hz, hu' hs, smul_zero]

private theorem reverse_dy_support {S V : Set Phys} {k : Phys}
    (inside : ∀ y ∈ S, y+k ∈ V)
    (a b : Phys → ℂ) (ma : MemLp a ⊤ μ) (mb : MemLp b ⊤ μ)
    (u w : Lp K 2 μ) (hu : ∀ᵐ y ∂μ, y ∉ S → u y = 0) (hw : ∀ᵐ y ∂μ, y ∉ S → w y = 0) :
    ∀ᵐ z ∂μ, z ∉ V → (cutShift a ma (-k) u + scalarMul b mb (yShift (-k) w)) z = 0 := by
  change ∀ᵐ z ∂μ, z ∉ V → (cutShift a ma (-k) u + cutShift b mb (-k) w) z = 0
  filter_upwards [Lp.coeFn_add (cutShift a ma (-k) u) (cutShift b mb (-k) w),
    reverse_cut_support inside a ma u hu, reverse_cut_support inside b mb w hw] with z hz h₁ h₂ hv
  rw [hz, Pi.add_apply, h₁ hv, h₂ hv, add_zero]

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

theorem physical_reverse_test_support
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η) (k : Phys)
    (ok : ∀ y ∉ Y, η (y-k) = 0) (J : (supportedChart E inj mY).Mask)
    {S V : Set Phys} (inside : ∀ y ∈ S, y+k ∈ V)
    (van : ∀ u, ∀ᵐ y ∂μ, y ∉ S → J.value u y = 0) (f : graph (embed E mY)) :
    let G := supportedChart E inj mY
    let R := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let a := R (J.full (J.full f))
    (∀ᵐ z ∂μ, z ∉ V → G.kinetic a z = 0) ∧
      ∀ i, ∀ᵐ z ∂μ, z ∉ V → G.dy i a z = 0 := by
  intro G R a
  have p := mask_twice_vanish_of G J S van f
  let s := contDiff_shift sm k
  let c := hasCompactSupport_shift cp k
  constructor
  · unfold a R G
    rw [graphShift_kinetic E mY _ s c ok (-k) inj]
    exact reverse_cut_support inside _ (cutMul _ s c) _ p.1
  · intro i
    unfold a R G
    rw [graphShift_dy E mY _ s c ok (-k) inj]
    exact reverse_dy_support inside _ _ (cutMul _ s c) (cutDerivMul _ s c i) _ _ (p.2 i) p.1

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

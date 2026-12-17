import ThermalCrystals.Ground.TwoHoleTailYShift
import ThermalCrystals.Ground.GenericConormalInteriorStep

/-!
# Padded physical graph tests under a y-shift

A reverse-shifted masked test belongs to the plateau of an outer gate if the
spectator multiplier is fixed by the outer spectator multiplier and the
translated transverse support is inside the outer cutoff's plateau.
Kinetic injectivity upgrades the pointwise identity to the full graph.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volY" => (volume : Measure Phys)

universe v

variable {Q : Type*} {K : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An outer plateau gate fixes a shifted twice-masked graph test. The step
is signed, so the reverse shift uses this lemma with `h` replaced by `-h`. -/
theorem graphShift_twiceMasked_fixed
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
    (η : Phys → ℝ) (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η) (off : ∀ y ∉ Y, η y = 0)
    (h : Phys) (I O : (supportedChart E inj mY).Mask) (T R : K →L[ℂ] K)
    (χ ψ : Phys → ℝ)
    (hI : ∀ u : Lp K 2 volY, ⇑(I.value u) =ᵐ[volY] fun y => χ y • T (u y))
    (hO : ∀ u : Lp K 2 volY, ⇑(O.value u) =ᵐ[volY] fun y => ψ y • R (u y))
    (hRT : ∀ u, R (T u) = T u) (plateau : ∀ y, χ (y + h) ≠ 0 → ψ y = 1)
    (f : graph (embed E mY)) :
    O.full (graphShift E mY η sη cη off h (I.full (I.full f))) =
      graphShift E mY η sη cη off h (I.full (I.full f)) := by
  let G := supportedChart E inj mY
  let w := G.kinetic f
  let v₀ := I.value (I.value w)
  let z := cutShift _ (cutMul η sη cη) h v₀
  let q := graphShift E mY η sη cη off h (I.full (I.full f))
  have hv₀ : G.kinetic (I.full (I.full f)) = v₀ := by
    simp only [v₀, w, G, I.kinetic]
  have hq : G.kinetic q = z := by
    change G.kinetic (graphShift E mY η sη cη off h (I.full (I.full f))) = z
    rw [graphShift_kinetic E mY η sη cη off h inj, hv₀]
  have fixed : O.value z = z := by
    have tr := (measurePreserving_add_right volY h).quasiMeasurePreserving.tendsto_ae
    apply Lp.ext
    filter_upwards [hO z, cutShift_ae _ (cutMul η sη cη) h v₀,
      (hI (I.value w)).comp_tendsto tr, (hI w).comp_tendsto tr] with y eO eS e₁ e₂
    simp only [Function.comp_apply] at e₁ e₂
    change (O.value z) y = z y
    change z y = _ at eS
    change v₀ (y + h) = _ at e₁
    rw [eO, eS, e₁, e₂]
    simp only [map_smul, ContinuousLinearMap.map_smul_of_tower, hRT]
    by_cases hx : χ (y + h) = 0
    · simp [hx]
    · simp [plateau y hx]
  have hOq : G.kinetic (O.full q) = O.value (G.kinetic q) := O.kinetic q
  have e₁ : O.value (G.kinetic q) = O.value z := congrArg (fun p : Lp K 2 volY => O.value p) hq
  have e₂ : G.kinetic (O.full q) = G.kinetic q := hOq.trans (e₁.trans (fixed.trans hq.symm))
  exact G.spec_inj (G.embed_inj e₂)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

local notation "volY" => (volume : Measure Phys)

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [TopologicalSpace.SeparableSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {n : ℕ} {G : AngularChartDomain F Q H n}

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

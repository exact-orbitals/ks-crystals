import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleRead
import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleMoved
import ThermalCrystals.Ground.TwoHoleTailPhysicalYForm
import ThermalCrystals.Ground.TwoHoleTailPhysicalPadCutoff

/-! The actual graph commutator at the second shifted test reads the
four-corner density on the common flat neighborhood. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

private theorem shifted_dy_flat (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (k : Phys) (i : Fin 3) (u w : H) :
    ∀ᵐ z ∂μ, η z = 1 → fderiv ℝ η z = 0 →
      (cutShift _ (cutMul η sm cp) k u +
        scalarMul _ (cutDerivMul η sm cp i) (yShift k w)) z = u (z+k) := by
  filter_upwards [Lp.coeFn_add (cutShift _ (cutMul η sm cp) k u)
    (scalarMul _ (cutDerivMul η sm cp i) (yShift k w)), cutShift_ae _ (cutMul η sm cp) k u,
    scalarMul_ae _ (cutDerivMul η sm cp i) (yShift k w)] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅]
  simp

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

local notation "G₀" => (supportedChart E inj mY)
local notation "F₀" => (graph (embed E mY))

private theorem double_collar (η : Phys → ℝ) (h k : Phys) (T : K →L[ℂ] K)
    (ρ : Phys → ℝ) (a : ℝ) (f A : H) (u v : Fin 3 → H)
    (read : ∀ᵐ y ∂μ, A y = a^2 • (ρ y • T (ρ y • T (f y))))
    (flat : ∀ y, ρ y ≠ 0 → η y = 1 ∧ η (y+k) = 1 ∧ η (y+h) = 1 ∧ fderiv ℝ η (y+h) = 0)
    (obs : ∀ i, ∀ᵐ z ∂μ, η z = 1 → fderiv ℝ η z = 0 → v i z = u i (z+k)) (i : Fin 3) :
    ∀ᵐ y ∂μ, A y ≠ 0 → η y = 1 ∧ η (y+k) = 1 ∧ v i (y+h) = u i (y+h+k) := by
  have tr := (measurePreserving_add_right μ h).quasiMeasurePreserving.tendsto_ae
  filter_upwards [read, tr.eventually (obs i)] with y ha hd hn
  have nz : ρ y ≠ 0 := by
    intro hy
    apply hn
    rw [ha, hy, zero_smul, smul_zero]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := flat y nz
  exact ⟨h₁, h₂, hd h₃ h₄⟩

private theorem double_density_read (h k : Phys) (T : K →L[ℂ] K) (ρ : Phys → ℝ)
    (a c d : ℝ) (f A : H) (u : Fin 3 → H)
    (read : ∀ᵐ y ∂μ, A y = a^2 • (ρ y • T (ρ y • T (f y)))) :
    (c*d) • (∫ y, ∑ i, physicalMixedDirection y h k i • ⟪A y, u i (y+h+k)⟫_ℂ) =
      ∫ y, physicalDoubleDriftDensity T ρ a h k c d f u y := by
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [read] with y hy
  rw [hy] <;> rfl

private theorem double_drift_difference (η : Phys → ℝ) (h : Phys)
    (sh : ContDiff ℝ ∞ (fun y => η (y-h))) (ch : HasCompactSupport (fun y => η (y-h)))
    (test w shifted reverse : F₀) (p : H) (back : (G₀).kinetic reverse = p) :
    driftForm E inj mY η h sh ch test shifted - driftForm E inj mY η h sh ch reverse w =
      (∑ i, ⟪driftComm _ (cutMul _ sh ch) (-h) i ((G₀).kinetic test), (G₀).dy i shifted⟫_ℂ) -
      (∑ i, ⟪driftComm _ (cutMul _ sh ch) (-h) i p, (G₀).dy i w⟫_ℂ) := by
  let φ := fun q : H => ∑ i, ⟪driftComm _ (cutMul _ sh ch) (-h) i q, (G₀).dy i w⟫_ℂ
  have left := driftForm_apply_sum E inj mY η h sh ch test shifted
  have right := driftForm_apply_sum E inj mY η h sh ch reverse w
  exact congrArg₂ (fun x y : ℂ => x - y) left (right.trans (congrArg φ back))

/-- Specialize the test read to a² times the original squared mask.
The order of the shifts is fixed. In the full row this expression is
multiplied by minus the secondary charge. -/
theorem physical_double_graph_read (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η)
    (cp : HasCompactSupport η) (off : ∀ y ∉ Y, η y = 0) (h k : Phys)
    (ok : ∀ y ∉ Y, η (y-k) = 0)
    (T : K →L[ℂ] K) (ρ : Phys → ℝ) (a c d : ℝ) (f : H) (test w : F₀)
    (read : ∀ᵐ y ∂μ, (G₀).kinetic test y = a^2 • (ρ y • T (ρ y • T (f y))))
    (flat : ∀ y, ρ y ≠ 0 → η y = 1 ∧ η (y+k) = 1 ∧ η (y+h) = 1 ∧ fderiv ℝ η (y+h) = 0) :
    let S := graphShift E mY η sm cp off k
    let R := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let B := driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    (c*d) • (B test (S w) - B (R test) w) =
      ∫ y, physicalDoubleDriftDensity T ρ a h k c d f (fun i => (G₀).dy i w) y := by
  intro S R B
  let A := (G₀).kinetic test
  let u := fun i => (G₀).dy i w
  let v := fun i => (G₀).dy i (S w)
  have obs (i : Fin 3) : ∀ᵐ z ∂μ, η z = 1 → fderiv ℝ η z = 0 → v i z = u i (z+k) := by
    have dy := graphShift_dy E mY η sm cp off k inj w i
    filter_upwards [shifted_dy_flat η sm cp k i (u i) ((G₀).kinetic w)] with z hz h₁ h₂
    exact (congrArg (fun p : H => p z) dy).trans (hz h₁ h₂)
  have collar := double_collar η h k T ρ a f A u v read flat obs
  have eq := physical_double_drift_read η h k (cutMul η sm cp)
    (cutMul _ (contDiff_shift sm h) (hasCompactSupport_shift cp h))
    (cutMul _ (contDiff_shift sm k) (hasCompactSupport_shift cp k)) A u v collar
  have back := graphShift_kinetic E mY _ (contDiff_shift sm k)
    (hasCompactSupport_shift cp k) ok (-k) inj test
  have diff := double_drift_difference E inj mY η h (contDiff_shift sm h)
    (hasCompactSupport_shift cp h) test w (S w) (R test)
    (cutShift _ (cutMul _ (contDiff_shift sm k) (hasCompactSupport_shift cp k)) (-k) A) back
  exact (congrArg (fun z : ℂ => (c*d) • z) (diff.trans eq)).trans
    (double_density_read h k T ρ a c d f A u read)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

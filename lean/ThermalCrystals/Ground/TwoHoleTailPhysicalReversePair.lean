import ThermalCrystals.Ground.TwoHoleTailPhysicalPadCutoff
import ThermalCrystals.Ground.TwoHoleTailYShift

/-! Two reverse cut shifts are one admissible reverse shift, with a
product cutoff. Its support is controlled by the outermost multiplier. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem reverse_cut_comp (a b c : Phys → ℝ)
    (ma : MemLp (fun y => (a y : ℂ)) ⊤ μ) (mb : MemLp (fun y => (b y : ℂ)) ⊤ μ)
    (mc : MemLp (fun y => (c y : ℂ)) ⊤ μ) (h k : Phys)
    (prod : ∀ y, c y = a y * b (y + -h)) (u : Lp K 2 μ) :
    cutShift _ ma (-h) (cutShift _ mb (-k) u) = cutShift _ mc (-(h+k)) u := by
  have tr := (measurePreserving_add_right μ (-h)).quasiMeasurePreserving.tendsto_ae.eventually
    (cutShift_ae _ mb (-k) u)
  apply Lp.ext
  filter_upwards [cutShift_ae _ ma (-h) (cutShift _ mb (-k) u), tr,
    cutShift_ae _ mc (-(h+k)) u] with y h₁ h₂ h₃
  change cutShift _ mb (-k) u (y + -h) = (b (y + -h) : ℂ) • u (y + -h + -k) at h₂
  rw [h₁, h₂, h₃, prod, Complex.ofReal_mul, smul_smul, show y + -h + -k = y + -(h+k) by abel]

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

include inj in
/-- Compose the adjoints in the test order S′(T′a). No plateau
identity is required between the two shifts. -/
theorem physical_reverse_pair (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η)
    (cp : HasCompactSupport η) (h k : Phys)
    (oh : ∀ y ∉ Y, η (y-h) = 0) (ok : ∀ y ∉ Y, η (y-k) = 0) :
    let S := graphShift E mY _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let T := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    ∃ (ξ : Phys → ℝ) (s : ContDiff ℝ ∞ (fun y => ξ (y-(h+k))))
      (c : HasCompactSupport (fun y => ξ (y-(h+k)))) (o : ∀ y ∉ Y, ξ (y-(h+k)) = 0),
      ∀ f, S (T f) = graphShift E mY _ s c o (-(h+k)) f := by
  intro S T
  let ξ := fun y => η (y+k) * η y
  have smooth : ContDiff ℝ ∞ ξ := (sm.comp (contDiff_id.add contDiff_const)).mul sm
  have compact0 : HasCompactSupport (fun y => η (y+k)) := cp.comp_homeomorph (Homeomorph.addRight k)
  have compact : HasCompactSupport ξ := compact0.mul_right
  have prod (y : Phys) : ξ (y-(h+k)) = η (y-h) * η (y + -h - k) := by
    unfold ξ
    rw [show y-(h+k)+k = y-h by abel, show y-(h+k) = y + -h - k by abel]
  have off (y : Phys) (hy : y ∉ Y) : ξ (y-(h+k)) = 0 := by rw [prod, oh y hy, zero_mul]
  let s := contDiff_shift smooth (h+k)
  let c := hasCompactSupport_shift compact (h+k)
  refine ⟨ξ, s, c, off, ?_⟩
  intro f
  let G := supportedChart E inj mY
  apply (G.embed_inj.comp G.spec_inj)
  change G.kinetic (S (T f)) = G.kinetic (graphShift E mY _ s c off (-(h+k)) f)
  have hS := graphShift_kinetic E mY _ (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    oh (-h) inj (T f)
  have hT := graphShift_kinetic E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k)
    ok (-k) inj f
  refine hS.trans (?_ : _ = G.kinetic (graphShift E mY _ s c off (-(h+k)) f))
  refine Eq.trans ?_ (graphShift_kinetic E mY _ s c off (-(h+k)) inj f).symm
  let ma := cutMul _ (contDiff_shift sm h) (hasCompactSupport_shift cp h)
  let mb := cutMul _ (contDiff_shift sm k) (hasCompactSupport_shift cp k)
  let mc := cutMul _ s c
  exact (congrArg (cutShift _ ma (-h))
    hT).trans (reverse_cut_comp (fun y => η (y-h)) (fun y => η (y-k))
      (fun y => ξ (y-(h+k))) ma mb mc h k prod (G.kinetic f))

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

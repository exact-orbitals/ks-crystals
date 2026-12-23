module

public import ThermalCrystals.Ground.ConormalFamilyCut

/-! # Higher conormal regularity on a nested physical chart -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity
open TransverseDomain
local notation "μ" => (volume : Measure Phys)
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- A single interior chart and its scalar/spectator cutoffs. The fields give the geometry of the
equation, the held form, and the costs of the multipliers. -/
structure ConormalInteriorStep {n : ℕ} (G : AngularChartDomain F Q H n) where
  J : G.Mask
  vel : J.Velocity
  U : Set Phys
  O : Set Phys
  openU : IsOpen U
  convex : Convex ℝ U
  openO : IsOpen O
  R : ℝ
  r : ℝ
  b : ℝ
  hR : 0≤R
  hr : 0≤r
  gap : b<R
  padded : O⊆closedBall (0:Phys) b
  outer : closedBall (0:Phys) R⊆U
  inner : closedBall (0:Phys) r⊆O
  radius : ℝ
  bounded : ∀ x∈U, ‖x‖≤radius
  Z : ℝ
  ζ : ℝ
  κ : ℝ
  σ : ℝ
  C₁ : ℝ
  C₂ : ℝ
  hZ : 0≤Z
  hζ : 0≤ζ
  hκ : 0≤κ
  hσ : 0≤σ
  h₁ : 0≤C₁
  h₂ : 0≤C₂
  m : ℕ
  A : J.ChartForm O 0 m σ C₁ C₂
  F₀ : ConormalChartForm F U
  same : ∀ x∈O, F₀.val x=A.full x
  cost : ∀ i, ∃ c : ℝ, 0≤c ∧ ∀ f, ‖A.derivative i f‖≤c*‖G.embed f‖
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖)
  compact : HasCompactSupport (fun x : Phys => χ ‖x‖)
  outside : ∀ s>r, χ s=0
  diff : ∀ s>0, DifferentiableAt ℝ χ s

namespace ConormalInteriorStep
variable {n : ℕ} {G : AngularChartDomain F Q H n}

/-- The sum of the chart form and its transverse kinetic and gauge terms. -/
def fullForm (s : ConormalInteriorStep G) := s.F₀.addConstant s.openU (angularTransverseForm G.kinetic G.dy s.vel.derivative s.ζ s.κ)

/-- The weak tag equation on compact scalar tests and twice-masked form vectors. -/
def Row (s : ConormalInteriorStep G) (u : Lp F 2 μ) : Prop :=
  ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆s.U → ∀ f,
    tagFormRow G.kinetic s.Z s.fullForm.val u φ (s.J.full (s.J.full f))=0

/-- The input to the next localization, obtained by applying both cutoffs. -/
def crop (s : ConormalInteriorStep G) (u : Lp F 2 μ) : Lp F 2 μ :=
  observe s.J.full (fun x : Phys => s.χ ‖x‖) (s.smooth.continuous.memLp_top_of_hasCompactSupport s.compact volume) u

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
theorem crop_ae (s : ConormalInteriorStep G) (u : Lp F 2 μ) :
    ⇑(s.crop u) =ᵐ[μ] fun x => s.χ ‖x‖ • s.J.full (u x) := observe_ae _ _ _ _

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
theorem crop_off (s : ConormalInteriorStep G) (u : Lp F 2 μ) :
    ∀ᵐ x ∂μ, x∉closedBall (0:Phys) s.r → G.kinetic.compLp (s.crop u) x=0 := by
  filter_upwards [G.kinetic.coeFn_compLp (s.crop u),s.crop_ae u] with x hx hv off
  rw [hx,hv,s.outside _ (lt_of_not_ge fun h => off (mem_closedBall_zero_iff.mpr h)),zero_smul,map_zero]

/-- A single application constructs every word through the new degree, including
all derivatives of the cutoff on previously known columns. The only tested
equation is the original scalar row for the current, undifferentiated state. -/
theorem advance (s : ConormalInteriorStep G) (norming : ∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2)
    {N : ℕ} (C : ConormalGraphFamily G.kinetic N) (R₁ : ℝ)
    (support : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R₁ → observed G.kinetic (C.level []) x=0)
    (row : s.Row (C.level []).val.fst) :
    ∃ C' : ConormalGraphFamily G.kinetic (N+1), (C'.level []).val.fst=s.crop (C.level []).val.fst := by
  obtain ⟨C',hC⟩ := ConormalGraphFamily.relocalize G.kinetic s.J.full s.J.value s.J.kinetic C
    (fun x : Phys => s.χ ‖x‖) s.smooth s.compact (fun V w legal =>
      V.next_word_in_graph_with_support G norming s.J s.vel s.openU s.convex s.openO s.hR s.gap s.padded s.outer s.hr s.inner
        s.hZ s.hζ s.hκ s.hσ s.h₁ s.h₂ s.bounded s.A s.F₀ s.same s.cost s.χ s.smooth s.compact s.outside s.diff
        C.columns w legal.le (fun col _ => C.columns_weak col) R₁
        (C.observed_off (closedBall (0:Phys) R₁)ᶜ isClosed_closedBall.isOpen_compl support w legal.le) row)
  refine ⟨C',Lp.ext ?_⟩
  filter_upwards [hC,G.kinetic.coeFn_compLp (C'.level []).val.fst,G.kinetic.coeFn_compLp (C.level []).val.fst,
    s.crop_ae (C.level []).val.fst] with x hv ha hb hc
  apply (G.embed_inj.comp G.spec_inj : Function.Injective G.kinetic)
  change G.kinetic ((C'.level []).val.fst x)=G.kinetic (s.crop (C.level []).val.fst x)
  change G.kinetic.compLp (C'.level []).val.fst x=s.χ ‖x‖ • s.J.value (G.kinetic.compLp (C.level []).val.fst x) at hv
  rw [hc,G.kinetic.map_smul_of_tower,s.J.kinetic,←hb,←hv,ha]

end ConormalInteriorStep
end ThermalCrystals.Ground.ColumnRegularity

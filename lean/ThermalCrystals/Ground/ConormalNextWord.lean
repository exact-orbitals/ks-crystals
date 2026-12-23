module

public import ThermalCrystals.Ground.ConormalFirstSuccessor
public import ThermalCrystals.Ground.ConormalWordTransport

/-! # One higher-word graph gain from the original squared-test equation -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity.ConormalGenerator
local notation "μ" => (volume : Measure Phys)
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- Higher-word graph gain on an interior equation chart with independent finite outer support. -/
theorem next_word_in_graph_with_support (V : ConormalGenerator) {n m : ℕ} (G : AngularChartDomain F Q H n)
    (norming : ∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2) (J : G.Mask) (vel : J.Velocity)
    {U O : Set Phys} (openU : IsOpen U) (convex : Convex ℝ U) (openO : IsOpen O)
    {R r : ℝ} (hR : 0≤R) {b : ℝ} (gap : b<R) (padded : O⊆closedBall (0:Phys) b) (outer : closedBall (0:Phys) R⊆U) (hr : 0≤r) (inner : closedBall (0:Phys) r⊆O)
    {Z ζ κ σ C₁ C₂ : ℝ} (hZ : 0≤Z) (hζ : 0≤ζ) (hκ : 0≤κ) (hσ : 0≤σ) (h₁ : 0≤C₁) (h₂ : 0≤C₂)
    {R₀ : ℝ} (bounded : ∀ x∈U, ‖x‖≤R₀)
    (A : J.ChartForm O 0 m σ C₁ C₂) (F₀ : ConormalChartForm F U) (same : ∀ x∈O, F₀.val x=A.full x)
    (cost : ∀ i, ∃ c : ℝ, 0≤c ∧ ∀ f, ‖A.derivative i f‖≤c*‖G.embed f‖)
    (χ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => χ ‖x‖))
    (outside : ∀ s>r, χ s=0) (diff : ∀ s>0, DifferentiableAt ℝ χ s)
    {N : ℕ} (C : ConormalChartColumns G.kinetic N) (word : List ConormalGenerator) (legal : word.length≤N)
    (current : ∀ col : List ConormalGenerator, col.length=word.length →
      HasHilbertWeakGradient (fun x => G.kinetic (C.column col x)) (fun i => C.dx col i))
    (R₁ : ℝ) (support : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R₁ → G.kinetic.compLp (C.column word) x=0)
    (base : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → ∀ f,
      tagFormRow G.kinetic Z (F₀.addConstant openU (angularTransverseForm G.kinetic G.dy vel.derivative ζ κ)).val
        (C.column []) φ (J.full (J.full f))=0) :
    ∃ z : TransverseDomain.graph (G.kinetic.compLpL 2 μ),
      ⇑(G.kinetic.compLp z.val.fst) =ᵐ[μ] fun x => χ ‖x‖ • J.value (V.ofGradient (fun i => C.dx word i) x) := by
  let E := G.kinetic
  let F' := F₀.addConstant openU (angularTransverseForm E G.dy vel.derivative ζ κ)
  let D := fun f => f∈Set.range (J.full.comp J.full)
  let S := tagFormRow E Z F'.val (C.column [])
  let terms := fun φ f => ((conormalWordSources word).map (fun s => C.term F' Z s φ f)).sum
  have zero (w : List ConormalGenerator) (φ : Phys → ℝ) (f : F) :
      conormalTransportedSource (fun (_ : Phys → ℝ) (_ : F) => (0:ℂ)) w φ f=0 := by
    induction w generalizing φ with
    | nil => rfl
    | cons V l ih => exact (congrArg Neg.neg (ih (V.adjointTest φ))).trans neg_zero
  have full : TagFormEquation E U Z F'.val (C.column []) S := fun _ _ _ _ _ => rfl
  have inj : Function.Injective E := G.embed_inj.comp G.spec_inj
  have orig := C.original_word_equation inj openU bounded Z F' S full word legal
  have transport := C.word_source_transport openU convex openO hR bounded inj F' Z D V word legal current
  have weak := chartWeakGradient_congr_ae (current word rfl) (Filter.EventuallyEq.symm (E.coeFn_compLp (C.column word))) (fun _ => .rfl)
  apply V.conormal_in_graph_of_source_with_support G norming J vel openU convex openO hR gap padded outer hr inner hZ hζ hκ hσ h₁ h₂
    A F₀ same cost χ smooth compact outside diff (C.column word) (C.dx word) weak R₁ support terms transport
  intro φ hs hc hi a
  have eq : conormalTransportedSource S word φ (J.full (J.full a))=0 := by
    apply (conormalTransportedSource_local (T:=fun _ _ => 0) D _ word φ hs hc hi _ ⟨a,rfl⟩).trans (zero word φ _)
    intro ψ ss cp supp f hf
    obtain ⟨p,rfl⟩ := hf
    exact base ψ ss cp supp p
  exact (orig φ hs hc hi (J.full (J.full a))).trans (by change conormalTransportedSource S word φ _ + terms φ _ = _;rw [eq,zero_add])

end ThermalCrystals.Ground.ColumnRegularity.ConormalGenerator

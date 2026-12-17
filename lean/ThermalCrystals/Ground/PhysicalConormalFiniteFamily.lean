import ThermalCrystals.Ground.PhysicalConormalGroundSupport
import ThermalCrystals.Ground.GenericConormalNestedCharts

/-! # A finite conormal family from the original compactly supported angular column -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep
open TransverseDomain
variable {F Q K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
local notation "μ" => (volume : Measure Phys)
local notation "H" => Lp K 2 μ

private theorem indexed_family {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace Q]
    {G : AngularChartDomain F Q A 3} (s : ℕ → ConormalInteriorStep G) (nested : ∀ i j, i<j → (s i).Nested (s j))
    (norming : ∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2)
    (w : Lp F 2 μ) (row : ∀ i, (s i).Row w)
    (lift : ∃ v : graph (G.kinetic.compLpL 2 μ), v.val.fst=w ∧ ∃ R : ℝ, ∀ᵐ x ∂μ,
      x∉closedBall (0:Phys) R → observed G.kinetic v x=0) (k : ℕ) :
    ∃ A : ConormalGraphFamily G.kinetic k, (A.level []).val.fst=(List.range k).foldl (fun f i => (s i).crop f) w := by
  obtain ⟨v,eq,R,off⟩ := lift
  subst w
  let steps := (List.range k).map s
  have nest : steps.Pairwise Nested := List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun {i j} h => nested i j h))
  have tested (t : ConormalInteriorStep G) (ht : t∈steps) : t.Row v.val.fst := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact row i
  have h := advance_list norming steps nest (ConormalGraphFamily.single G.kinetic v) R off tested
  rw [show 0+steps.length=k by simp [steps]] at h
  simpa only [steps,Nat.zero_add,List.length_map,List.length_range,List.foldl_map,ConormalGraphFamily.single] using h

/-- The entire true finite word graph follows from the original scalar row on
nested physical masks. Its root is the successive actual crop of the same
ground column at every depth. -/
theorem finite_family_of_tag_column {G : AngularChartDomain F Q H 3}
    (s : ℕ → ConormalInteriorStep G) (nested : ∀ i j, i<j → (s i).Nested (s j))
    (norming : ∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2)
    (w : Lp F 2 μ) (D : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (G.kinetic.compLp w) (fun i => D i))
    {c : Phys} {χ : Phys → ℝ} (cp : HasCompactSupport χ) {u : Phys × Phys → K}
    (rep : ∀ᵐ x ∂μ, ⇑(G.kinetic (w x)) =ᵐ[μ] fun y => u (x,y))
    (vanish : ∀ x y, χ (x+c)=0 → u (x,y)=0) (rows : ∀ i, (s i).Row w) (k : ℕ) :
    ∃ A : ConormalGraphFamily G.kinetic k, (A.level []).val.fst=(List.range k).foldl (fun f i => (s i).crop f) w := by
  have : Fact ((2:ℝ≥0∞)≠⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : TopologicalSpace.SeparableSpace F := separable_of_embedding G.kinetic (G.embed_inj.comp G.spec_inj)
  have : TopologicalSpace.SeparableSpace Q := separable_of_embedding G.embed G.embed_inj
  exact indexed_family s nested norming w rows
    (graph_with_tag_support (F:=F) (f:=u) G.kinetic w D weak (c:=c) (χ:=χ) cp rep vanish) k

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

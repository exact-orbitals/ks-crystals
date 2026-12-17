import ThermalCrystals.Ground.GenericConormalInteriorStep

/-! # All finite conormal orders from a single primitive chart equation -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep
open TransverseDomain
local notation "μ" => (volume : Measure Phys)
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "X(" E ")" => TransverseDomain.graph (ContinuousLinearMap.compLpL 2 μ E)
variable {n : ℕ} {G : AngularChartDomain F Q H n}

/-- An outer scalar and spectator cutoff is on its plateau on the inner
tests, both for the kinetic pairing and for the varying frozen form. -/
structure Nested (outer inner : ConormalInteriorStep G) : Prop where
  scalar : ∀ x∈inner.U, outer.χ ‖x‖=1
  mask : ∀ h, outer.J.value (inner.J.value h)=inner.J.value h
  form : ∀ x∈inner.U, ∀ f h, inner.fullForm.val x (inner.J.full (inner.J.full f)) (outer.J.full h)=
    inner.fullForm.val x (inner.J.full (inner.J.full f)) h

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
/-- Replacing an arbitrary column by its outer cutoff preserves the narrower
primitive row. No derivative, or equation on the outer cutoff column, is assumed. -/
theorem row_crop {s t : ConormalInteriorStep G} (plateau : s.Nested t) (u : Lp F 2 μ) (row : t.Row u) :
    t.Row (s.crop u) := by
  intro φ hs hc hi f
  refine Eq.trans ?_ (row φ hs hc hi f)
  unfold tagFormRow
  apply congrArg₂ (·+·)
  · apply integral_congr_ae
    filter_upwards [s.crop_ae u] with x hx
    by_cases mem : x∈t.U
    · rw [hx,plateau.scalar x mem,one_smul,s.J.kinetic,t.J.kinetic]
      rw [←ContinuousLinearMap.adjoint_inner_left,s.J.selfAdjoint,plateau.mask]
    · have fz := image_eq_zero_of_notMem_tsupport (fun hit => mem (hi hit))
      have dz := image_eq_zero_of_notMem_tsupport (fun hit => mem (hi (AdjointCoulomb.tsupport_laplacian_subset hs hit)))
      simp only [tagCoulombTest,fz,dz,mul_zero,sub_zero,zero_smul]
  · apply integral_congr_ae
    filter_upwards [s.crop_ae u] with x hx
    by_cases mem : x∈t.U
    · rw [hx,plateau.scalar x mem,one_smul,plateau.form x mem]
    · simp only [image_eq_zero_of_notMem_tsupport (fun hit => mem (hi hit)),zero_smul]

/-- Induction along actual nested interior charts. Its output contains the original
cut column, every word through the new degree, and all three Cartesian gradients
of each word. Successive input rows are deduced from the undifferentiated input. -/
theorem advance_list (norming : ∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2)
    (steps : List (ConormalInteriorStep G)) (nested : steps.Pairwise Nested)
    {N : ℕ} (C : ConormalGraphFamily G.kinetic N) (R : ℝ)
    (support : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R → observed G.kinetic (C.level []) x=0)
    (rows : ∀ s∈steps, s.Row (C.level []).val.fst) :
    ∃ C' : ConormalGraphFamily G.kinetic (N+steps.length),
      (C'.level []).val.fst=steps.foldl (fun u s => s.crop u) (C.level []).val.fst := by
  induction steps generalizing N R with
  | nil => exact ⟨C,rfl⟩
  | cons s steps ih =>
    have chain := List.pairwise_cons.mp nested
    obtain ⟨P,hp⟩ := s.advance norming C R support (rows s (.head _))
    have next (t : ConormalInteriorStep G) (ht : t∈steps) : t.Row (P.level []).val.fst :=
      hp ▸ row_crop (chain.1 t ht) _ (rows t (.tail _ ht))
    have sp : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) s.r → observed G.kinetic (P.level []) x=0 := by
      unfold observed
      rw [hp]
      exact s.crop_off _
    obtain ⟨B,hb⟩ := ih chain.2 P s.r sp next
    rw [hp] at hb
    have idx : (N+1)+steps.length=N+(s::steps).length := by simp;omega
    have whole : ∃ B : ConormalGraphFamily G.kinetic ((N+1)+steps.length),
        (B.level []).val.fst=steps.foldl (fun u s => s.crop u) (s.crop (C.level []).val.fst) := ⟨B,hb⟩
    rw [idx] at whole
    exact whole


end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

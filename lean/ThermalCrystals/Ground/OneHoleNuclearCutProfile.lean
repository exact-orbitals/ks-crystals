import ThermalCrystals.Ground.OneHoleNuclearOriginalProbe
import ThermalCrystals.SharedTaggedHessianShellKinematics

/-! # Uniform jets of the actual translated nuclear cutoff

Uniqueness of line derivatives identifies the periodic jet used by
the probe with the compact physical jet. The count profile stays flat
on the entire support, including the boundary of the closed ball.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary TaggedHessian PhysicalSpectator RadialCountGate Transport

variable {r₀ : ℝ}

private theorem same_derivatives {S : Lattice} (P Q : WardPilot.Profile S)
    (hv : P.val = Q.val) : P.d = Q.d ∧ P.dd = Q.dd := by
  have hd : P.d = Q.d := by
    funext j
    ext x
    let w := toCell (toCoord S ((0:ℝ) • EuclideanSpace.single j 1))
    have h := P.deriv j (x-w) 0
    rw [hv] at h
    have e := h.unique (Q.deriv j (x-w) 0)
    change P.d j (w+(x-w)) = Q.d j (w+(x-w)) at e
    rwa [show w+(x-w) = x by abel] at e
  refine ⟨hd, ?_⟩
  funext j
  ext x
  let w := toCell (toCoord S ((0:ℝ) • EuclideanSpace.single j 1))
  have h := P.deriv₂ j (x-w) 0
  rw [hd] at h
  have e := h.unique (Q.deriv₂ j (x-w) 0)
  change P.dd j (w+(x-w)) = Q.dd j (w+(x-w)) at e
  rwa [show w+(x-w) = x by abel] at e

private theorem chart_jet_bound (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (y x : Phys) (j : Fin 3),
      |axisDeriv (fun t => s3aChartBump hr₀ (t-y)) j x| ≤ B ∧
      |axisDeriv (axisDeriv (fun t => s3aChartBump hr₀ (t-y)) j) j x| ≤ B := by
  let f : Phys → ℝ := s3aChartBump hr₀
  have sm : ContDiff ℝ ∞ f := (s3aChartBump hr₀).contDiff
  have cs : HasCompactSupport f := (s3aChartBump hr₀).hasCompactSupport
  have bnd (g : Phys → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      ∃ C, ∀ x, |g x| ≤ C := by
    obtain ⟨C,hC⟩ := hg.continuous.norm.bounded_above_of_compact_support hc.norm
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  choose C₁ hC₁ using fun j => bnd (axisDeriv f j) (axisDeriv_smooth sm j) (axisDeriv_compact cs j)
  choose C₂ hC₂ using fun j => bnd (axisDeriv (axisDeriv f j) j)
    (axisDeriv_smooth (axisDeriv_smooth sm j) j) (axisDeriv_compact (axisDeriv_compact cs j) j)
  refine ⟨1 + ∑ j, (|C₁ j| + |C₂ j|), ?_, ?_⟩
  · have : 0 ≤ ∑ j : Fin 3, (|C₁ j| + |C₂ j|) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  intro y x j
  have one : |C₁ j| + |C₂ j| ≤ ∑ j, (|C₁ j| + |C₂ j|) :=
    Finset.single_le_sum (f := fun j => |C₁ j| + |C₂ j|) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [axisDeriv_translate, axisDeriv_translate]
  constructor
  · calc _ ≤ C₁ j := hC₁ j (x-y)
      _ ≤ |C₁ j| := le_abs_self _
      _ ≤ _ := by linarith [abs_nonneg (C₂ j)]
  · calc _ ≤ C₂ j := hC₂ j (x-y)
      _ ≤ |C₂ j| := le_abs_self _
      _ ≤ _ := by linarith [abs_nonneg (C₁ j)]

/-- One jet bound for all cells, shell radii and observation nuclei. -/
theorem oneHoleNuclear_cut_profile (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (S : Lattice) (y : Phys) (fit : ChartFits S (2*r₀))
      {b : ℝ} (hb : 0 < b), 2*r₀ < b → 2*b < greenInjectivityRadius S →
      let χ := physicalCountProfile S y hb
      let θ := oneHoleNuclear_original_profile S hr₀ y fit
      (∀ j x, (χ.d j x = 0 ∧ χ.dd j x = 0) ∨ (θ.val x = 0 ∧ θ.d j x = 0)) ∧
      (∀ j x, |θ.d j x| ≤ B ∧ |θ.dd j x| ≤ B) ∧
      (∀ j x, x ∉ radialCoreBall S y (2*r₀) → θ.d j x = 0 ∧ θ.dd j x = 0) := by
  obtain ⟨B,hB,bd⟩ := chart_jet_bound hr₀
  refine ⟨B,hB,?_⟩
  intro S y fit b hb wide big χ θ
  let U := greenProjection S '' closedBall y (2*r₀)
  let φ (z : Phys) := s3aChartBump hr₀ (z-y)
  have hs : ContDiff ℝ ∞ φ := (s3aChartBump hr₀).contDiff.comp (contDiff_id.sub contDiff_const)
  have ht : tsupport φ ⊆ closedBall y (2*r₀) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have hit : z-y ∈ Function.support (s3aChartBump hr₀ : Phys → ℝ) := hz
    have hsub : tsupport (s3aChartBump hr₀ : Phys → ℝ) ⊆ closedBall (0:Phys) (2*r₀) :=
      (s3aChartBump hr₀).tsupport_eq.subset
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hsub (subset_tsupport _ hit)
  have hc : HasCompactSupport φ := (isCompact_closedBall y (2*r₀)).of_isClosed_subset
    (isClosed_tsupport _) ht
  let Q := compactPhysicalProfile S hs hc
  have chart (x : Cell) (j : Fin 3) := compactProfile_chart S hs hc (chartPoint S y)
    (D := closedBall y (2*r₀)) (fun p hp => chartPoint_cellPoint S y (2*r₀) fit p
      (mem_closedBall_iff_norm.mp hp)) ht x j
  have eq : θ.val = Q.val := by
    ext x
    change θ.val x = (compactPhysicalProfile S hs hc).val x
    rw [(chart x 0).1]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx] <;> rfl
    · rw [indicator_of_notMem hx]; exact s3aNuclearCutoff_eq_zero_of_notMem S hr₀ y hx
  obtain ⟨hd, hdd⟩ := same_derivatives θ Q eq
  have off (j : Fin 3) (x : Cell) (hx : x ∉ U) : θ.d j x = 0 ∧ θ.dd j x = 0 := by
    rw [hd, hdd]
    unfold Q
    rw [(chart x j).2.1, (chart x j).2.2, indicator_of_notMem hx, indicator_of_notMem hx]
    exact ⟨rfl,rfl⟩
  refine ⟨?_, ?_, off⟩
  · intro j x
    by_cases hx : x ∈ U
    · left
      obtain ⟨p,hp,rfl⟩ := hx
      obtain ⟨_, L, _, inv, _⟩ := BlobBudget.windowGate_lift S y (by linarith : 0 ≤ 2*b) big
      have hh : p ∈ closedBall y (2*b) := closedBall_subset_closedBall (by linarith) hp
      have hit : greenProjection S p ∈ greenProjection S '' closedBall y (2*b) := mem_image_of_mem _ hh
      obtain ⟨_,h1,h2⟩ := countProfile_chart S y hb L inv (greenProjection S p) j
      rw [h1,h2,indicator_of_mem hit,indicator_of_mem hit,inv p hh]
      exact ballCount_flat y hb (closedBall_subset_ball wide hp) j
    · exact Or.inr ⟨s3aNuclearCutoff_eq_zero_of_notMem S hr₀ y hx,(off j x hx).1⟩
  · intro j x
    by_cases hx : x ∈ U
    · rw [hd,hdd]
      unfold Q
      rw [(chart x j).2.1, (chart x j).2.2, indicator_of_mem hx, indicator_of_mem hx]
      exact bd y _ j
    · rw [(off j x hx).1, (off j x hx).2, abs_zero]
      exact ⟨by linarith, by linarith⟩

end ThermalCrystals.Ground

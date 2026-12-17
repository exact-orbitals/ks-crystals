import ThermalCrystals.Ground.RadialPrimitiveProjectionReconstruction

/-! # Local mean and dipole cusps from qualitative regularity on the physical ball -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ThermalCrystals.Ground

/-- C¹ regularity gives a uniform value bound and a uniform centred Lipschitz
bound on any closed, strictly interior ball. -/
theorem radialPrimitive_local_C1_bounds {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r R : ℝ} (hr : 0 ≤ r) (inside : r < R) {U : Phys → H} (reg : ContDiffOn ℝ 1 U (ball 0 R)) :
    ∃ B ≥ (0:ℝ), ∃ L ≥ (0:ℝ), ∀ x ∈ closedBall (0:Phys) r,
      ‖U x‖ ≤ B ∧ ‖U x-U 0‖ ≤ L*‖x‖ := by
  let T := closedBall (0:Phys) r
  have inc : T ⊆ ball 0 R := closedBall_subset_ball inside
  have smooth (x) (hx : x ∈ T) := reg.contDiffAt (isOpen_ball.mem_nhds (inc hx))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Phys) r).exists_bound_of_continuousOn (reg.continuousOn.mono inc)
  have hcont : ContinuousOn (fderiv ℝ U) T :=
    fun x hx => ((smooth x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:Phys) r).exists_bound_of_continuousOn hcont
  have zo := mem_closedBall_self (x := (0:Phys)) hr
  refine ⟨B,(norm_nonneg _).trans (hB 0 zo),L,(norm_nonneg _).trans (hL 0 zo),?_⟩
  intro x hx
  have diff : ∀ z ∈ T, DifferentiableAt ℝ U z := fun z hz => (smooth z hz).differentiableAt (by norm_num)
  exact ⟨hB x hx, by simpa using (convex_closedBall (0:Phys) r).norm_image_sub_le_of_norm_fderiv_le diff hL zo hx⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Both local physical cusp estimates with no separately supplied bound on the gauged
coefficients, their derivatives, or their weighted fluxes. The Lipschitz constant of the
gauged column and the source's finite maximum are obtained on a strictly interior ball. -/
theorem physical_local_mean_dipole_cusps {R r ζ K : ℝ} (hr : 0 < r) (interior : r < R) (small : r ≤ 1)
    (hζ : 0 ≤ ζ) (hK : 0 ≤ K) (ψ q : Phys → H) {du ddu : ℝ → H} {dp ddp : Fin 3 → ℝ → H}
    (mean : ProjectedCoulombODE 0 ζ R (angCoeff ⟨0,0⟩ ψ) du ddu (angCoeff ⟨0,0⟩ q))
    (dips : ∀ i, ProjectedCoulombODE 1 ζ R (angCoeff ⟨1,i⟩ ψ) (dp i) (ddp i) (angCoeff ⟨1,i⟩ q))
    (reg : ContDiffOn ℝ 1 (fun x => Real.exp (ζ*‖x‖) • ψ x) (ball 0 R))
    (source : ContinuousOn q (ball 0 R)) (modulus : ∀ x ∈ ball 0 R, ‖q x-q 0‖ ≤ K*Real.sqrt ‖x‖) :
    let β (i : Fin 3) := deriv (angCoeff ⟨1,i⟩ (fun x => Real.exp (ζ*‖x‖) • ψ x)) 0
    ∃ C₀ ≥ (0:ℝ), ∃ C₁ ≥ (0:ℝ), ∀ y ∈ ball (0:Phys) r,
      ‖partialWave 0 ψ y-(1-ζ*‖y‖) • ψ 0‖ ≤ C₀*‖y‖^2 ∧
      ‖partialWave 1 ψ y-(1-(ζ/2)*‖y‖) • reconstructedDipole β y‖ ≤ C₁*‖y‖^(5/2:ℝ) := by
  intro β
  let U := fun x => Real.exp (ζ*‖x‖) • ψ x
  obtain ⟨B,hB,L,hL,cap⟩ := radialPrimitive_local_C1_bounds hr.le interior reg
  have inc : closedBall (0:Phys) r ⊆ ball 0 R := closedBall_subset_ball interior
  have sub := (ball_subset_closedBall (x := (0:Phys)) (ε := r)).trans inc
  obtain ⟨Q,hq⟩ := (isCompact_closedBall (0:Phys) r).exists_bound_of_continuousOn (source.mono inc)
  have hQ : 0 ≤ Q := (norm_nonneg _).trans (hq 0 (mem_closedBall_self hr.le))
  have shrink {d : ℕ} {p a b f : ℝ → H} (h : ProjectedCoulombODE d ζ R p a b f) : ProjectedCoulombODE d ζ r p a b f :=
    ⟨fun s hs => h.first s ⟨hs.1,hs.2.trans interior⟩,fun s hs => h.second s ⟨hs.1,hs.2.trans interior⟩,
      fun s hs => h.equation s ⟨hs.1,hs.2.trans interior⟩⟩
  let A₀ := sphericalCoefficientBound ⟨0,0⟩
  let A (i : Fin 3) := sphericalCoefficientBound ⟨1,i⟩
  let C₀ := |Yk ⟨0,0⟩ 0| * ((2*(A₀*Q)+ζ^2*(A₀*B))*Real.exp ((2*ζ)*r) + ζ^2*‖angCoeff ⟨0,0⟩ ψ 0‖)
  let C₁ := ∑ i : Fin 3, |Classical.choose (exists_bound_Yk ⟨1,i⟩)| *
    ((2*(A i*K)+(ζ^2/4)*(A i*L))*Real.exp (ζ*r)+(ζ/2)^2*‖β i‖)
  have pos0 : 0 ≤ A₀ := sphericalCoefficientBound_nonneg _
  have pos1 (i : Fin 3) : 0 ≤ A i := sphericalCoefficientBound_nonneg _
  refine ⟨C₀,by dsimp only [C₀]; positivity,C₁,Finset.sum_nonneg (fun i _ => by have hi := pos1 i; positivity),?_⟩
  intro y hy
  refine ⟨physical_partialWave_mean_cusp hr hζ hQ hB ψ q (shrink mean) (reg.mono sub)
    (fun x hx => hq x (ball_subset_closedBall hx)) (fun x hx => (cap x (ball_subset_closedBall hx)).1) hy,
    physical_partialWave_dipole_cusp hr small hζ hK hL ψ q (fun i => shrink (dips i)) (reg.mono sub)
      (source.mono sub) (fun x hx => modulus x (sub hx)) (fun x hx => ?_) hy⟩
  simpa using (cap x (ball_subset_closedBall hx)).2

end ThermalCrystals.Ground

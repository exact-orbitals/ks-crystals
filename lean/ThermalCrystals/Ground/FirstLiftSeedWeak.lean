import ThermalCrystals.Ground.FirstLiftSeedLetter

/-! # Weak receiver differentiation of the actual lower form row -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity
open private firstLift_flux_slices from ThermalCrystals.Ground.FirstLiftFluxRows
attribute [local instance] InnerProductSpace.complexToReal

variable {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {d : ℕ} {r ε κ A : ℝ} {V : List (Fin 3) → PartialWaveSpace d × Phys → H}

private theorem firstLift_seed_test (I : F →L[ℝ] H)
    {f : Phys → F} {u : Phys → H} (mf : MemLp f 2 (volume.restrict (ball 0 r)))
    (eq : (fun y => I (f y)) =ᵐ[volume.restrict (ball 0 r)] u)
    (ψ : Phys → ℝ) (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ ball 0 r) :
    I (∫ y, ψ y • f y) = ∫ y, ψ y • u y := by
  rw [← I.integral_comp_comm (DyadicAssembly.integrable_test_smul measurableSet_ball mf hc hk hs)]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp eq] with y e
  rw [map_smul]
  by_cases hy : y ∈ tsupport ψ
  · exact congrArg (ψ y • ·) (e (hs hy))
  · rw [image_eq_zero_of_notMem_tsupport hy,zero_smul,zero_smul]

private theorem firstLift_seed_slices (I : F →L[ℝ] H)
    {f : PartialWaveSpace d × Phys → F} {u : PartialWaveSpace d × Phys → H}
    (mf : MemLp f 2 (volume.restrict (ball 0 r)))
    (eq : (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 r)] u) :
    ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)).restrict (ball 0 r),
      MemLp (fun y => f (x,y)) 2 (volume.restrict (ball 0 r)) ∧
      (fun y => I (f (x,y))) =ᵐ[volume.restrict (ball 0 r)] fun y => u (x,y) := by
  let B := ball (0 : PartialWaveSpace d) r ×ˢ ball (0 : Phys) r
  have sub : B ⊆ ball 0 r := by
    intro z hz
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt_iff.mpr ⟨mem_ball_zero_iff.mp hz.1,mem_ball_zero_iff.mp hz.2⟩
  have μ := Measure.restrict_mono_set volume sub
  have h : (fun z => I (f z)) =ᵐ[volume.restrict B] u := ae_mono μ eq
  dsimp only [B] at h
  rw [Measure.volume_eq_prod (PartialWaveSpace d) Phys,← Measure.prod_restrict] at h
  exact (firstLift_flux_slices (mf.mono_measure μ)).and (Measure.ae_ae_of_ae_prod h)

/-- Apply the injective evaluation only after integrating the preimages.
The form derivative is the preimage chosen for the successor of the same
word. This includes the derivative of the empty form row. -/
theorem FirstLiftOrdered.seed_weak (src : FirstLiftOrdered d r r ε κ A V)
    (I : F →L[ℝ] H) (inj : Function.Injective I)
    (w : List (Fin 3)) (hw : w.length < 2) (k : Fin 3)
    {f g : PartialWaveSpace d × Phys → F}
    (mf : MemLp f 2 (volume.restrict (ball 0 (r/2))))
    (mg : MemLp g 2 (volume.restrict (ball 0 (r/2))))
    (ef : (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 (r/2))] V w)
    (eg : (fun z => I (g z)) =ᵐ[volume.restrict (ball 0 (r/2))] V (k::w)) :
    ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)).restrict (ball 0 (r/2)),
      ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball 0 (r/2) →
        (∫ y, fderiv ℝ ψ y (EuclideanSpace.single k 1) • f (x,y)) =
          -∫ y, ψ y • g (x,y) := by
  filter_upwards [firstLift_seed_slices I mf ef,firstLift_seed_slices I mg eg,
    (src w hw k).1] with x a b law
  intro ψ hd hc hs
  let e := EuclideanSpace.single k (1:ℝ)
  let D (y : Phys) := fderiv ℝ ψ y e
  have d : Continuous D :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hd.continuous_fderiv (by simp))
  have wide : tsupport ψ ⊆ ball 0 r := by
    intro y hy
    have m := mem_ball_zero_iff.mp (hs hy)
    exact mem_ball_zero_iff.mpr (by linarith [norm_nonneg y])
  change (∫ y, D y • f (x,y)) = -∫ y, ψ y • g (x,y)
  apply inj
  rw [map_neg,firstLift_seed_test I a.1 a.2 D d (hc.fderiv_apply ℝ e)
    ((tsupport_fderiv_apply_subset ℝ e).trans hs),firstLift_seed_test I b.1 b.2 ψ hd.continuous hc hs]
  exact law ψ hd hc wide

end ThermalCrystals.Ground

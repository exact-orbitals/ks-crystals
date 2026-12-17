import ThermalCrystals.Ground.FirstLiftSeedWeak
import ThermalCrystals.Ground.TwoHoleLogShellTrace

/-! # Weak form differences with the receiver as outer variable -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity
open private firstLift_seed_slices from ThermalCrystals.Ground.FirstLiftSeedWeak
open private firstLift_weak_axes from ThermalCrystals.Ground.FirstLiftCutColumn
open private mixedWeakY_swap from ThermalCrystals.Ground.TwoHoleLogShellTrace
attribute [local instance] InnerProductSpace.complexToReal

variable {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {d n : ℕ} {r ε κ A : ℝ} {V : List (Fin 3) → PartialWaveSpace d × Phys → H}

private theorem firstLift_seed_cut_mem
    (φ : Cutoff n) («ω» : Cutoff 3) (hφ : tsupport φ ⊆ ball 0 r) (hω : tsupport «ω» ⊆ ball 0 r)
    {f : Space n × Phys → F} (mf : MemLp f 2 (volume.restrict (ball 0 r))) :
    MemLp (firstLiftCutRow φ «ω» f) 2 volume := by
  have sub : ball (0 : Space n) r ×ˢ ball (0 : Phys) r ⊆ ball 0 r := by
    intro z hz
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt_iff.mpr ⟨mem_ball_zero_iff.mp hz.1,mem_ball_zero_iff.mp hz.2⟩
  exact (firstLift_cut_row_mass φ «ω» hφ hω
    (mf.mono_measure (Measure.restrict_mono_set _ sub)) (le_refl _)).1

private theorem firstLift_seed_test_axis (src : FirstLiftOrdered d r r ε κ A V)
    (I : F →L[ℝ] H) (inj : Function.Injective I)
    (w : List (Fin 3)) (hw : w.length < 2) (k : Fin 3)
    {f g : PartialWaveSpace d × Phys → F}
    (mf : MemLp f 2 (volume.restrict (ball 0 (r/2))))
    (mg : MemLp g 2 (volume.restrict (ball 0 (r/2))))
    (ef : (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 (r/2))] V w)
    (eg : (fun z => I (g z)) =ᵐ[volume.restrict (ball 0 (r/2))] V (k::w))
    (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 (r/2)) (hω : tsupport «ω» ⊆ ball 0 (r/2)) :
    ∀ᵐ x ∂volume, ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, fderiv ℝ ψ y (EuclideanSpace.single k 1) • firstLiftCutRow φ «ω» f (x,y)) =
        -∫ y, ψ y • (firstLiftCutRow φ (cutDeriv k «ω») f (x,y) + firstLiftCutRow φ «ω» g (x,y)) := by
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (firstLift_seed_slices I mf ef),
    (ae_restrict_iff' measurableSet_ball).mp (firstLift_seed_slices I mg eg),
    (ae_restrict_iff' measurableSet_ball).mp (src.seed_weak I inj w hw k mf mg ef eg)]
    with x a b step
  intro ψ hd hc
  by_cases hx : x ∈ ball (0 : PartialWaveSpace d) (r/2)
  · have h := firstLift_cut_partial k «ω» hω (a hx).1 (b hx).1 (step hx) ψ hd hc
    have left (a b : ℝ) (v : F) : a • (b • (φ x • v)) = φ x • (a • (b • v)) := by
      rw [smul_comm b (φ x),smul_comm a (φ x)]
    have right (a b c : ℝ) (u v : F) :
        a • (b • (φ x • u) + c • (φ x • v)) = φ x • (a • (b • u + c • v)) := by
      rw [smul_comm b (φ x),smul_comm c (φ x),← smul_add,smul_comm a (φ x)]
    simp only [firstLiftCutRow,left,right,integral_smul]
    rw [h,smul_neg]
  · simp only [firstLiftCutRow,image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h)),
      zero_smul,smul_zero,add_zero,integral_zero,neg_zero]

private theorem firstLift_seed_outer {u : Space n × Phys → F} {v : Fin 3 → Space n × Phys → F}
    (mu : MemLp u 2 volume) (mv : ∀ j, MemLp (v j) 2 volume)
    (h : ∀ k, ∀ᵐ x ∂volume, ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, fderiv ℝ ψ y (EuclideanSpace.single k 1) • u (x,y)) = -∫ y, ψ y • v k (x,y)) :
    let R := fun f : Space n × Phys → F => jetColumn (mixedSlice (fun z : Phys × Space n => f z.swap))
    HasHilbertWeakGradientN (R u) (fun i => R (v i)) := by
  intro R
  have slices {a : Space n × Phys → F} (m : MemLp a 2 volume) :
      ∀ᵐ x ∂volume, MemLp (fun y => a (x,y)) 2 volume :=
    ae_memLp_mixedSlice m
  have wy : HasMixedWeakGradientY u v := by
    refine mixedWeakGradientY_of_slices_holds (mu.locallyIntegrable (by norm_num))
      (fun i => (mv i).locallyIntegrable (by norm_num)) ?_
    filter_upwards [slices mu,ae_all_iff.mpr (fun i => slices (mv i)),ae_all_iff.mpr h]
      with x a b c
    exact firstLift_weak_axes (g := fun i y => v i (x,y)) a b c
  have swap : MeasurePreserving Prod.swap
      ((volume : Measure Phys).prod (volume : Measure (Space n)))
      ((volume : Measure (Space n)).prod (volume : Measure Phys)) := Measure.measurePreserving_swap
  have u' : MemLp (fun z : Phys × Space n => u z.swap) 2 volume := mu.comp_measurePreserving swap
  have v' (i) : MemLp (fun z : Phys × Space n => v i z.swap) 2 volume :=
    (mv i).comp_measurePreserving swap
  exact weakGradient_congr_ae ((mixedWeakY_swap wy).hasHilbertWeakGradientN_mixedSlice u' v')
    (jetColumn_ae (memLp_mixedSlice u')).symm
    (fun i => (jetColumn_ae (memLp_mixedSlice (v' i))).symm)

/-- The actual localized lower form row is weakly differentiable in
the receiver as an L² column in X. Every receiver difference is bounded
by that derivative. Neither the field nor the spectator mask is shifted. -/
theorem FirstLiftOrdered.seed_form_difference (src : FirstLiftOrdered d r r ε κ A V)
    (I : F →L[ℝ] H) (inj : Function.Injective I)
    (w : List (Fin 3)) (hw : w.length < 2)
    (f : PartialWaveSpace d × Phys → F) (g : Fin 3 → PartialWaveSpace d × Phys → F)
    (mf : MemLp f 2 (volume.restrict (ball 0 (r/2))))
    (mg : ∀ i, MemLp (g i) 2 (volume.restrict (ball 0 (r/2))))
    (ef : (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 (r/2))] V w)
    (eg : ∀ i, (fun z => I (g i z)) =ᵐ[volume.restrict (ball 0 (r/2))] V (i::w))
    (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 (r/2)) (hω : tsupport «ω» ⊆ ball 0 (r/2)) :
    let U := firstLiftCutRow φ «ω» f
    let G := fun i z => firstLiftCutRow φ (cutDeriv i «ω») f z + firstLiftCutRow φ «ω» (g i) z
    let R := fun a : PartialWaveSpace d × Phys → F =>
      jetColumn (mixedSlice (fun z : Phys × PartialWaveSpace d => a z.swap))
    MemLp U 2 volume ∧ (∀ i, MemLp (G i) 2 volume) ∧
    HasHilbertWeakGradientN (R U) (fun i => R (G i)) ∧
    ∀ i h, ‖difference (EuclideanSpace.single i 1) h (R U)‖ ≤ ‖R (G i)‖ := by
  intro U G R
  have mu := firstLift_seed_cut_mem φ «ω» hφ hω mf
  have mv (i) : MemLp (G i) 2 volume :=
    (firstLift_seed_cut_mem φ (cutDeriv i «ω») hφ ((firstLift_cut_support «ω» i).trans hω) mf).add
      (firstLift_seed_cut_mem φ «ω» hφ hω (mg i))
  have weak := firstLift_seed_outer (u := U) (v := G) mu mv (fun k =>
    firstLift_seed_test_axis src I inj w hw k mf (mg k) ef (eg k) φ «ω» hφ hω)
  exact ⟨mu,mv,weak,difference_norm_le (R U) (fun i => R (G i)) weak⟩

end ThermalCrystals.Ground

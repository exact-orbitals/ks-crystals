import ThermalCrystals.Ground.FirstLiftSeedGraph
import ThermalCrystals.Ground.FirstLiftFluxRows

/-! # The first graph row and the precise second receiver seed condition -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open LiftRegularity
open private firstLift_column_gradient firstLift_column_read
  from ThermalCrystals.Ground.FirstLiftCutColumn
attribute [local instance] InnerProductSpace.complexToReal

variable {H F E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ} {r ε κ A : ℝ} {V : List (Fin 3) → PartialWaveSpace d × Phys → H}

private theorem firstLift_seed_cut (I : F →L[ℝ] H)
    (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 (r/2)) (hω : tsupport «ω» ⊆ ball 0 (r/2))
    {f : PartialWaveSpace d × Phys → F} {u : PartialWaveSpace d × Phys → H}
    (mf : MemLp f 2 (volume.restrict (ball 0 (r/2))))
    (read : (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 (r/2))] u)
    (mu : MemLp (firstLiftCutRow φ «ω» u) 2 volume) :
    ∀ᵐ x ∂volume, I.compLpL 2 volume (firstLiftFluxRow φ «ω» f x) = firstLiftFluxRow φ «ω» u x := by
  let B := ball (0 : PartialWaveSpace d) (r/2) ×ˢ ball (0 : Phys) (r/2)
  have sub : B ⊆ ball 0 (r/2) := by
    intro z hz
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt_iff.mpr ⟨mem_ball_zero_iff.mp hz.1,mem_ball_zero_iff.mp hz.2⟩
  have loc : MemLp f 2 (volume.restrict B) := mf.mono_measure (Measure.restrict_mono_set _ sub)
  have mq := (firstLift_cut_row_mass φ «ω» hφ hω loc (le_refl _)).1
  have eq : ∀ᵐ z ∂volume, I (firstLiftCutRow φ «ω» f z) = firstLiftCutRow φ «ω» u z := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp read] with z hz
    simp only [firstLiftCutRow,map_smul]
    by_cases hx : z.1 ∈ tsupport φ
    · by_cases hy : z.2 ∈ tsupport «ω»
      · exact congrArg (fun p => «ω» z.2 • (φ z.1 • p)) (hz (sub ⟨hφ hx,hω hy⟩))
      · rw [image_eq_zero_of_notMem_tsupport hy,zero_smul,zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]
  rw [Measure.volume_eq_prod (PartialWaveSpace d) Phys] at eq
  filter_upwards [firstLift_column_read mq,firstLift_column_read mu,Measure.ae_ae_of_ae_prod eq]
    with x hf hu he
  apply Lp.ext
  filter_upwards [I.coeFn_compLpL (firstLiftFluxRow φ «ω» f x),hf,hu,he] with y k a b e
  exact k.trans ((congrArg I a).trans (e.trans b.symm))

/-- At either receiver letter the form and X parts are already paid.
Only the y gradient of this very row remains. -/
theorem FirstLiftOrdered.seed_letter_iff (src : FirstLiftOrdered d r r ε κ A V)
    (I : F →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 (r/2)) (hω : tsupport «ω» ⊆ ball 0 (r/2))
    (w : List (Fin 3)) (hw : w.length < 2) (t : Fin 3)
    (form : ∃ f : PartialWaveSpace d × Phys → F,
      MemLp f 2 (volume.restrict (ball 0 (r/2))) ∧
      (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 (r/2))] V (t::w)) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let u := firstLiftFluxRow φ «ω» (V (t::w))
    (∃ z : energyGraph (2*d+3) J, energyValue J z = u) ↔
      ∃ v : Fin 3 → Column (2*d+3) (Column 3 H),
        ∀ᵐ x ∂volume, HasHilbertWeakGradientN (u x) (fun i => v i x) := by
  intro J u
  obtain ⟨f,mf,read⟩ := form
  have hs : tsupport «ω» ⊆ ball 0 r := by
    intro y hy
    have h := mem_ball_zero_iff.mp (hω hy)
    exact mem_ball_zero_iff.mpr (by linarith [norm_nonneg y])
  have rows := src.cut_letter φ «ω» hφ hs w hw t
  have m := (rows 0).1
  choose G mg _cost test using fun i => (rows i).2.2
  let g := fun k => jetColumn (mixedSlice (G k))
  have hx : HasHilbertWeakGradientN u (fun k => g k) := firstLift_column_gradient m mg test
  exact firstLift_seed_graph_iff I R (firstLiftFluxRow φ «ω» f) u g
    (firstLift_seed_cut I φ «ω» hφ hω mf read m) hx

/-- Unconditional first receiver graph from the two ordered kinetic
letters and the form preimage of just the first letter. -/
theorem FirstLiftOrdered.seed_first (src : FirstLiftOrdered d r r ε κ A V)
    (I : F →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 (r/2)) (hω : tsupport «ω» ⊆ ball 0 (r/2))
    (t : Fin 3) (form : ∃ f : PartialWaveSpace d × Phys → F,
      MemLp f 2 (volume.restrict (ball 0 (r/2))) ∧
      (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 (r/2))] V [t]) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    ∃ z : energyGraph (2*d+3) J, energyValue J z = firstLiftFluxRow φ «ω» (V [t]) := by
  intro J
  apply (src.seed_letter_iff I R φ «ω» hφ hω [] (by simp) t form).mpr
  have hs : tsupport «ω» ⊆ ball 0 r := by
    intro y hy
    have h := mem_ball_zero_iff.mp (hω hy)
    exact mem_ball_zero_iff.mpr (by linarith [norm_nonneg y])
  exact ⟨fun i => firstLiftFluxRow φ (cutDeriv i «ω») (V [t]) + firstLiftFluxRow φ «ω» (V [i,t]),
    src.flux_gradient φ «ω» hφ hs t⟩

end ThermalCrystals.Ground

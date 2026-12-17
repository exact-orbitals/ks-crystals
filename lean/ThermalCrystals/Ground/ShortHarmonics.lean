import ThermalCrystals.Ground.ShortScalarJet
import ThermalCrystals.Ground.ShortModeBound
import ThermalCrystals.Ground.MixedSobolevExtraction

/-! Extract all the degree q+1 modes before contracting their traces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin
open private undo_scalar_gauge from ThermalCrystals.Ground.ShortScalarJet

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- A fixed test reads the outer masked lift. No axis decay is needed for
the Fourier bound, so this also applies above the vanishing degrees. -/
private theorem harmonic_test {s L U : ℝ} {φ : ℕ → ℕ} {X : ∀ n, T.TestColumn (φ n)}
    {d : ℕ} (hd : d ≤ 2*T.q+8) (lift : T.liftEnergy s L φ)
    (fixed : ∀ᶠ n in atTop, T.axisTest s U (φ n) (X n)) (a : Fin (2*d+1)) :
    ∃ D : ℝ, ∀ᶠ n in atTop, ∃ w : MixedSobolev.Row d, ‖w‖ ≤ D ∧
      (fun z => formGauge (twoHoleKappa Z d) (M.charge T.p.1) z *
        MixedSobolev.representative w z) =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R d a (X n) := by
  obtain ⟨B,jets⟩ := lift d hd a
  obtain ⟨C,hC,toRow⟩ := mixed_jet_row d
  obtain ⟨_,_,point⟩ := mixed_pointValue.{0} (2*d+3) 3 (d+3) 2 (by omega) (by norm_num)
  refine ⟨Real.sqrt (C * (U^2 * B^2)),?_⟩
  filter_upwards [jets,fixed] with n hn fix
  obtain ⟨J,hJ⟩ := hn.2
  let A := (innerSL ℂ (X n)).restrictScalars ℝ
  have cap : ‖A‖ ≤ U := by
    rw [ContinuousLinearMap.norm_restrictScalars,innerSL_apply_norm]
    exact fix.1
  let F := fun u v z => A (J u v z)
  have hF : IsMixedSobolevJet (d+3) 2 F := hJ.1.map_clm A
  obtain ⟨w,bound,rep⟩ := toRow F hF
  refine ⟨w,Real.le_sqrt_of_sq_le (bound.trans (mul_le_mul_of_nonneg_left ?_ hC)),?_⟩
  · refine (mixedJetNormSq_map_clm_le hJ.1 A).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) cap 2) hJ.2.1
      (mixedJetNormSq_nonneg _ _ _) (sq_nonneg _)
  rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_ball]
  filter_upwards [hJ.2.2.2,(point ℂ F hF).2.1] with z hz hp mem
  let E := T.seq.ensemble (φ n)
  let P := E.twoHolePhysicalSmoothMask c R (2*s)
  let V := E.twoHoleHarmonicCoeff (T.two (φ n)) c R d a ‖z.1‖ z.2
  have hx := mem_ball_zero_iff.mpr ((norm_fst_le z).trans_lt (mem_ball_zero_iff.mp mem))
  have hy := mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem))
  change mixedPointValue F z.1 z.2 = F [] [] z at hp
  change formGauge (twoHoleKappa Z d) (M.charge T.p.1) z * MixedSobolev.representative w z =
    inner ℂ (X n) V
  rw [rep z,hp,← T.inner_mask fix V]
  symm
  change A (P V) = formGauge (twoHoleKappa Z d) (M.charge T.p.1) z * A (J [] [] z)
  rw [hz hx hy]
  exact undo_scalar_gauge A P (twoHoleKappa Z d) (M.charge T.p.1) ‖z.1‖ ‖z.2‖ V

/-- Choose the common tail of all tests and harmonics first. One weak
subsequence then gives pointwise convergence of every gauged representative. -/
theorem harmonic_rows {s L U : ℝ} {φ : ℕ → ℕ} {I : Type} [Finite I]
    {X : I → ∀ n, T.TestColumn (φ n)} (lift : T.liftEnergy s L φ)
    (fixed : ∀ i, ∀ᶠ n in atTop, T.axisTest s U (φ n) (X i n)) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧
    ∃ (u : I → ℕ → Fin (2*(T.q+1)+1) → Chart (T.q+1) → ℂ)
      (W : I → Fin (2*(T.q+1)+1) → MixedSobolev.Row (T.q+1)),
      (∀ i n a, ContinuousOn (u i n a) (ball 0 L) ∧
        u i n a =ᵐ[volume.restrict (ball 0 L)]
          (T.seq.ensemble (φ (θ n))).twoHoleTestedScalar (T.two (φ (θ n))) c R
            (T.q+1) a (X i (θ n))) ∧
      ∀ i a z, Tendsto (fun n => u i n a z) atTop
        (𝓝 (formGauge (twoHoleKappa Z (T.q+1)) (M.charge T.p.1) z *
          MixedSobolev.representative (W i a) z)) := by
  let d := T.q+1
  let G := @formGauge d (twoHoleKappa Z d) (M.charge T.p.1)
  have cG : Continuous G := by unfold G formGauge; fun_prop
  choose C rows using fun p : I × Fin (2*d+1) =>
    T.harmonic_test (d := d) (X := X p.1) (by unfold d; omega) lift (fixed p.1) p.2
  have common : ∀ᶠ n in atTop, ∀ p : I × Fin (2*d+1),
      ∃ w : MixedSobolev.Row d, ‖w‖ ≤ C p ∧
        (fun z => G z * MixedSobolev.representative w z) =ᵐ[volume.restrict (ball 0 L)]
          (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R d p.2 (X p.1 n) :=
    eventually_all.mpr rows
  obtain ⟨N,late⟩ := eventually_atTop.mp common
  let σ := fun n : ℕ => n + N
  have hσ : StrictMono σ := fun _ _ h => Nat.add_lt_add_right h N
  choose V bound rep using fun p n => late (σ n) (Nat.le_add_left _ _) p
  obtain ⟨χ,hχ,W,conv⟩ := MixedSobolev.common_subsequence (fun _ : I × Fin (2*d+1) => d)
    V C bound
  refine ⟨σ ∘ χ,hσ.comp hχ,fun i n a z => G z * MixedSobolev.representative (V (i,a) (χ n)) z,
    fun i a => W (i,a),?_,?_⟩
  · intro i n a
    exact ⟨(cG.mul (MixedSobolev.representative_continuous (V (i,a) (χ n)))).continuousOn,
      rep (i,a) (χ n)⟩
  · intro i a z
    exact ((conv (i,a)).2.1 (MixedSobolev.kernel z)).const_mul (G z)

end ThermalCrystals.Ground.CFinalGDRetained

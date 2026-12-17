import ThermalCrystals.Ground.TwoHoleTailAssemblyT3
import Mathlib.MeasureTheory.Measure.Prod

/-!
# T3 readout of the joint MemLp family

The joint column export supplies product-space `MemLp` representatives.
Choose strongly measurable modifications of the thirteen y-words of
length at most two and use Fubini to keep their slice identities on one
common full-measure set of x. The existing T3 theorem then applies with
the same bundle, dilation row, shell bounds, and local jet energies.
For the empty x-word of `columns_joint_yJet`, the required `MemLp`
field is the first projection of the joint representative's witness.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

/-- Changing the joint representatives of the finitely many consumed
y-words does not change the jets or their energies on almost every slice. -/
private theorem joint_orderTwo_modification {K : Type*} [NormedAddCommGroup K]
    (J : List (Fin 3) → Phys × Phys → K)
    (hJ : ∀ w, w.length ≤ 2 → MemLp (J w) 2 ν) :
    ∃ J' : List (Fin 3) → Phys × Phys → K,
      (∀ w, StronglyMeasurable (J' w)) ∧
        ∀ᵐ x ∂μ, ∀ w, w.length ≤ 2 →
          (fun y => J w (x, y)) =ᵐ[μ] fun y => J' w (x, y) := by
  let J' : List (Fin 3) → Phys × Phys → K := fun w =>
    if hw : w.length ≤ 2 then (hJ w hw).aestronglyMeasurable.mk (J w) else fun _ => 0
  have hm (w : List (Fin 3)) : StronglyMeasurable (J' w) := by
    by_cases hw : w.length ≤ 2
    · simpa only [J', dif_pos hw] using (hJ w hw).aestronglyMeasurable.stronglyMeasurable_mk
    · simpa only [J', dif_neg hw] using
        (stronglyMeasurable_const : StronglyMeasurable (fun _ : Phys × Phys => (0 : K)))
  have hs (w : List (Fin 3)) :
      ∀ᵐ x ∂μ, w.length ≤ 2 → (fun y => J w (x, y)) =ᵐ[μ] fun y => J' w (x, y) := by
    by_cases hw : w.length ≤ 2
    · have e : J w =ᵐ[(volume : Measure Phys).prod (volume : Measure Phys)] J' w := by
        rw [← Measure.volume_eq_prod Phys Phys]
        simpa only [J', dif_pos hw] using (hJ w hw).aestronglyMeasurable.ae_eq_mk
      exact (Measure.ae_ae_eq_curry_of_prod e).mono fun _ hx _ => hx
    · exact .of_forall fun _ hx => (hw hx).elim
  exact ⟨J', hm, ae_all_iff.2 hs⟩

private theorem sliceJet_congr_ae {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : Set Phys} {p : ℕ} {J J' : List (Fin 3) → Phys → K}
    (hJ : IsHilbertSobolevJetOn U p J)
    (he : ∀ w, w.length ≤ p → J w =ᵐ[μ] J' w) :
    IsHilbertSobolevJetOn U p J' := by
  constructor
  · intro w hw
    exact MemLp.ae_eq (ae_restrict_of_ae (he w hw)) (hJ.memLp w hw)
  · intro w hw φ hφ hc hU v
    have left : (∫ y, fderiv ℝ φ y v • J w y) = ∫ y, fderiv ℝ φ y v • J' w y :=
      integral_congr_ae ((he w hw.le).mono fun y h =>
        congrArg (fun a : K => fderiv ℝ φ y v • a) h)
    have next (i : Fin 3) : J (i :: w) =ᵐ[μ] J' (i :: w) :=
      he _ (by simp only [List.length_cons]; omega)
    have right : (∫ y, φ y • ∑ i, v i • J (i :: w) y) =
        ∫ y, φ y • ∑ i, v i • J' (i :: w) y := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.2 next] with y h
      exact congrArg (fun a : K => φ y • a)
        (Finset.sum_congr rfl fun i _ => congrArg (fun a : K => v i • a) (h i))
    rw [← left, ← right]
    exact hJ.weak w hw φ hφ hc hU v

private theorem sliceJetNormSq_congr_ae {K : Type*} [NormedAddCommGroup K]
    (U : Set Phys) (p : ℕ) {J J' : List (Fin 3) → Phys → K}
    (he : ∀ w, w.length ≤ p → J w =ᵐ[μ] J' w) :
    localJetNormSq U J p = localJetNormSq U J' p := by
  have aux (k : ℕ) (w : List (Fin 3)) (hw : w.length + k ≤ p) :
      localJetIntegral U J k w = localJetIntegral U J' k w := by
    induction k generalizing w with
    | zero =>
      simp only [localJetIntegral]
      exact integral_congr_ae (ae_restrict_of_ae
        ((he w (by simpa only [Nat.add_zero] using hw)).mono fun _ h =>
          congrArg (fun a : K => ‖a‖ ^ (2 : ℕ)) h))
    | succ k ih =>
      simp only [localJetIntegral]
      refine Finset.sum_congr rfl fun i _ => ih (i :: w) ?_
      simp only [List.length_cons]
      omega
  unfold localJetNormSq
  refine Finset.sum_congr rfl fun k hk => aux k [] ?_
  have hk' := Finset.mem_range.mp hk
  simp only [List.length_nil, Nat.zero_add]
  omega

/-- The frozen T3 readout accepts the joint `MemLp` representatives from
the column export. Only the y-words of length at most two are used. -/
theorem T3_ungauge_of_joint_memLp (ζ s B γ : ℝ) (hs : 0 < s) (hB : 0 ≤ B) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
        [IsScalarTower ℝ ℂ K] [CompleteSpace K]
        [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] [TopologicalSpace.SeparableSpace L]
        (R : ℝ) (Ft : Phys × Phys → K) (J : List (Fin 3) → Phys × Phys → K)
        (u d : Lp L 2 (volume : Measure Phys)),
        (∀ w, w.length ≤ 2 → MemLp (J w) 2 (volume : Measure (Phys × Phys))) →
        ConormalGenerator.dilation.WeakDerivativeOn (ball (0 : Phys) R \ {0}) u d →
        (∀ t : ℝ, 0 < t → t ≤ R / 2 →
          let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
          (∫⁻ x in A, ‖u x‖ₑ^2) + (∫⁻ x in A, ‖d x‖ₑ^2) ≤
            ENNReal.ofReal (B * t^3 * t^(2*γ))) →
        (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R),
          (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
            J [] (x, y) = Real.exp (ζ * ‖y‖) • Ft (x, y)) ∧
          IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun w y => J w (x, y)) ∧
          localJetNormSq (ball (0 : Phys) s) (fun w y => J w (x, y)) 2 ≤ ‖u x‖^2) →
        TailPlateauT3 Ft R s γ C := by
  obtain ⟨C, hC0, hC⟩ := T3_ungauge_of_shells ζ s B γ hs hB hγ
  refine ⟨C, hC0, ?_⟩
  intro K L _ _ _ _ _ _ _ _ _ R Ft J u d hJ hrow hshell hplateau
  obtain ⟨J', hJ', he⟩ := joint_orderTwo_modification J hJ
  apply hC R Ft J' u d hJ' hrow hshell
  filter_upwards [hplateau, ae_restrict_of_ae he] with x hx he'
  obtain ⟨hvalue, hjet, henergy⟩ := hx
  refine ⟨?_, sliceJet_congr_ae hjet he', ?_⟩
  · have heq : ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        J [] (x, y) = J' [] (x, y) := ae_restrict_of_ae (he' [] (by simp))
    filter_upwards [heq, hvalue] with y hy hFt
    exact hy.symm.trans hFt
  · rw [← sliceJetNormSq_congr_ae (ball (0 : Phys) s) 2 he']
    exact henergy

end ThermalCrystals.Ground.ColumnEngine

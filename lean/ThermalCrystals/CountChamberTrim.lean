module

public import ThermalCrystals.CountCutoffOnBall

/-! # Restriction of the cutoff to a minimal number of inside electrons

The number of electrons in the ball is an integer. Where no electron lies in the strip around the
sphere, a smooth radial function agrees with the indicator of the ball. The step from `k - 1` to
`k` electrons can therefore be made smooth between the integers, and the restriction of the cutoff
to at least `k` inside electrons has no larger gradient than the cutoff. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Metric Filter Topology
open scoped ContDiff
namespace ThermalCrystals.RadialCountCutoff
open Interacting SmoothMultiplier

private def chamberBump (z : Phys) {t ℓ : ℝ} (hℓ : 0 < ℓ) (ht : ℓ < t) :
    ContDiffBump z := ⟨t-ℓ,t+ℓ,sub_pos.mpr ht,by linarith⟩

private def chamberProfile (S : Lattice) (z : Phys) {t ℓ : ℝ} (hℓ : 0 < ℓ) (ht : ℓ < t) :
    WeightedDerivatives.Profile S :=
  compactProfilePeriodization S (chamberBump z hℓ ht).contDiff (chamberBump z hℓ ht).hasCompactSupport

private theorem chamberProfile_exact (S : Lattice) (z : Phys) {t ℓ : ℝ} (hℓ : 0 < ℓ)
    (ht : ℓ < t) (L : Cell → Phys) (left : ∀ q ∈ closedBall z (t+ℓ), L (greenProjection S q)=q)
    (θ : Cell) (strip : θ ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) :
    (chamberProfile S z hℓ ht).val θ = (torusBall S z t).indicator (fun _ => (1:ℝ)) θ := by
  classical
  let f := chamberBump z hℓ ht
  have supp : tsupport (f : Phys → ℝ) ⊆ closedBall z (t+ℓ) := f.tsupport_eq.subset
  change periodizedSmear S f θ = _
  rw [chart_periodized S L left supp]
  by_cases here : θ ∈ greenProjection S '' closedBall z (t+ℓ)
  · obtain ⟨q,hq,hθ⟩ := here
    have far : ¬ |‖q-z‖-t| ≤ ℓ := fun near => strip ⟨q,near,hθ⟩
    have bound : ‖q-z‖ ≤ t+ℓ := by simpa [mem_closedBall,dist_eq_norm] using hq
    have inner : ‖q-z‖ ≤ t-ℓ := by
      by_contra! bad
      exact far (abs_le.mpr ⟨by linarith,by linarith⟩)
    have inT : q ∈ closedBall z t := by rw [mem_closedBall,dist_eq_norm]; linarith
    have inSmall : q ∈ closedBall z f.rIn := by simpa [mem_closedBall,dist_eq_norm,f,chamberBump] using inner
    have projected : θ ∈ greenProjection S '' closedBall z (t+ℓ) := ⟨q,hq,hθ⟩
    rw [indicator_of_mem projected,indicator_of_mem (show θ ∈ torusBall S z t from ⟨q,inT,hθ⟩),
      ← hθ,left q hq,f.one_of_mem_closedBall inSmall]
  · have outside : θ ∉ torusBall S z t := fun h => here
      (image_mono (closedBall_subset_closedBall (by linarith : t ≤ t+ℓ)) h)
    rw [indicator_of_notMem here,indicator_of_notMem outside]

private def lengthStep (k : ℕ) (x : ℝ) : ℝ := Real.smoothTransition (2*(x-k)+3/2)

private theorem lengthStep_smooth (k : ℕ) : ContDiff ℝ ∞ (lengthStep k) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)

private theorem lengthStep_integer (k n : ℕ) :
    lengthStep k n = (if k ≤ n then (1:ℝ) else 0) ∧ deriv (lengthStep k) n = 0 := by
  by_cases large : k ≤ n
  · have h : 1 < 2*((n:ℝ)-k)+3/2 := by linarith [show (k:ℝ) ≤ n from Nat.cast_le.mpr large]
    have aff : Continuous (fun x : ℝ => 2*(x-k)+3/2) := by fun_prop
    have same : lengthStep k =ᶠ[𝓝 (n:ℝ)] (fun _ => 1) := by
      filter_upwards [aff.continuousAt.eventually (lt_mem_nhds h)] with x hx
      exact Real.smoothTransition.one_of_one_le hx.le
    exact ⟨by simpa [large] using same.eq_of_nhds,by rw [same.deriv_eq,deriv_const]⟩
  · have sm : (n:ℝ)+1 ≤ k := by exact_mod_cast (show n+1 ≤ k by omega)
    have h : 2*((n:ℝ)-k)+3/2 < 0 := by linarith
    have aff : Continuous (fun x : ℝ => 2*(x-k)+3/2) := by fun_prop
    have same : lengthStep k =ᶠ[𝓝 (n:ℝ)] (fun _ => 0) := by
      filter_upwards [aff.continuousAt.eventually (gt_mem_nhds h)] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    exact ⟨by simpa [large] using same.eq_of_nhds,by rw [same.deriv_eq,deriv_const]⟩

/-- **Restriction to at least `k` inside electrons.** If a symmetric cutoff vanishes when an
electron is in the strip around the sphere, then its product with the indicator of at least `k`
electrons in the ball is again symmetric and twice differentiable, and its derivatives are nowhere
larger. -/
theorem select_interior_cardinality {N : ℕ} (S : Lattice) (z : Phys) {t ℓ : ℝ}
    (hℓ : 0 < ℓ) (ht : ℓ < t) (L : Cell → Phys)
    (left : ∀ q ∈ closedBall z (t+ℓ), L (greenProjection S q)=q) (k : ℕ)
    (g : Rep N) (D : Derivatives S g)
    (symm : ∀ x (σ : Equiv.Perm (Fin N)), g (x ∘ σ) = g x)
    (strip : ∀ x, g x ≠ 0 → ∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) :
    ∃ (f : Rep N) (J : Derivatives S f),
      (∀ x, f x = if (k:ℝ) ≤ electronCount (torusBall S z t) x then g x else 0) ∧
      (∀ x (σ : Equiv.Perm (Fin N)), f (x ∘ σ) = f x) ∧
      (∀ x, |f x| ≤ |g x|) ∧ ∀ i j x, |J.d i j x| ≤ |D.d i j x| := by
  classical
  let F := chamberProfile S z hℓ ht
  let O := torusBall S z t
  let C := profileCount (N := N) F.val
  let Nᵢ := fun x : SectorConfig N => (univ.filter fun i => (x i).1 ∈ O).card
  let w := mapRep (lengthStep k) (lengthStep_smooth k).continuous C
  let A := scalarJet (profileCountJet (N:=N) F) (lengthStep_smooth k)
  have unit x : |w x| ≤ 1 := by
    change |Real.smoothTransition _| ≤ 1
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have counted x (hit : g x ≠ 0) : C x = electronCount O x := by
    rw [show C x = ∑ i, F.val (x i).1 from profileCount_value F.val x]
    simp_rw [show ∀ i, F.val (x i).1 = O.indicator (fun _ => (1:ℝ)) (x i).1 from
      fun i => chamberProfile_exact S z hℓ ht L left _ (strip x hit i)]
    simp [electronCount,Set.indicator,Finset.sum_boole]
  refine ⟨g*w,productJet D A,?_,?_,?_,?_⟩
  · intro x
    change g x * lengthStep k (C x) = _
    by_cases hit : g x=0
    · simp [hit]
    rw [counted x hit]
    change g x * lengthStep k (Nᵢ x) = if (k:ℝ) ≤ (Nᵢ x:ℝ) then g x else 0
    rw [(lengthStep_integer k (Nᵢ x)).1]
    by_cases large : k ≤ Nᵢ x <;> simp [large]
  · intro x σ
    have perm : C (x ∘ σ) = C x := by
      simpa only [C,profileCount_value,Function.comp_apply] using
        Equiv.sum_comp σ (fun i => F.val (x i).1)
    change g (x ∘ σ)*lengthStep k (C (x ∘ σ)) = g x*lengthStep k (C x)
    rw [symm,perm]
  · intro x
    change |g x*w x| ≤ _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (unit x)
  · intro i j x
    change |D.d i j x*w x + g x*(deriv (lengthStep k) (C x) * (profileCountJet F).d i j x)| ≤ _
    have cancel : g x*(deriv (lengthStep k) (C x) * (profileCountJet F).d i j x)=0 := by
      by_cases hit : g x=0
      · rw [hit,zero_mul]
      rw [counted x hit]
      change g x*(deriv (lengthStep k) (Nᵢ x) * _) = 0
      rw [(lengthStep_integer k (Nᵢ x)).2,zero_mul,mul_zero]
    rw [cancel,add_zero,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (unit x)

end ThermalCrystals.RadialCountCutoff

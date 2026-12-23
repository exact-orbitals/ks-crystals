module

public import ThermalCrystals.Ground.TransportContactKernel

/-! # Contact kernels and fixed weights

The contact kernel of a sphere, the error of fixing the weight, and the integrated contact
estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators

namespace ThermalCrystals.Ground.AveragedRotation

/-- The contact kernel of the sphere of radius `s`, equal to zero for `s = 0`. -/
def rotationContactKernel (s : ℝ) (x : Phys) : ℝ :=
  if s = 0 then 0 else Transport.contactKernel s x

theorem rotationContactKernel_nonneg (s : ℝ) (x : Phys) :
    0 ≤ rotationContactKernel s x := by
  by_cases hs : s = 0
  · simp [rotationContactKernel, hs]
  · simpa [rotationContactKernel, hs] using Transport.contactKernel_nonneg s x

/-- The integral of the contact kernel is `(2 * π / 3) * s ^ 2`, also for `s = 0` and about a
translated pole. -/
theorem rotationContactKernel_mass {s : ℝ} (hs : 0 ≤ s) (R : Phys) :
    (∫ x, rotationContactKernel s (x - R)) = (2 * Real.pi / 3) * s ^ 2 := by
  rw [integral_sub_right_eq_self]
  rcases hs.eq_or_lt with h | h
  · simp [rotationContactKernel, ← h]
  · simpa [rotationContactKernel, h.ne'] using Transport.integral_contactKernel_unweighted h

theorem integrable_rotationContactKernel {s : ℝ} (hs : 0 ≤ s) (R : Phys) :
    Integrable (fun x => rotationContactKernel s (x - R)) := by
  rcases hs.eq_or_lt with h | h
  · simp [rotationContactKernel, ← h]
  · simpa [rotationContactKernel, h.ne'] using
      (Transport.integrable_contactKernel h).comp_sub_right R

/-- The contact kernel at one nucleus, integrated against a density that is at most `A` near the
nucleus and a weight with values in `[0,1]`. -/
theorem weighted_rotationContactKernel_le {W : Phys → ℝ} (hW : AEStronglyMeasurable W volume)
    (hW₀ : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ W x) {s t cap : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (R : Phys)
    (hcap : ∀ᵐ x ∂(volume : Measure Phys), ‖x - R‖ ≤ t → W x ≤ cap) :
    Integrable (fun x => W x * rotationContactKernel s (x - R)) ∧
      (∫ x, W x * rotationContactKernel s (x - R)) ≤
        (2 * Real.pi / 3) * s ^ 2 * cap := by
  have hK := integrable_rotationContactKernel hs R
  have hKm : Measurable (fun x : Phys => rotationContactKernel s (x - R)) := by
    by_cases hz : s = 0
    · simp [rotationContactKernel, hz, measurable_const]
    · simpa [rotationContactKernel, hz, Function.comp_def] using
        (Transport.measurable_contactKernel s).comp (measurable_id.sub_const R)
  have hpt : ∀ᵐ x ∂(volume : Measure Phys),
      W x * rotationContactKernel s (x - R) ≤ cap * rotationContactKernel s (x - R) := by
    filter_upwards [hcap] with x hx
    by_cases hxt : ‖x - R‖ ≤ t
    · exact mul_le_mul_of_nonneg_right (hx hxt) (rotationContactKernel_nonneg _ _)
    · have hz : rotationContactKernel s (x - R) = 0 := by
        rcases hs.eq_or_lt with h | h
        · simp [rotationContactKernel, ← h]
        · simp [rotationContactKernel, h.ne',
            Transport.contactKernel_eq_zero h (hst.trans (le_of_not_ge hxt))]
      simp [hz]
  have hWK : Integrable (fun x => W x * rotationContactKernel s (x - R)) := by
    refine (hK.const_mul cap).mono' (hW.mul hKm.aestronglyMeasurable) ?_
    filter_upwards [hW₀, hpt] with x hx hle
    simpa only [Real.norm_of_nonneg (mul_nonneg hx (rotationContactKernel_nonneg _ _))] using hle
  refine ⟨hWK, ?_⟩
  calc
    _ ≤ ∫ x, cap * rotationContactKernel s (x - R) :=
      integral_mono_ae hWK (hK.const_mul cap) hpt
    _ = _ := by rw [integral_const_mul, rotationContactKernel_mass hs R, mul_comm cap]

section Freeze

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]

/-- For one displacement, replacing the shifted weight by the weight at the point costs at most the
variation of the weight times the integrals of the potential at the point and at the displaced
point over the annulus. -/
theorem integral_freeze_weight_le {F G : A → Phys → ℝ}
    {B₀ B₁ : A → Phys → ℝ} {δ L upper : ℝ} (hδ : 0 ≤ δ)
    (hF : Integrable (Function.uncurry F) (ν.prod volume))
    (hG : Integrable (Function.uncurry G) (ν.prod volume))
    (hB : ∀ᵐ a ∂ν, Integrable (B₀ a) ∧ Integrable (B₁ a) ∧
      (∫ x, B₀ a x) ≤ L ∧ (∫ x, B₁ a x) ≤ L)
    (hpoint : ∀ᵐ a ∂ν, ∀ᵐ x ∂(volume : Measure Phys),
      G a x - F a x ≤ δ * (B₀ a x + B₁ a x))
    (hupper : (∫ a, (∫ x, F a x) ∂ν) ≤ upper) :
    (∫ a, (∫ x, G a x) ∂ν) ≤ upper + ν.real univ * (2 * δ * L) := by
  have hslice : ∀ᵐ a ∂ν, (∫ x, G a x) ≤ (∫ x, F a x) + 2 * δ * L := by
    filter_upwards [hF.prod_right_ae, hG.prod_right_ae, hB, hpoint] with a hf hg hb hp
    change Integrable (F a) at hf
    change Integrable (G a) at hg
    have hdom := integral_mono_ae (hg.sub hf) ((hb.1.add hb.2.1).const_mul δ) hp
    change (∫ x, G a x - F a x) ≤ ∫ x, δ * (B₀ a x + B₁ a x) at hdom
    rw [integral_sub hg hf, integral_const_mul, integral_add hb.1 hb.2.1] at hdom
    have hlimit := mul_le_mul_of_nonneg_left (add_le_add hb.2.2.1 hb.2.2.2) hδ
    linarith
  have hFi : Integrable (fun a => ∫ x, F a x) ν := hF.integral_prod_left
  have hGi : Integrable (fun a => ∫ x, G a x) ν := hG.integral_prod_left
  calc
    _ ≤ ∫ a, ((∫ x, F a x) + 2 * δ * L) ∂ν :=
      integral_mono_ae hGi (hFi.add (integrable_const _)) hslice
    _ ≤ _ := by
      rw [integral_add hFi (integrable_const _), integral_const, smul_eq_mul]
      exact add_le_add_left hupper _

end Freeze

/-- The spherical mean on the support of the fixed weight: the sum over the nuclei is integrated
term by term and bounded by the local bounds on the density. -/
theorem held_slice_contact_le {ι : Type*} (sites : Finset ι)
    (R : ι → Phys) (Z contact : ι → ℝ) {W mean : Phys → ℝ}
    (hW : Integrable W) (hW₀ : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ W x)
    {s t background error : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hZ : ∀ i ∈ sites, 0 ≤ Z i)
    (hcontact : ∀ i ∈ sites, ∀ᵐ x ∂(volume : Measure Phys),
      ‖x - R i‖ ≤ t → W x ≤ 2 * contact i + error)
    (hmean : ∀ᵐ x ∂(volume : Measure Phys), W x ≠ 0 →
      mean x = (2 * Real.pi / 3) * background * s ^ 2 -
        ∑ i ∈ sites, Z i * rotationContactKernel s (x - R i)) :
    Integrable (fun x => W x * mean x) ∧
      ((2 * Real.pi / 3) * s ^ 2) *
        (background * (∫ x, W x) - ∑ i ∈ sites, Z i * (2 * contact i + error)) ≤
        ∫ x, W x * mean x := by
  classical
  have hk i (hi : i ∈ sites) :=
    weighted_rotationContactKernel_le hW.aestronglyMeasurable hW₀ hs hst (R i) (hcontact i hi)
  let K := fun (i : ι) (x : Phys) => Z i * (W x * rotationContactKernel s (x - R i))
  have hK i (hi : i ∈ sites) : Integrable (K i) := (hk i hi).1.const_mul _
  let c := (2 * Real.pi / 3) * background * s ^ 2
  have hmain := hW.const_mul c
  have hsum : Integrable (fun x => ∑ i ∈ sites, K i x) := integrable_finsetSum sites hK
  have heq : (fun x => W x * mean x) =ᵐ[volume] fun x => c * W x - ∑ i ∈ sites, K i x := by
    filter_upwards [hmean] with x hx
    by_cases hzero : W x = 0
    · simp [K, hzero]
    · rw [hx hzero, mul_sub, Finset.mul_sum]
      congr 1
      · dsimp [c]; ring
      · exact Finset.sum_congr rfl fun i _ => by dsimp [K]; ring
  refine ⟨(hmain.sub hsum).congr heq.symm, ?_⟩
  have hcharge :
      (∑ i ∈ sites, ∫ x, K i x) ≤
        ∑ i ∈ sites, Z i * ((2 * Real.pi / 3) * s ^ 2 * (2 * contact i + error)) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [show (∫ x, K i x) = Z i * ∫ x, W x * rotationContactKernel s (x - R i) by
      exact integral_const_mul _ _]
    exact mul_le_mul_of_nonneg_left (hk i hi).2 (hZ i hi)
  rw [integral_congr_ae heq, integral_sub hmain hsum, integral_const_mul, integral_finsetSum sites hK]
  calc
    _ = c * (∫ x, W x) -
        ∑ i ∈ sites, Z i * ((2 * Real.pi / 3) * s ^ 2 * (2 * contact i + error)) := by
      simp only [c, Finset.mul_sum, mul_sub]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := sub_le_sub_left hcharge _

/-- Integrate the spherical mean over the displacements of the unit ball. The energy bound and the
fixing error give the term with `t⁻¹ ^ 2`; the lower bound on the second moment of the
displacement divides both sides. -/
theorem averaged_contact_le {ι : Type*} (sites : Finset ι)
    (R : ι → Phys) (Z contact : ι → ℝ) (W : Phys → ℝ) (s : Phys → ℝ)
    (mean : Phys → Phys → ℝ) {D t background Cvariation Caverage Cmass Ccharge : ℝ}
    (ht : 0 < t) (hD : 0 ≤ D) (hCvariation : 0 ≤ Cvariation)
    (hCaverage : 0 ≤ Caverage) (hCmass : 0 < Cmass)
    (hW : Integrable W) (hW₀ : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ W x)
    (hs : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), 0 ≤ s z ∧ s z ≤ t)
    (hZ : ∀ i ∈ sites, 0 ≤ Z i)
    (hcontact : ∀ i ∈ sites, ∀ᵐ x ∂(volume : Measure Phys),
      ‖x - R i‖ ≤ t → W x ≤ 2 * contact i + Cvariation * t ^ (1 / 8 : ℝ))
    (hmean : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)),
      ∀ᵐ x ∂(volume : Measure Phys), W x ≠ 0 →
        mean z x = (2 * Real.pi / 3) * background * (s z)^2 -
          ∑ i ∈ sites, Z i * rotationContactKernel (s z) (x - R i))
    (hMomentInt : IntegrableOn (fun z => (s z)^2) (ball (0 : Phys) 1))
    (hMoment : Cmass * t ^ 2 ≤ ∫ z in ball (0 : Phys) 1, (s z)^2)
    (hCharge : (∑ i ∈ sites, Z i) ≤ Ccharge * D ^ 3)
    (hFrozenInt : IntegrableOn (fun z => ∫ x, W x * mean z x) (ball (0 : Phys) 1))
    (hFrozen : (∫ z in ball (0 : Phys) 1, ∫ x, W x * mean z x) ≤
      Caverage * D ^ (14 / 5 : ℝ)) :
    background * (∫ x, W x) ≤ 2 * (∑ i ∈ sites, Z i * contact i) +
      (Cvariation * Ccharge) * t ^ (1 / 8 : ℝ) * D ^ 3 +
      (Caverage / ((2 * Real.pi / 3) * Cmass)) * t⁻¹ ^ 2 * D ^ (14 / 5 : ℝ) := by
  let ν := volume.restrict (ball (0 : Phys) 1)
  let α := 2 * Real.pi / 3
  let e := Cvariation * t ^ (1 / 8 : ℝ)
  let Q := background * (∫ x, W x) - ∑ i ∈ sites, Z i * (2 * contact i + e)
  let M := ∫ z, (s z)^2 ∂ν
  have hα : 0 < α := by dsimp [α]; positivity
  have hM : 0 < M := (mul_pos hCmass (by positivity : 0 < t ^ 2)).trans_le hMoment
  have hQ : α * M * Q ≤ Caverage * D ^ (14 / 5 : ℝ) := by
    have hpt : ∀ᵐ z ∂ν,
        α * (s z)^2 * Q ≤ ∫ x, W x * mean z x := by
      filter_upwards [hs, hmean] with z hz hm
      exact (held_slice_contact_le sites R Z contact hW hW₀ hz.1 hz.2 hZ hcontact hm).2
    have h := (integral_mono_ae ((hMomentInt.const_mul α).mul_const Q) hFrozenInt hpt).trans hFrozen
    rwa [integral_mul_const, integral_const_mul] at h
  have hdivide : Q ≤ Caverage * D ^ (14 / 5 : ℝ) / (α * M) :=
    (le_div_iff₀ (mul_pos hα hM)).2 (by simpa [mul_comm Q] using hQ)
  have hscale : α * (Cmass * t ^ 2) ≤ α * M :=
    mul_le_mul_of_nonneg_left hMoment hα.le
  have herror : Q ≤ (Caverage / (α * Cmass)) * t⁻¹ ^ 2 * D ^ (14 / 5 : ℝ) := by
    refine hdivide.trans ((div_le_div_of_nonneg_left (by positivity)
      (mul_pos hα (mul_pos hCmass (by positivity))) hscale).trans_eq ?_)
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  have hsum : (∑ i ∈ sites, Z i * (2 * contact i + e)) =
      2 * (∑ i ∈ sites, Z i * contact i) + e * ∑ i ∈ sites, Z i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hδ : e * (∑ i ∈ sites, Z i) ≤ (Cvariation * Ccharge) * t ^ (1 / 8 : ℝ) * D ^ 3 :=
    (mul_le_mul_of_nonneg_left hCharge (by dsimp [e]; positivity)).trans_eq (by dsimp [e]; ring)
  dsimp [Q] at herror
  linarith

end ThermalCrystals.Ground.AveragedRotation

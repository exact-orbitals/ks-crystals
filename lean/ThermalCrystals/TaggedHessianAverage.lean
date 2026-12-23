module

public import ThermalCrystals.TaggedHessianWindowAverage
public import ThermalCrystals.TaggedHessianCost

/-! # The tagged Hessian from its local bounds

If the part of the tagged Hessian near a centre is bounded, for every centre and any finite number
of levels, the integral over the centres bounds the tagged Hessian per primitive cell, uniformly in
the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.Interacting
namespace TaggedHessian

/-- The part of the tagged Hessian of the levels in `J` with the tagged electron weighted by `W`
about the centre `z`. -/
def windowHessian (S : Lattice) {N : ℕ} (J : Finset ℕ) (p : ℕ → ℝ) (u : ℕ → SpaceSpinL2 S N)
    (W : Cell → ℝ) (z : Cell) :=
  ∑ t ∈ J,p t * ∑ i,∑ a,
    ∫ q,W (z-(q i).1) * ‖WeightedDerivatives.second S (u t) i a q‖^2 ∂fermionConfigMeasure S N

/-- The integral over the centre is the integral of the weight times the whole tagged Hessian. -/
theorem windowHessian_integral (S : Lattice) {N : ℕ} (J : Finset ℕ) (p : ℕ → ℝ)
    (u : ℕ → SpaceSpinL2 S N) (W : Cell → ℝ) (hm : Measurable W) {b : ℝ} (hb : ∀ x,‖W x‖≤b) :
    Integrable (windowHessian S J p u W) (cellMeasure S) ∧
    (∫ z,windowHessian S J p u W z ∂cellMeasure S) =
      (∫ z,W z ∂cellMeasure S)*(∑ t∈J,p t*∑ i,∑ a,‖WeightedDerivatives.second S (u t) i a‖^2) := by
  let ν := cellMeasure S
  let μ := fermionConfigMeasure S N
  let X t i a (q : SectorConfig N) := ‖WeightedDerivatives.second S (u t) i a q‖^2
  let Y t (i : Fin N) (a : Fin 3) z := ∫ q,W (z-(q i).1)*X t i a q ∂μ
  have hx (t i a) : Integrable (X t i a) μ := (Lp.memLp _).norm.integrable_sq
  have hy t i a : Integrable (Y t i a) ν := by
    have meas : Measurable (fun z : Cell × SectorConfig N => W (z.1-(z.2 i).1)) :=
      hm.comp (measurable_fst.sub (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
    have h : Integrable (fun z : Cell × SectorConfig N => W (z.1-(z.2 i).1)*X t i a z.2) (ν.prod μ) :=
      ((hx t i a).comp_snd (μ:=ν)).bdd_mul meas.aestronglyMeasurable (c:=b) (.of_forall fun z => hb _)
    exact h.integral_prod_left
  have hi t i := integrable_finsetSum Finset.univ (fun a _ => hy t i a)
  have ht t := (integrable_finsetSum Finset.univ (fun i _ => hi t i)).const_mul (p t)
  refine ⟨integrable_finsetSum J (fun t _ => ht t),?_⟩
  change (∫ z,∑ t∈J,p t*∑ i,∑ a,Y t i a z ∂ν) = _
  rw [integral_finsetSum J (fun t _ => ht t)]
  simp_rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ => hi _ i),
    integral_finsetSum Finset.univ (fun a _ => hy _ _ a)]
  exact finite_column_window_average S J p u W hm hb

end TaggedHessian
open TaggedHessian
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl

/-- If the part of the tagged Hessian near a centre, with a weight of integral `m`, is at most `A`
for every centre and every finite number of levels, then the tagged Hessian per primitive cell is at
most `(|Ω| / m) A`. -/
theorem StateMixture.tagHessian_le_of_window (B : StateMixture M β l hl)
    (core : Cell → ℝ) (mc : Measurable core) (cval : ∀ x,core x∈Set.Icc (0:ℝ) 1)
    {m A : ℝ} (hm : 0 < m) (mass : ∫ z,core z ∂cellMeasure S = m)
    (bound : ∀ J z,windowHessian S (Finset.range J) B.weight B.ψ core z ≤ A) :
    Summable B.tagHessianCost ∧ ∑' t,B.tagHessianCost t ≤ Λ.vol/m*A := by
  let H t := ∑ i,∑ a,‖WeightedDerivatives.second S (B.ψ t) i a‖^2
  have pos (i) : 0 ≤ B.weight i * H i :=
    mul_nonneg (B.weight_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have bounded (J : ℕ) : (∑ t∈Finset.range J,B.tagHessianCost t) ≤ Λ.vol/m*A := by
    let Q := ∑ t∈Finset.range J,B.weight t * H t
    obtain ⟨ic,hc⟩ := windowHessian_integral S (Finset.range J) B.weight B.ψ core mc
      (fun x => (Real.norm_of_nonneg (cval x).1).le.trans (cval x).2)
    have est := integral_mono ic (integrable_const A) (bound J)
    have vol : (cellMeasure S).real Set.univ = Λ.vol*(l:ℝ)^3 := by
      rw [Measure.real,cellMeasure_univ,ENNReal.toReal_ofReal (vol_pos _).le,supercell_volume]
      ring
    rw [hc,mass,integral_const,vol,smul_eq_mul] at est
    change m*Q ≤ Λ.vol*(l:ℝ)^3*A at est
    change (∑ t∈Finset.range J,((l:ℝ)^3)⁻¹ * B.weight t * H t) ≤ _
    simp_rw [mul_assoc,←Finset.mul_sum]
    change ((l:ℝ)^3)⁻¹ * Q ≤ _
    have lpos : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
    rw [←div_eq_inv_mul,div_le_iff₀ (pow_pos lpos 3)]
    calc
      Q ≤ Λ.vol*(l:ℝ)^3*A/m := (le_div_iff₀ hm).mpr (by linarith)
      _ = _ := by ring
  have npos t : 0 ≤ B.tagHessianCost t := by
    change 0 ≤ ((l:ℝ)^3)⁻¹ * B.weight t * H t
    rw [mul_assoc]; exact mul_nonneg (by positivity) (pos t)
  exact ⟨summable_of_sum_range_le npos bounded,Real.tsum_le_of_sum_range_le npos bounded⟩

/-- The tagged Hessian per primitive cell is bounded uniformly for all large supercells and all
states of the family. -/
def UniformTaggedHessian {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β) : Prop :=
  ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl,
    Summable B.tagHessianCost ∧ (∑' t, B.tagHessianCost t) ≤ H

end ThermalCrystals.Interacting

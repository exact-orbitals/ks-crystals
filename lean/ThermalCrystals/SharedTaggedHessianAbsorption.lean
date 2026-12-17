import ThermalCrystals.SharedTaggedHessianWindowAverage
import ThermalCrystals.SharedTaggedHessianCost

/-! Absorption in the intensive physical trace. The local estimates may use
an arbitrarily larger fixed collar. Integrating over physical window centres
first preserves exact probabilities even at a cut through a degenerate eigenspace. -/
noncomputable section
open MeasureTheory
namespace ThermalCrystals.PhysicalBoundary
namespace TaggedHessian

def windowHessian (S : Lattice) {N : ℕ} (J : Finset ℕ) (p : ℕ → ℝ) (u : ℕ → SpaceSpinL2 S N)
    (W : Cell → ℝ) (z : Cell) :=
  ∑ t ∈ J,p t * ∑ i,∑ a,
    ∫ q,W (z-(q i).1) * ‖WardPilot.second S (u t) i a q‖^2 ∂fermionConfigMeasure S N

theorem windowHessian_integral (S : Lattice) {N : ℕ} (J : Finset ℕ) (p : ℕ → ℝ)
    (u : ℕ → SpaceSpinL2 S N) (W : Cell → ℝ) (hm : Measurable W) {b : ℝ} (hb : ∀ x,‖W x‖≤b) :
    Integrable (windowHessian S J p u W) (cellMeasure S) ∧
    (∫ z,windowHessian S J p u W z ∂cellMeasure S) =
      (∫ z,W z ∂cellMeasure S)*(∑ t∈J,p t*∑ i,∑ a,‖WardPilot.second S (u t) i a‖^2) := by
  let ν := cellMeasure S
  let μ := fermionConfigMeasure S N
  let X t i a (q : SectorConfig N) := ‖WardPilot.second S (u t) i a q‖^2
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

theorem GibbsCell.absorb_translated_hessian (B : GibbsCell M β l hl)
    (core collar : Cell → ℝ) (mc : Measurable core) (md : Measurable collar)
    (cval : ∀ x,core x∈Set.Icc (0:ℝ) 1) (dval : ∀ x,collar x∈Set.Icc (0:ℝ) 1)
    {m d A D : ℝ} (hm : 0 < m) (hd : 0 < d) (hD : 0≤D)
    (small : m ≤ ∫ z,core z ∂cellMeasure S) (large : (∫ z,collar z ∂cellMeasure S) ≤ d)
    (paid : ∀ J,∀ᵐ z ∂cellMeasure S,
      windowHessian S (Finset.range J) (canonicalGibbs B.levels) B.ψ core z ≤
      A + D*Real.sqrt (windowHessian S (Finset.range J) (canonicalGibbs B.levels) B.ψ collar z)) :
    Summable B.tagHessianCost ∧ ∑' t,B.tagHessianCost t ≤
      2*Λ.vol/m*(A+D^2*d/(2*m)) := by
  let ε := m/(2*d)
  have he : 0 < ε := by dsimp [ε]; positivity
  let C := A + D^2*d/(2*m)
  let H t := ∑ i,∑ a,‖WardPilot.second S (B.ψ t) i a‖^2
  have pos (i) : 0 ≤ canonicalGibbs B.levels i * H i :=
    mul_nonneg (canonicalGibbs_pos _ _).le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have bounded (J : ℕ) : (∑ t∈Finset.range J,B.tagHessianCost t) ≤ 2*Λ.vol/m*C := by
    let Q := ∑ t∈Finset.range J,canonicalGibbs B.levels t * H t
    have hQ : 0≤Q := Finset.sum_nonneg fun i _ => pos i
    let h W := windowHessian S (Finset.range J) (canonicalGibbs B.levels) B.ψ W
    have im (W : Cell → ℝ) (mm : Measurable W) (bd : ∀ x,W x∈Set.Icc (0:ℝ) 1) :
        Integrable (h W) (cellMeasure S) ∧ (∫ z,h W z ∂cellMeasure S)=(∫ z,W z ∂cellMeasure S)*Q :=
      windowHessian_integral S _ _ _ _ mm (fun x => (Real.norm_of_nonneg (bd x).1).le.trans (bd x).2)
    obtain ⟨ic,hc⟩ := im core mc cval
    obtain ⟨id,hh⟩ := im collar md dval
    have p (z) : 0≤h collar z := Finset.sum_nonneg fun t _ => mul_nonneg (canonicalGibbs_pos _ _).le
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => integral_nonneg fun q =>
        mul_nonneg (dval _).1 (sq_nonneg _))
    have major : h core ≤ᵐ[cellMeasure S] fun z => C+ε*h collar z := by
      filter_upwards [paid J] with z hz
      have sq := sq_nonneg (Real.sqrt (h collar z) - D/(2*ε))
      have iden : D^2*d/(2*m) = D^2/(4*ε) := by dsimp [ε]; field_simp; ring
      change h core z ≤ A+D*Real.sqrt (h collar z) at hz
      apply hz.trans
      dsimp only [C]
      rw [iden]
      field_simp [he.ne'] at sq ⊢
      nlinarith [Real.sq_sqrt (p z)]
    have est : (∫ z, h core z ∂cellMeasure S) ≤ ∫ z, (C + ε*h collar z) ∂cellMeasure S :=
      integral_mono_ae ic ((integrable_const C).add (id.const_mul ε)) major
    rw [hc,integral_add (integrable_const C) (id.const_mul ε),integral_const,integral_const_mul,hh] at est
    have mass : (cellMeasure S).real Set.univ = Λ.vol*(l:ℝ)^3 := by
      rw [Measure.real,cellMeasure_univ,ENNReal.toReal_ofReal (vol_pos _).le,supercell_volume]
      ring
    rw [mass,smul_eq_mul] at est
    have cut := mul_le_mul_of_nonneg_right small hQ
    have outer := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right large hQ) he.le
    have ratio : ε*d = m/2 := by dsimp [ε]; field_simp
    have imp : m*Q ≤ 2*(Λ.vol*(l:ℝ)^3*C) := by
      nlinarith only [cut,est,outer,congrArg (· * Q) ratio]
    change (∑ t∈Finset.range J,((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t * H t) ≤ _
    simp_rw [mul_assoc,←Finset.mul_sum]
    change ((l:ℝ)^3)⁻¹ * Q ≤ _
    have lpos : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
    rw [←div_eq_inv_mul,div_le_iff₀ (pow_pos lpos 3)]
    calc
      Q ≤ 2*(Λ.vol*(l:ℝ)^3*C)/m := (le_div_iff₀ hm).mpr (by linarith)
      _ = _ := by ring
  have npos t : 0 ≤ B.tagHessianCost t := by
    change 0 ≤ ((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t * H t
    rw [mul_assoc]; exact mul_nonneg (by positivity) (pos t)
  exact ⟨summable_of_sum_range_le npos bounded,Real.tsum_le_of_sum_range_le npos bounded⟩

end ThermalCrystals.PhysicalBoundary

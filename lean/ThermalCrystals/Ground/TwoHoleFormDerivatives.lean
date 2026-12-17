import ThermalCrystals.Ground.TwoHoleFormComparison
import ThermalCrystals.Ground.TwoHoleKernelDerivatives

/-! # Uniform all-order position derivatives of the native two-hole exterior form -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative
namespace GroundCell

set_option maxHeartbeats 1200000 in
private theorem measurable_cut_harmonic {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Cell) (C a : ℝ) (v : ColumnSpace' (Λ.supercell l hl) n) (ha : a ≤ greenInjectivityRadius (Λ.supercell l hl)) :
    Measurable ((ball (0 : Phys × Phys) a).indicator (fun z => E.twoHoleHarmonicForm hN g c R C z.1 z.2 v)) := by
  let S := Λ.supercell l hl
  let W := ball (0 : Phys × Phys) a
  let Z := twoHoleSiteCharge M l hl c
  let ζ := twoHoleSiteCharge M l hl R
  let P (z : Phys) := if z=0 then twoHolePoleCorrection g 0 else ‖z‖⁻¹
  have hmP : Measurable P := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_norm.inv
  have eP {z : Phys} (hz : ‖z‖<a) : P z = twoHolePoleCorrection g z := by
    by_cases he : z=0
    · simp [P,he]
    · simpa only [P,he,↓reduceIte] using (twoHolePoleCorrection_offSite g (mem_ball_zero_iff.mpr (hz.trans_le ha)) he).symm
  let T := (Phys × Phys) × ColumnIndex' n
  let V (w : T) := twoHoleFrozenCoulomb M l hl hN g.value (c+greenProjection S w.1.1) (R+greenProjection S w.1.2) w.2.2.2.2 +
    Z*P w.1.1 + ζ*P w.1.2 - E.groundEnergy
  let πm := (greenProjection_openQuotient S).continuous.measurable
  have hX : Measurable (fun w : T => (c+greenProjection S w.1.1, (0:Fin 2))) :=
    ((πm.comp (measurable_fst.comp measurable_fst)).const_add c).prodMk measurable_const
  have hY : Measurable (fun w : T => (R+greenProjection S w.1.2, (0:Fin 2))) :=
    ((πm.comp (measurable_snd.comp measurable_fst)).const_add R).prodMk measurable_const
  have hQ : Measurable (fun w : T => w.2.2.2.2) := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hmG := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have hA := (coulomb_measurable_of M l hl hmG).comp ((twoTagJoin hN).measurable.comp ((hX.prodMk hY).prodMk hQ))
  have hV : Measurable V := ((hA.add ((hmP.comp (measurable_fst.comp measurable_fst)).const_mul Z)).add
    ((hmP.comp (measurable_snd.comp measurable_fst)).const_mul ζ)).sub_const _
  let F (z : Phys × Phys) := twoHoleKineticForm v + (∫ p, V (z,p) ∂twoHoleColumnMeasure v) + C*‖v‖^2 +
    (2*Real.pi/(3*S.vol))*‖v‖^2*(‖z.1‖^2+‖z.2‖^2)
  have hF : Measurable F := (((hV.stronglyMeasurable.integral_prod_right.measurable.const_add _).add_const _).add
    (((measurable_fst.norm.pow_const 2).add (measurable_snd.norm.pow_const 2)).const_mul _))
  have eq (z : Phys × Phys) (hz : z ∈ W) : E.twoHoleHarmonicForm hN g c R C z.1 z.2 v = F z := by
    have hx := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
    have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)
    simp only [F,integral_twoHoleColumnMeasure,V,eP hx,eP hy,twoHoleHarmonicForm,twoHoleRegularForm,twoHoleRegularPotential,Z,ζ,S]
    rfl
  exact (show W.indicator (fun z => E.twoHoleHarmonicForm hN g c R C z.1 z.2 v) = W.indicator F
    from Set.indicator_congr fun z hz => eq z hz) ▸ hF.indicator measurableSet_ball

/-- Every fixed total derivative of the joint, shifted two-hole quadratic form is bounded
by the reference form at the two exact centres. The estimates hold uniformly over the
whole column, all sufficiently large supercells and all form vectors, including zero. -/
theorem exists_twoHole_positive_form_derivatives {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ d : ℕ, ∃ K ≥ (0:ℝ), ∀ l (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    ∀ v : ColumnSpace' S n, TwoHoleFormDomain X Y (δ/(l:ℝ)) v →
    let Q (z : Phys × Phys) := E.twoHoleRegularForm hN g X Y (twoHoleSiteCharge M l hl X)
      (twoHoleSiteCharge M l hl Y) z.1 z.2 v + C*‖v‖^2
    ∀ z : Phys × Phys, ‖z.1‖ ≤ a → ‖z.2‖ ≤ a →
      ‖v‖^2 ≤ Q z ∧ ContDiffAt ℝ ∞ Q z ∧ ‖iteratedFDeriv ℝ d Q z‖ ≤ K*Q (0,0) := by
  obtain ⟨δ₀,hδ₀,chart⟩ := exists_twoHole_positive_chart M hne
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨a,ha,C,hC,Lc,phys⟩ := chart δ hδ small
  obtain ⟨Li,inject⟩ := exists_supercell_injectivity_gt Λ a
  refine ⟨a/64,by positivity,C,hC,max Lc Li,?_⟩
  intro d
  obtain ⟨K,hK,est⟩ := exists_radial_reproduction_derivative_bound ha d
  let P (z : Phys × Phys) := ‖z.1‖^2+‖z.2‖^2
  have smooth : ContDiff ℝ ∞ P := ((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have cont := (smooth.continuous_iteratedFDeriv (m := d) (by simp)).norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Phys × Phys) a).bddAbove_image cont.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (mem_image_of_mem _ (mem_closedBall_self ha.le)))
  let b := 2*Real.pi/(3*Λ.vol)
  have b0 : 0 ≤ b := by dsimp [b];positivity [vol_pos Λ]
  refine ⟨K+b*B,by positivity,?_⟩
  intro l hl large E n hN g S X Y v hv Q z hx hy
  let F (p : Phys × Phys) := E.twoHoleHarmonicForm hN g X Y C p.1 p.2 v
  let m := (2*Real.pi/(3*S.vol))*‖v‖^2
  have m0 : 0 ≤ m := by dsimp only [m]; positivity [vol_pos S]
  have hm : m ≤ b*‖v‖^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity [vol_pos Λ])
    have hll : 1 ≤ (l:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hl)
    have h := mul_le_mul_of_nonneg_right hll (vol_pos Λ).le
    change 3*Λ.vol ≤ 3*(Λ.supercell l hl).vol
    rw [supercell_volume]
    linarith
  have hi := inject l hl ((le_max_right ..).trans large)
  have hmeas := measurable_cut_harmonic E hN g X Y C (a/8) v (by linarith)
  obtain ⟨lb,h₁,h₂⟩ := phys l hl ((le_max_left ..).trans large) E hN g v hv
  have hz : ‖z‖≤a/64 := max_le hx hy
  obtain ⟨cs,deriv⟩ := est F hmeas h₁ h₂ z (by linarith)
  have z0 : F (0,0) = Q (0,0) := by
    change Q (0,0)+m*(‖(0:Phys)‖^2+‖(0:Phys)‖^2) = _
    simp
  have mass : ‖v‖^2 ≤ Q (0,0) := lb 0 0 (by simpa using ha) (by simpa using ha)
  have Qeq : Q = F - m • P := by
    funext p
    change Q p = (Q p+m*P p)-m*P p
    ring
  have cP : ContDiff ℝ ∞ (m • P) := smooth.const_smul m
  refine ⟨lb z.1 z.2 (by linarith) (by linarith),Qeq ▸ cs.sub cP.contDiffAt,?_⟩
  rw [z0] at deriv
  have rel : ‖iteratedFDeriv ℝ d Q z‖ ≤ ‖iteratedFDeriv ℝ d F z‖+m*‖iteratedFDeriv ℝ d P z‖ := by
    rw [Qeq,iteratedFDeriv_sub_apply (cs.of_le (by simp)) (cP.contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (smooth.contDiffAt.of_le (by simp))]
    simpa only [norm_smul,Real.norm_of_nonneg m0] using norm_sub_le (iteratedFDeriv ℝ d F z) (m • iteratedFDeriv ℝ d P z)
  have hP : ‖iteratedFDeriv ℝ d P z‖ ≤ B := hB (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (by linarith : ‖z‖≤a)))
  have rhs := mul_le_mul (hm.trans (mul_le_mul_of_nonneg_left mass b0)) hP (norm_nonneg _) (mul_nonneg b0 ((sq_nonneg _).trans mass))
  calc ‖iteratedFDeriv ℝ d Q z‖ ≤ _ := rel
       _ ≤ K*Q (0,0)+(b*Q (0,0))*B := add_le_add deriv rhs
       _ = _ := by ring

end GroundCell
end ThermalCrystals.Ground

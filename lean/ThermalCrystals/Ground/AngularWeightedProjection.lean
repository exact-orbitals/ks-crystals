module

public import ThermalCrystals.Ground.AngularDirichlet
public import ThermalCrystals.Ground.AngularRegularization
public import ThermalCrystals.EuclideanCalculus

/-! # Radially weighted contraction of the angular projections -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem bounded_radial_memLp {φ : ℝ → ℂ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ r, ‖φ r‖ ≤ C) (v : Lp H 2 (volume : Measure Phys)) :
    MemLp (fun x : Phys => φ ‖x‖ • v x) 2 (volume : Measure Phys) := by
  apply (Lp.memLp v).of_le_mul (c := C)
    ((hφ.comp measurable_norm).aestronglyMeasurable.smul (Lp.stronglyMeasurable v).aestronglyMeasurable)
  exact .of_forall fun x => (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

/-- Multiplication of a square-integrable column by a bounded radial function. -/
private def radialMul (φ : ℝ → ℂ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ r, ‖φ r‖ ≤ C) :
    Lp H 2 (volume : Measure Phys) →ₗ[ℂ] Lp H 2 (volume : Measure Phys) where
  toFun v := (bounded_radial_memLp hφ hC v).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(bounded_radial_memLp hφ hC (u+v)).coeFn_toLp,
      Lp.coeFn_add ((bounded_radial_memLp hφ hC u).toLp _) ((bounded_radial_memLp hφ hC v).toLp _),
      Lp.coeFn_add u v, (bounded_radial_memLp hφ hC u).coeFn_toLp,
      (bounded_radial_memLp hφ hC v).coeFn_toLp] with x h1 h2 h3 h4 h5
    simp only [h1,h2,h3,Pi.add_apply,h4,h5,smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(bounded_radial_memLp hφ hC (c•u)).coeFn_toLp,
      Lp.coeFn_smul c ((bounded_radial_memLp hφ hC u).toLp _), Lp.coeFn_smul c u,
      (bounded_radial_memLp hφ hC u).coeFn_toLp] with x h1 h2 h3 h4
    change _ = ((c • (bounded_radial_memLp hφ hC u).toLp _) : Lp H 2 (volume : Measure Phys)) x
    simp only [h1,h2,h3,Pi.smul_apply,h4,smul_comm (φ ‖x‖) c]

theorem angularTail_compLp (k : ℕ) (J : H →L[ℂ] H) (u : Lp H 2 (volume : Measure Phys)) :
    angularTail k (J.compLp u) = J.compLp (angularTail k u) := by
  change angularTail k ((J.compLpL 2 (volume : Measure Phys)) u) =
    (J.compLpL 2 (volume : Measure Phys)) (angularTail k u)
  simp only [angularTail,sub_apply,one_apply_eq_self,sum_apply,map_sub,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun d _ => angularProj_compLp d J u

private theorem tail_succ_eq (k : ℕ) (v : Lp H 2 (volume : Measure Phys)) :
    angularTail (k+1) v = angularTail k v - angularProj k (angularTail k v) := by
  have e := angularProj_angularTail k k v
  simp only [lt_irrefl,ite_false] at e
  rw [e]
  simp only [angularTail,sub_apply,one_apply_eq_self,sum_apply,Finset.sum_range_succ,add_apply]
  abel

private theorem norm_sub_proj_le (k : ℕ) (v : Lp H 2 (volume : Measure Phys)) :
    ‖v-angularProj k v‖ ≤ ‖v‖ := by
  have h := inner_angularProj_self k v
  have hp := norm_sub_sq (𝕜 := ℂ) v (angularProj k v)
  rw [h,←Complex.ofReal_pow] at hp
  change _ = _ - 2 * (‖angularProj k v‖ ^ 2) + _ at hp
  nlinarith [sq_nonneg ‖angularProj k v‖,norm_nonneg (v-angularProj k v),norm_nonneg v]

private theorem radial_project_bounds {φ : ℝ → ℂ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ r, ‖φ r‖ ≤ C) (k : ℕ) (v : Lp H 2 (volume : Measure Phys)) :
    let M := radialMul (H := H) φ hφ C hC
    ‖M (angularTail (k+1) v)‖ ≤ ‖M (angularTail k v)‖ ∧
      ‖M (angularProj k v)‖ ≤ ‖M (angularTail k v)‖ := by
  let M := radialMul (H := H) φ hφ C hC
  change ‖M (angularTail (k+1) v)‖ ≤ _ ∧ _
  have comm (w : Lp H 2 (volume : Measure Phys)) : M (angularProj k w) = angularProj k (M w) :=
    (angularProj_radial_smul k φ w (bounded_radial_memLp hφ hC w) (bounded_radial_memLp hφ hC _)).symm
  have ep : angularProj k (angularTail k v) = angularProj k v := by simp [angularProj_angularTail]
  constructor
  · rw [tail_succ_eq,map_sub,comm]
    exact norm_sub_proj_le k _
  · rw [←ep,comm]
    exact norm_angularProj_le k _

/-- Radially weighted mass, allowing divergent weights or masses. -/
def angularRadialMass (a : ℝ → ℝ) (w : Lp H 2 (volume : Measure Phys)) : ℝ≥0∞ :=
  ∫⁻ x : Phys, ENNReal.ofReal ((a ‖x‖)^2 * ‖w x‖^2)

omit [CompleteSpace H] in
private theorem bounded_radial_mass (a : ℝ → ℝ) (ha : Measurable a) {C : ℝ}
    (hC : ∀ r, |a r| ≤ C) (w : Lp H 2 (volume : Measure Phys)) :
    angularRadialMass a w = ENNReal.ofReal (‖(radialMul (fun r => (a r : ℂ))
      (Complex.measurable_ofReal.comp ha) C (fun r => (Complex.norm_real (a r)).le.trans (hC r))) w‖^2) := by
  let hw := bounded_radial_memLp (Complex.measurable_ofReal.comp ha)
    (C := C) (fun r => (Complex.norm_real (a r)).le.trans (hC r)) w
  refine Eq.trans ?_ (lintegral_enorm_sq_eq hw)
  apply lintegral_congr
  intro x
  change ENNReal.ofReal ((a ‖x‖)^2 * ‖w x‖^2) = ‖((a ‖x‖ : ℂ) • w x)‖ₑ^2
  rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem bounded_mass_le (a : ℝ → ℝ) (ha : Measurable a) {C : ℝ}
    (hC : ∀ r, |a r| ≤ C) (k : ℕ) (v : Lp H 2 (volume : Measure Phys)) :
    angularRadialMass a (angularTail (k+1) v) ≤ angularRadialMass a (angularTail k v) ∧
    angularRadialMass a (angularProj k v) ≤ angularRadialMass a (angularTail k v) := by
  simp only [bounded_radial_mass a ha hC]
  obtain ⟨h1,h2⟩ := radial_project_bounds (H := H) (Complex.measurable_ofReal.comp ha)
    (C := C) (fun r => (Complex.norm_real (a r)).le.trans (hC r)) k v
  exact ⟨ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h1 _),
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h2 _)⟩

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem mass_eq_iSup (a : ℝ → ℝ) (ha : Measurable a) (hn : ∀ r, 0 ≤ a r)
    (w : Lp H 2 (volume : Measure Phys)) :
    angularRadialMass a w = ⨆ n : ℕ, angularRadialMass (fun r => min (a r) n) w := by
  let F (n : ℕ) (x : Phys) := ENNReal.ofReal ((min (a ‖x‖) (n : ℝ))^2 * ‖w x‖^2)
  have hm (n : ℕ) : Measurable (F n) := by
    dsimp [F]
    exact (((ha.comp measurable_norm).min measurable_const).pow_const _ |>.mul
      ((Lp.stronglyMeasurable w).norm.measurable.pow_const _)).ennreal_ofReal
  have inc : Monotone F := by
    intro m n h x
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min (hn _) (by positivity))
      (min_le_min_left _ (Nat.cast_le.mpr h)) _) (sq_nonneg _)
  change (∫⁻ x : Phys, _) = ⨆ n : ℕ, ∫⁻ x : Phys, F n x
  rw [←lintegral_iSup hm inc]
  apply lintegral_congr
  intro x
  apply le_antisymm
  · obtain ⟨n,hn'⟩ := exists_nat_ge (a ‖x‖)
    exact le_iSup_of_le n (by simp [F,min_eq_left hn'])
  · apply iSup_le
    intro n
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_min (hn _) (by positivity)) (min_le_left _ _) _) (sq_nonneg _))

/-- Both the next tail and the single mode are contractions of the preceding tail in
every measurable radial mass. No square-integrability of the weighted sections is needed. -/
theorem angularRadialMass_subprojections (a : ℝ → ℝ) (ha : Measurable a) (hn : ∀ r, 0 ≤ a r)
    (k : ℕ) (v : Lp H 2 (volume : Measure Phys)) :
    angularRadialMass a (angularTail (k+1) v) ≤ angularRadialMass a (angularTail k v) ∧
    angularRadialMass a (angularProj k v) ≤ angularRadialMass a (angularTail k v) := by
  simp only [mass_eq_iSup a ha hn]
  have h (n : ℕ) := bounded_mass_le (fun r => min (a r) (n:ℝ)) (ha.min measurable_const)
    (C := n) (fun r => by rw [abs_of_nonneg (le_min (hn _) (by positivity))]; exact min_le_right _ _) k v
  exact ⟨iSup_mono fun n => (h n).1,iSup_mono fun n => (h n).2⟩

private theorem weight_measurable (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Measurable (angularWeight a δ) :=
  (show Continuous (angularWeight a δ) from continuous_iff_continuousAt.mpr
    fun r => (angularWeight_deriv a hδ r).continuousAt).measurable

/-- The localization term with the stronger angular weight and the next tail is
bounded by the inverse-radius term of the preceding degree, with the same cutoff and δ. The
spectator operator can be any bounded multiplier. -/
theorem angularRadialMass_predecessor (k : ℕ) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hpos : ∀ r, 0 ≤ χ r)
    (J : H →L[ℂ] H) (u : Lp H 2 (volume : Measure Phys)) :
    angularRadialMass (fun r => χ r*angularWeight (angularExponent (k+1) ε) δ r)
      (J.compLp (angularTail (k+1) u)) ≤
    angularRadialMass (fun r => χ r*angularWeight (angularExponent k ε) δ r/r)
      (J.compLp (angularTail k u)) := by
  simp only [← angularTail_compLp]
  apply (angularRadialMass_subprojections _ (hχ.mul (weight_measurable _ hδ))
    (fun r => mul_nonneg (hpos r) (angularWeight_pos _ hδ _).le) k (J.compLp u)).1.trans
  apply lintegral_mono_ae
  filter_upwards [ae_phys_ne_zero] with x hx
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [Pi.mul_apply,mul_pow,div_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (angularWeight_predecessor k ε hδ (norm_pos_iff.mpr hx)) (sq_nonneg _)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- At degree zero, the stronger mask is bounded by the unweighted mass and its Hardy term. -/
theorem angularRadialMass_base {ε δ : ℝ} (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (w : Lp H 2 (volume : Measure Phys)) :
    angularRadialMass (fun r => χ r*angularWeight (angularExponent 0 ε) δ r) w ≤
      angularRadialMass χ w + angularRadialMass (fun r => χ r/r) w := by
  unfold angularRadialMass
  have meas : Measurable (fun x : Phys => ENNReal.ofReal ((χ ‖x‖)^2*‖w x‖^2)) :=
    (((hχ.comp measurable_norm).pow_const _).mul ((Lp.stronglyMeasurable w).norm.measurable.pow_const _)).ennreal_ofReal
  rw [←lintegral_add_left meas]
  apply lintegral_mono_ae
  filter_upwards [ae_phys_ne_zero] with x hx
  rw [←ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (angularWeight_base hε he hδ (norm_pos_iff.mpr hx)) (sq_nonneg (χ ‖x‖))
  calc _ = ((χ ‖x‖)^2*(angularWeight (angularExponent 0 ε) δ ‖x‖)^2)*‖w x‖^2 := by rw [mul_pow]
       _ ≤ ((χ ‖x‖)^2*(1+1/‖x‖^2))*‖w x‖^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
       _ = _ := by rw [div_pow]; ring

end ThermalCrystals.Ground.ColumnRegularity

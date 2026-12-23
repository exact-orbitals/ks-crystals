module

public import ThermalCrystals.Ground.OneHoleJetLiftModeOrder
public import ThermalCrystals.Ground.AngularHardy

/-! Weak rotation identities on spheres give an angular Hardy inequality for each inverse-radius
weighted column. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- A column multiplied by the p-th inverse power of the radius. -/
private def weighted (p : ℕ) (u : Column 3 H) (x : Phys) := (‖x‖⁻¹ ^ p) • u x

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem weighted_meas (p : ℕ) (u : Column 3 H) : StronglyMeasurable (weighted p u) :=
  (measurable_norm.inv.pow_const p).stronglyMeasurable.smul (Lp.stronglyMeasurable u)

omit [TopologicalSpace.SeparableSpace H] in
private theorem weighted_low {k : ℕ} (p : ℕ) (u : Column 3 H) (high : angularTail k u = u)
    (hf : MemLp (weighted p u) 2 volume) : ∀ d < k, angularProj d (hf.toLp _) = 0 := by
  intro d hd
  have hz : angularProj d u = 0 := by
    rw [← high,angularProj_angularTail,ite_eq_left hd]
  let φ := fun r : ℝ => ((r⁻¹ ^ p : ℝ) : ℂ)
  have zero : (fun x : Phys => φ ‖x‖ • (angularProj d u x)) =ᵐ[volume] 0 := by
    rw [hz]
    filter_upwards [Lp.coeFn_zero H 2 (volume : Measure Phys)] with x hx
    simp only [hx,Pi.zero_apply,smul_zero]
  have low : MemLp (fun x : Phys => φ ‖x‖ • (angularProj d u x)) 2 volume :=
    (MemLp.zero (μ := volume)).ae_eq zero.symm
  have eq : (fun x : Phys => φ ‖x‖ • u x) =ᵐ[volume] weighted p u := by
    filter_upwards with x
    simp only [φ,weighted,Complex.coe_smul]
  have mem := hf.ae_eq eq.symm
  rw [← MemLp.toLp_congr mem hf eq,angularProj_radial_smul d φ u mem low]
  exact Lp.ext (low.coeFn_toLp.trans (zero.trans (Lp.coeFn_zero H 2 (volume : Measure Phys)).symm))

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem weighted_sphere (p : ℕ) (u : Column 3 H) {r : ℝ} (hr : 0 < r)
    (ω : sphere (0:Phys) 1) :
    weighted p u (r • (ω:Phys)) = (r⁻¹ ^ p) • u (r • (ω:Phys)) := by
  unfold weighted
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_eq_of_mem_sphere ω,mul_one]

private theorem weighted_energy (p k : ℕ) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) (high : angularTail k u = u)
    (hf : MemLp (weighted p u) 2 volume) (hg : ∀ j, MemLp (weighted p (g j)) 2 volume) :
    ENNReal.ofReal ((k:ℝ)*(k+1)) * (∫⁻ x, ENNReal.ofReal (‖weighted p u x‖^2 / ‖x‖^2)) ≤
      ∫⁻ x, ∑ j, ‖weighted p (g j) x‖ₑ^2 := by
  let G := fun j => weighted p (g j)
  have gs : ∀ j, StronglyMeasurable (G j) := fun j => weighted_meas p (g j)
  rw [← radial_rotation_energy (g := G) hg]
  refine le_trans ?_ (le_add_self)
  apply angular_tangential_energy k (weighted_meas p u) hf
    (stronglyMeasurable_rotationGradientField gs) (rotationGradientField_memLp hg)
    (weighted_low p u high hf)
  filter_upwards [ae_angCoeff_rotation (Lp.memLp u) (fun j => Lp.memLp (g j))
    (hasHilbertWeakGradientN_three_iff.mp weak),ae_restrict_mem measurableSet_Ioi]
    with r h (hr : 0 < r) j a
  let w := r⁻¹ ^ p
  have rot (ω : sphere (0:Phys) 1) :
      rotationGradientField G j (r • (ω:Phys)) =
        w • rotationGradientField (fun i => g i) j (r • (ω:Phys)) := by
    unfold rotationGradientField G
    rw [weighted_sphere _ _ hr,weighted_sphere _ _ hr,smul_sub,smul_comm w,smul_comm w]
  have left (ω : sphere (0:Phys) 1) :
      peval (angL j (angL j (Ypoly a))) ω • weighted p u (r • (ω:Phys)) =
        w • (peval (angL j (angL j (Ypoly a))) ω • u (r • (ω:Phys))) := by
    rw [weighted_sphere _ _ hr,smul_comm w]
  have right (ω : sphere (0:Phys) 1) :
      peval (angL j (Ypoly a)) ω • rotationGradientField G j (r • (ω:Phys)) =
        w • (peval (angL j (Ypoly a)) ω • rotationGradientField (fun i => g i) j (r • (ω:Phys))) := by
    rw [rot,smul_comm w]
  simp only [left,right,integral_smul,h j a,smul_neg]; rw [smul_comm w]

/-- The angular Hardy constant is uniform over positive angular thresholds and bounds the next
inverse-radius power using the preceding weighted derivative. -/
theorem oneHole_tail_pole_step {p k : ℕ} (pos : 0 < k) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) (high : angularTail k u = u)
    {B T : ℝ} (value : OneHoleLocalPole p u T) (grad : ∀ i, OneHoleLocalPole p (g i) B) :
    OneHoleLocalPole (p+1) u (Real.sqrt (3*B^2)) := by
  obtain ⟨v,_,r⟩ := value
  choose y b e using grad
  have hf : MemLp (weighted p u) 2 volume := (Lp.memLp v).ae_eq r
  have hg (i) : MemLp (weighted p (g i)) 2 volume := (Lp.memLp (y i)).ae_eq (e i)
  have price (i) : (∫⁻ x, ‖weighted p (g i) x‖ₑ^2) ≤ ENNReal.ofReal (B^2) := by
    have eq : (hg i).toLp _ = y i :=
      Lp.ext ((hg i).coeFn_toLp.trans (Filter.EventuallyEq.symm (e i)))
    rw [lintegral_enorm_sq_eq (hg i),eq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (b i) 2)
  have own : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((k:ℝ)*(k+1)) := by
    rw [← ENNReal.ofReal_one]
    have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from pos)
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have cap : (∫⁻ x, ‖weighted (p+1) u x‖ₑ^2) ≤ ENNReal.ofReal (3*B^2) := by
    have eq (x : Phys) :
        ‖weighted (p+1) u x‖ₑ^2 = ENNReal.ofReal (‖weighted p u x‖^2 / ‖x‖^2) := by
      rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
      have shift : weighted (p+1) u x = ‖x‖⁻¹ • weighted p u x := by
        unfold weighted
        rw [smul_smul,pow_succ']
      rw [shift,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
        mul_pow,inv_pow,div_eq_mul_inv,mul_comm]
    simp_rw [eq]
    refine le_trans (le_mul_of_one_le_left zero_le own) ((weighted_energy p k u g weak high hf hg).trans ?_)
    rw [lintegral_finsetSum' _ (fun i _ => (hg i).aestronglyMeasurable.eNorm.pow_const 2)]
    refine (Finset.sum_le_sum (fun i _ => price i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have m := (memLp_two_iff_lintegral (weighted_meas (p+1) u).aestronglyMeasurable).mpr
    (lt_of_le_of_lt cap ENNReal.ofReal_lt_top)
  rw [lintegral_enorm_sq_eq m] at cap
  exact ⟨m.toLp _,Real.le_sqrt_of_sq_le
    ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 3*B^2)).mp cap),m.coeFn_toLp⟩

end ThermalCrystals.Ground.LiftRegularity

module

public import ThermalCrystals.Ground.TwoHoleLiftBase
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! Small integrated rows on fixed second-tag balls determine the second trace; the exceptional
first coordinates may depend on the test ball. -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter Set Topology
namespace ThermalCrystals.Ground
open Transport

namespace ThinTrace
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
variable {d : ℕ} {a : ℝ}
local notation "X" => MixedSobolev.PartialWaveSpace d

/-- The signed row is tested on a fixed ball before any norms are taken. -/
def BallTests (a : ℝ) (F : X × Phys → H) (V : X → Phys → H) : Prop :=
  ∀ y : Phys, ∀ r : ℝ, 0 < r → ball y r ⊆ ball 0 a →
    ∀ᵐ x ∂(volume : Measure X), ‖x‖ < a →
      (∫ z in ball y r, V x z) = ∫ z in ball y r, F (x,z)

/-- A little-o estimate in the first coordinate, after integration over a
fixed ball. The radius can depend on the cell. -/
def SmallRows (a : ℝ) (V : X → Phys → H) (g : Phys → H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
    ∀ᵐ x ∂(volume.restrict (ball (0 : X) b)),
      IntegrableOn (V x) (ball 0 a) ∧
      IntegrableOn (fun z => ‖V x z - g z‖^2) (ball 0 a) ∧
      (∫ z in ball (0 : Phys) a, ‖V x z - g z‖^2) ≤ ε * ‖x‖^3

omit [CompleteSpace H] in
private theorem slice_estimate {v g : Phys → H} {y : Phys} {r t : ℝ}
    (ht : 0 < t) (inside : ball y r ⊆ ball 0 a)
    (nearby : ∀ z ∈ ball y r, ‖g z - g y‖ ≤ t)
    (iv : IntegrableOn v (ball 0 a))
    (ie : IntegrableOn (fun z => ‖v z - g z‖^2) (ball 0 a))
    (mass : (∫ z in ball (0 : Phys) a, ‖v z - g z‖^2) ≤
      t^2 * volume.real (ball y r)) :
    ‖∫ z in ball y r, (v z - g y)‖ ≤ 3*t * volume.real (ball y r) := by
  have ic : IntegrableOn (fun _ : Phys => g y) (ball y r) :=
    integrableOn_const measure_ball_lt_top.ne
  have it : IntegrableOn (fun _ : Phys => 2*t) (ball y r) :=
    integrableOn_const measure_ball_lt_top.ne
  have ie' := (ie.mono_set inside).div_const t
  have hs := (setIntegral_mono_set ie (.of_forall fun _ => sq_nonneg _)
    inside.eventuallySubset).trans mass
  calc
    _ ≤ ∫ z in ball y r, ‖v z - g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in ball y r, (2*t + ‖v z - g z‖^2 / t) := by
      refine integral_mono_ae ((iv.mono_set inside).sub ic).norm (it.add ie') ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have h : ‖v z - g z‖ ≤ t + ‖v z - g z‖^2 / t := by
        rw [← sub_le_iff_le_add', le_div_iff₀ ht]
        nlinarith [sq_nonneg (‖v z - g z‖ - t)]
      have hd := dist_triangle (v z) (g z) (g y)
      simp only [dist_eq_norm] at hd
      linarith only [hd, h, nearby z hz]
    _ ≤ _ := by
      rw [integral_add it ie',setIntegral_const,smul_eq_mul,integral_div]
      refine (add_le_add le_rfl (div_le_div_of_nonneg_right hs ht.le)).trans_eq ?_
      field_simp; ring

set_option maxHeartbeats 800000 in
/-- The ball-integrated signed row estimate bounds the difference of the second-tag averages. -/
theorem pointwise_average {F : X × Phys → H} {V : X → Phys → H} {g : Phys → H}
    (hf : IntegrableOn F (ball 0 a)) (hg : ContinuousOn g (ball 0 a))
    (tests : BallTests a F V) (rows : SmallRows a V g) {y : Phys} (hy : y ∈ ball 0 a) :
    Tendsto (fun r : ℝ => ⨍ p in ball ((0 : X),y) r, F p) (𝓝[>] 0) (𝓝 (g y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := ε/4
  have ht : 0 < t := by unfold t; positivity
  let ω := volume.real (ball (0 : Phys) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  obtain ⟨b,hb,good⟩ := rows (t^2 * ω) (by positivity)
  obtain ⟨c,hc,sub⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
  obtain ⟨s,hs,close⟩ := Metric.continuousAt_iff.mp
    (hg.continuousAt (isOpen_ball.mem_nhds hy)) t ht
  have ha : 0 < a := (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp hy)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min ha hb) (lt_min hc hs))] with r hr
  have pos := hr.1
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr.2
  obtain ⟨ra,rb⟩ := lt_min_iff.mp hr₁
  obtain ⟨rc,rs⟩ := lt_min_iff.mp hr₂
  have inside := (ball_subset_ball rc.le).trans sub
  have nearby (z) (hz : z ∈ ball y r) : ‖g z - g y‖ ≤ t := by
    rw [← dist_eq_norm]
    exact (close ((mem_ball.mp hz).trans rs)).le
  have vol : volume.real (ball y r) = r^3 * ω := by
    unfold ω
    rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ pos,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    simp [Phys,measureReal_def]
  let U := ball ((0 : X),y) r
  have piece : IntegrableOn F U := by
    apply hf.mono_set
    unfold U
    rw [← ball_prod_same,show (0 : X × Phys) = ((0 : X),(0 : Phys)) from rfl,← ball_prod_same]
    exact Set.prod_mono (ball_subset_ball ra.le) inside
  have const : IntegrableOn (fun _ : X × Phys => g y) U :=
    integrableOn_const measure_ball_lt_top.ne
  have mass : 0 < volume.real U :=
    ENNReal.toReal_pos (measure_ball_pos volume _ pos).ne' measure_ball_lt_top.ne
  have estimate : ‖∫ p in U, (F p - g y)‖ ≤ 3*t * volume.real U := by
    have ie : IntegrableOn (fun p => F p - g y) U := piece.sub const
    unfold U at ie piece ⊢
    rw [← ball_prod_same, Measure.volume_eq_prod] at ie piece ⊢
    rw [setIntegral_prod _ ie,measureReal_prod_prod]
    rw [IntegrableOn,← Measure.prod_restrict] at piece
    rw [show 3*t * (volume.real (ball (0 : X) r) * volume.real (ball y r)) =
        (3*t * volume.real (ball y r)) * volume.real (ball (0 : X) r) by ring]
    apply norm_setIntegral_le_of_norm_le_const_ae measure_ball_lt_top
    filter_upwards [piece.prod_right_ae,ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (tests y r pos inside),
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball rb.le) good] with x ix hx he row
    have xr := mem_ball_zero_iff.mp hx
    obtain ⟨iv,ier,herr⟩ := row
    have ic : IntegrableOn (fun _ : Phys => g y) (ball y r) :=
      integrableOn_const measure_ball_lt_top.ne
    rw [integral_sub ix ic,← he (xr.trans ra),← integral_sub (iv.mono_set inside) ic]
    apply slice_estimate ht inside nearby iv ier
    rw [vol]
    refine herr.trans ?_
    rw [show t^2 * (r^3 * ω) = t^2 * ω * r^3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) xr.le _)
      (mul_nonneg (sq_nonneg _) hω.le)
  rw [dist_eq_norm]
  change ‖(⨍ p in U, F p) - g y‖ < ε
  have diff : (⨍ p in U, F p) - g y = ⨍ p in U, (F p - g y) := by
    rw [setAverage_fun_sub piece const,setAverage_const
      (measure_ball_pos volume _ pos).ne' measure_ball_lt_top.ne]
  rw [diff,setAverage_eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos mass]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left estimate (inv_nonneg.mpr mass.le)) ?_
  rw [mul_left_comm,inv_mul_cancel₀ mass.ne',mul_one]
  unfold t
  linarith

end ThinTrace

namespace GroundCell
open ThinTrace

/-- The limit with the inner mask, before the gauge in the second variable is undone. -/
theorem secondTrace_of_smallRows {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys) (Z ζ δ : ℝ)
    (d : ℕ) (i : Fin (2*d+1)) {a : ℝ}
    (V : MixedSobolev.PartialWaveSpace d → Phys → ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
    (u : Phys → ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)) :
    let F := fun p => E.twoHoleSmoothMask c R δ (E.twoHoleLiftedMode hn c R Z ζ d i p)
    let g := fun z => Real.exp (ζ * ‖z‖) • u z
    IntegrableOn F (ball 0 a) → ContinuousOn g (ball 0 a) →
      BallTests a F V → SmallRows a V g →
      ∀ y ∈ ball (0 : Phys) a, E.twoHoleSecondTrace hn c R Z ζ δ d i y = u y := by
  intro F g hf hg tests rows y hy
  rw [E.twoHoleSecondTrace_of_tendsto hn c R Z ζ δ d i y
    (pointwise_average hf hg tests rows hy)]
  simp only [g,smul_smul,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_smul]

end GroundCell
end ThermalCrystals.Ground

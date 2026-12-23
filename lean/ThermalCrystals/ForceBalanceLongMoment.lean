module

public import ThermalCrystals.ForceBalanceIntensiveLongForce
public import ThermalCrystals.ForceBalanceCollisionChart
public import ThermalCrystals.CountWindowMoments
public import ThermalCrystals.GibbsCellMass
public import ThermalCrystals.CellCoordinates

/-! # The fourth moment of the smooth count

The smooth count around a point is at most the maximum of the smearing function times the number
of electrons in a ball. Its fourth moment is therefore bounded by the exponential moment of the
count in balls. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal
namespace ThermalCrystals.Interacting
open ForceBalance

/-- The smooth count is at most the maximum of the smearing function times the count in a ball. -/
theorem smearWindowCount_le_ball (S : Lattice) (η : NeutralSmear) {a r : ℝ}
    (hη : GreenSmear a η.profile) (har : a ≤ r) (b : Fin 3 → ℝ)
    (inside : closedBall (0:Phys) a ⊆ hardyChartRegion S b) {Mη : ℝ} (hM : ∀ v, η.profile v ≤ Mη)
    {n : ℕ} (p : Cell) (x : SectorConfig n) :
    smearWindowCount S η p x ≤
      Mη * electronCount (torusBall S (chartLift S b p) r) x := by
  classical
  have M0 : 0 ≤ Mη := (η.nonneg 0).trans (hM 0)
  have supp : tsupport η.profile ⊆ hardyChartRegion S b :=
    (closure_minimal (hη.support_ball.trans ball_subset_closedBall) isClosed_closedBall).trans inside
  let z := chartLift S b p
  have inv := chart_relative_inverse S b
  have proj (θ : Cell) : toCell (toCoord S (chartLift S b θ)) = θ := inv.2 θ
  have each (i : Fin n) : periodizedSmear S η.profile (p - (x i).1) ≤
      Mη * (torusBall S z r).indicator (fun _ => (1:ℝ)) (x i).1 := by
    rw [periodized_chart_value S b supp]
    let v := chartLift S b (p - (x i).1)
    by_cases h0 : η.profile v = 0
    · rw [h0]
      exact mul_nonneg M0 (indicator_nonneg (fun _ _ => zero_le_one) _)
    have hv : ‖v‖ < a := mem_ball_zero_iff.mp (hη.support_ball h0)
    have mem : (x i).1 ∈ torusBall S z r := by
      refine ⟨z - v, ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hv.le.trans har
      · show toCell (toCoord S (z - v)) = _
        rw [toCell_toCoord_sub, proj, proj]
        abel
    rw [indicator_of_mem mem, mul_one]
    exact hM v
  have he : electronCount (N := n) (torusBall S z r) x =
      ∑ i, (torusBall S z r).indicator (fun _ => (1 : ℝ)) (x i).1 := by
    simp [electronCount, Set.indicator, Finset.sum_boole]
  rw [he, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => each i

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}

/-- The fourth moment of the smooth count is bounded by the exponential moment of the count in
balls. -/
theorem StateMixture.smearWindow_fourth_moment {l : ℕ} {hl : 1 ≤ l} (B : StateMixture M β l hl)
    (η : NeutralSmear) {a r : ℝ} (hη : GreenSmear a η.profile) (har : a ≤ r) (b : Fin 3 → ℝ)
    (inside : closedBall (0:Phys) a ⊆ hardyChartRegion (Λ.supercell l hl) b)
    {Mη : ℝ} (hM : ∀ v, η.profile v ≤ Mη) {c E : ℝ} (hc : 0 < c)
    (hE : ∀ z, (∫ x, Real.exp (c * (electronCount (N := M.q*l^3)
      (torusBall (Λ.supercell l hl) z r) x)^(5/4:ℝ)) ∂B.configurationLaw) ≤ E) (p : Cell) :
    (∫ x, (smearWindowCount (Λ.supercell l hl) η p x)^4 ∂B.configurationLaw) ≤
      Mη^4 * ((Nat.factorial 4 * Real.exp (2*c) / c^4) * E) := by
  classical
  let S := Λ.supercell l hl
  let U := torusBall S (chartLift S b p) r
  let n := electronCount (N := M.q*l^3) U
  have M0 : 0 ≤ Mη := (η.nonneg 0).trans (hM 0)
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have mn : Measurable n := measurable_electronCount hU
  have n0 x : 0 ≤ n x := by simp [n, electronCount]
  have nN x : n x ≤ (M.q*l^3 : ℕ) := by
    simp only [n, electronCount]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  let K := (Nat.factorial 4 * Real.exp (2*c) / c^4)
  have K0 : 0 ≤ K := by positivity
  let g x := Real.exp (c * (n x)^(5/4:ℝ))
  have gi : Integrable g B.configurationLaw := by
    refine Integrable.of_bound (C := Real.exp (c * ((M.q*l^3 : ℕ):ℝ)^(5/4:ℝ)))
      (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (n0 x) (nN x) (by norm_num)) hc.le)
  have point x : (smearWindowCount S η p x)^4 ≤ Mη^4 * (K * g x) := by
    have w0 : 0 ≤ smearWindowCount S η p x := Finset.sum_nonneg fun i _ => by
      have surj : Function.Surjective (toCell : (Fin 3 → ℝ) → Cell) :=
        (IsOpenQuotientMap.piMap (fun _ : Fin 3 =>
          (QuotientAddGroup.isOpenQuotientMap_mk :
            IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle))))).surjective
      obtain ⟨y,hy⟩ := surj (p - (x i).1)
      rw [← hy, periodizedSmear_toCell]
      exact tsum_nonneg fun _ => η.nonneg _
    have wb := smearWindowCount_le_ball S η hη har b inside hM p x
    have p4 := pow_le_exp_rpow 4 hc (n0 x)
    calc _ ≤ (Mη * n x)^4 := pow_le_pow_left₀ w0 wb 4
      _ = Mη^4 * (n x)^4 := by ring
      _ ≤ Mη^4 * (1 + n x)^4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n0 x) (by linarith) 4) (pow_nonneg M0 4)
      _ ≤ _ := mul_le_mul_of_nonneg_left p4 (pow_nonneg M0 4)
  calc _ ≤ ∫ x, Mη^4 * (K * g x) ∂B.configurationLaw :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((gi.const_mul K).const_mul _) (ae_of_all _ point)
    _ = Mη^4 * (K * ∫ x, g x ∂B.configurationLaw) := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        gcongr
        exact hE _

end ThermalCrystals.Interacting

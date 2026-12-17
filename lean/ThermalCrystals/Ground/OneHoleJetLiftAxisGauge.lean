import ThermalCrystals.Ground.OneHoleJetLiftCoordinateSource
import ThermalCrystals.Ground.OneHoleJetLiftTagGaugedRow

/-! # Two derivatives of the complete physical gauged column

Take the first derivative with the actual compact gauge. Its radial
part has one weak derivative by the three-dimensional Hardy bound.
This argument applies before angular projection, including at the
weaker mask used by the spectator error.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private pole_dir from ThermalCrystals.Ground.OneHoleJetLiftCoordinateSource
open private expCut_mem from ThermalCrystals.Ground.PhysicalLiftedCuspGraph
open private lift_direction_le from ThermalCrystals.Ground.OneHoleJetLiftDrift
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

def oneHoleAxisDir (Z : ℝ) (i : Fin 3) (u : Column 3 H) : Column 3 H :=
  jetColumn (fun x => liftDriftComponent Z i x • u x)

theorem oneHole_axis_dir_ae (Z : ℝ) (i : Fin 3) (u : Column 3 H) :
    ∀ᵐ x ∂volume, oneHoleAxisDir Z i u x = (Z * cuspDirection i x) • u x := by
  have m := (liftDriftComponent_memLp_top (by decide : 2 < 3) Z i).smul (r := 2) (Lp.memLp u)
  filter_upwards [jetColumn_ae m] with x h
  change oneHoleAxisDir Z i u x = liftDriftComponent Z i x • u x at h
  rw [h]
  simp only [liftDriftComponent,cuspDirection,div_eq_mul_inv,mul_comm (‖x‖⁻¹) (x i)]

theorem oneHole_axis_dir_le (Z : ℝ) (i : Fin 3) (u : Column 3 H) :
    ‖oneHoleAxisDir Z i u‖ ≤ |Z| * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [oneHole_axis_dir_ae Z i u] with x hx
  rw [hx,norm_smul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (lift_direction_le i x)) (norm_nonneg _)

theorem oneHole_axis_dir_gradient (Z : ℝ) (i : Fin 3) {u : Column 3 H} {B : ℝ}
    (h : OneHoleGradient u B) : OneHoleGradient (oneHoleAxisDir Z i u) (oneHolePoleCoordCost Z B) :=
  pole_dir Z i u h

private theorem gauge_le (Z : ℝ) (χ : Cutoff 3) {R D B : ℝ}
    (sub : tsupport (⇑χ) ⊆ ball 0 R) (cap : ∀ x, |χ x| ≤ D)
    (u : Column 3 H) (mass : ‖u‖ ≤ B) :
    ‖cuspSourceColumn Z χ u‖ ≤ Real.exp (|Z| * R) * D * B := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (cap 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass (mul_nonneg (Real.exp_pos _).le hD))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(expCut_mem Z χ u).coeFn_toLp,cutColumn_ae χ u] with x a b
  change cuspSourceColumn Z χ u x = cuspGauge Z x • cutColumn χ u x at a
  rw [a,b,smul_smul,norm_smul,Real.norm_eq_abs,abs_mul]
  by_cases hx : x ∈ tsupport (⇑χ)
  · have le : |cuspGauge Z x| ≤ Real.exp (|Z| * R) := by
      rw [cuspGauge,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) (mem_ball_zero_iff.mp (sub hx)).le
        (norm_nonneg _) (abs_nonneg _))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul le (cap x) (abs_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero,mul_zero,zero_mul]
    positivity

private def gaugeRow (Z : ℝ) (χ : Cutoff 3) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (i : Fin 3) : Column 3 H :=
  oneHoleAxisDir Z i (cuspSourceColumn Z χ u) +
    (cuspSourceColumn Z (cutDeriv i χ) u + cuspSourceColumn Z χ (g i))

private theorem gauge_weak (Z : ℝ) (χ : Cutoff 3) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => g i)) :
    HasHilbertWeakGradientN (cuspSourceColumn Z χ u) (fun i => gaugeRow Z χ u g i) := by
  let f := fun i => cutColumn (cutDeriv i χ) u + cutColumn χ (g i)
  have mem (i : Fin 3) : MemLp (fun x => cuspGauge Z x • f i x) 2 volume := by
    refine ((expCut_mem Z (cutDeriv i χ) u).add (expCut_mem Z χ (g i))).ae_eq ?_
    filter_upwards [Lp.coeFn_add (cutColumn (cutDeriv i χ) u) (cutColumn χ (g i))] with x h
    simp only [Pi.add_apply,f,h,smul_add]
  have w := (cuspGauge_weakGradient (by decide : 2 ≤ 3) Z (Lp.memLp (cutColumn χ u))
    (fun i => Lp.memLp (f i)) (cutColumn_gradient χ u g weak) (expCut_mem Z χ u) mem).2
  refine weakGradient_congr_ae w (expCut_mem Z χ u).coeFn_toLp.symm ?_
  intro i
  let A := oneHoleAxisDir Z i (cuspSourceColumn Z χ u)
  let B := cuspSourceColumn Z (cutDeriv i χ) u
  let C := cuspSourceColumn Z χ (g i)
  apply EventuallyEq.symm
  filter_upwards [Lp.coeFn_add A (B+C),Lp.coeFn_add B C,oneHole_axis_dir_ae Z i
    (cuspSourceColumn Z χ u),(expCut_mem Z χ u).coeFn_toLp,
    (expCut_mem Z (cutDeriv i χ) u).coeFn_toLp,(expCut_mem Z χ (g i)).coeFn_toLp,
    Lp.coeFn_add (cutColumn (cutDeriv i χ) u) (cutColumn χ (g i))] with x a b k v y z r
  change (A+(B+C) : Column 3 H) x =
    (Z*cuspDirection i x) • (cuspGauge Z x • cutColumn χ u x) + cuspGauge Z x • f i x
  change A x = (Z*cuspDirection i x) • cuspSourceColumn Z χ u x at k
  change cuspSourceColumn Z χ u x = _ at v
  change B x = _ at y
  change C x = _ at z
  unfold f
  rw [a,Pi.add_apply,b,Pi.add_apply,k,v,y,z,r,Pi.add_apply,smul_add]

def oneHoleGaugeFirstCost (Z R D B : ℝ) : ℝ :=
  let V := Real.exp (|Z| * R)*D*B
  |Z| * V + (V+V)

private theorem gauge_first (Z : ℝ) (χ : Cutoff 3) {R D B : ℝ}
    (sub : tsupport (⇑χ) ⊆ ball 0 R) (cap : ∀ x, |χ x| ≤ D)
    (dcap : ∀ i x, |cutDeriv i χ x| ≤ D)
    (u : Column 3 H) (g : Fin 3 → Column 3 H) (mass : ‖u‖ ≤ B) (first : ∀ i, ‖g i‖ ≤ B)
    (i : Fin 3) : ‖gaugeRow Z χ u g i‖ ≤ oneHoleGaugeFirstCost Z R D B := by
  have cost := gauge_le Z χ sub cap u mass
  have sub' : tsupport (⇑(cutDeriv i χ)) ⊆ ball 0 R :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans sub
  let V := Real.exp (|Z| * R) * D * B
  have radial : ‖oneHoleAxisDir Z i (cuspSourceColumn Z χ u)‖ ≤ |Z| * V :=
    (oneHole_axis_dir_le Z i _).trans (mul_le_mul_of_nonneg_left cost (abs_nonneg Z))
  have rest : ‖cuspSourceColumn Z (cutDeriv i χ) u + cuspSourceColumn Z χ (g i)‖ ≤ V+V :=
    (norm_add_le _ _).trans (add_le_add (gauge_le Z (cutDeriv i χ) sub' (dcap i) u mass)
      (gauge_le Z χ sub cap (g i) (first i)))
  unfold gaugeRow
  exact (norm_add_le _ _).trans (add_le_add radial rest)

def oneHoleGaugeTwoCost (Z R D B : ℝ) : ℝ :=
  let T := oneHoleGaugeFirstCost Z R D B
  max (Real.exp (|Z| * R)*D*B) (max T (oneHolePoleCoordCost Z T + (T+T)))

theorem oneHole_axis_gauge_two (Z : ℝ) (χ : Cutoff 3) {R D B : ℝ}
    (sub : tsupport (⇑χ) ⊆ ball 0 R) (cap : OneHoleCutBudget χ D)
    {u : Column 3 H} (paid : OneHolePhysicalTwo u B) :
    OneHolePhysicalTwo (cuspSourceColumn Z χ u) (oneHoleGaugeTwoCost Z R D B) := by
  obtain ⟨g,p,w,d,h,b,c⟩ := paid
  let T := oneHoleGaugeFirstCost Z R D B
  have fst := gauge_first Z χ sub cap.1 cap.2.1 u g h b
  have src : OneHoleGradient (cuspSourceColumn Z χ u) T := ⟨_,gauge_weak Z χ u g w,fst⟩
  have nextRow (i : Fin 3) : OneHoleGradient (gaugeRow Z χ u g i)
      (oneHolePoleCoordCost Z T + (T+T)) := by
    have inside : tsupport (⇑(cutDeriv i χ)) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans sub
    exact oneHole_gradient_add (oneHole_axis_dir_gradient Z i src) (oneHole_gradient_add
      ⟨_,gauge_weak Z _ u g w,gauge_first Z _ inside (cap.2.1 i) (cap.2.2 i) u g h b⟩
      ⟨_,gauge_weak Z χ (g i) (p i) (d i),gauge_first Z χ sub cap.1 cap.2.1 (g i) (p i) (b i) (c i)⟩)
  unfold OneHoleGradient at nextRow
  choose r dr cr using nextRow
  let V := Real.exp (|Z| * R) * D * B
  let U := oneHolePoleCoordCost Z T + (T+T)
  have upper : max T U ≤ oneHoleGaugeTwoCost Z R D B := le_max_right V (max T U)
  exact ⟨gaugeRow Z χ u g,r,gauge_weak Z χ u g w,dr,
    (gauge_le Z χ sub cap.1 u h).trans (le_max_left V (max T U)),
    fun i => (fst i).trans ((le_max_left T U).trans upper),
    fun i j => (cr i j).trans ((le_max_right T U).trans upper)⟩

end ThermalCrystals.Ground.LiftRegularity

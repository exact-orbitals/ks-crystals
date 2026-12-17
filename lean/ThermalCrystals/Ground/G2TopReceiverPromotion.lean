import ThermalCrystals.Ground.G2TopReceiverJoin
import ThermalCrystals.Ground.G2TopCommonJet
import ThermalCrystals.Ground.G2TopShellRatesBudget
import ThermalCrystals.Ground.G2TopJointTest

/-! # Promote the coupled lower receiver rows to the target dimension -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open DyadicAssembly
open private G2Top.sum_receiver_jet G2Top.scale_receiver_jet
  from ThermalCrystals.Ground.G2TopReceiverAngular

namespace G2Top

/-- Lower action handoff, before the change of dimension or exponential.
Each receiver derivative has two readings of the same profile. The shell
cost and the first-lift cost may come from different observation radii. -/
def LowerRows {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (k : ℕ) (r s ε : ℝ) (BT BL : Fin k → ℝ) (slot : Fin k → ℝ → Phys → K) : Prop :=
  let ν := (volume : Measure Phys).restrict (ball 0 s)
  let H := Lp K 2 ν
  ∃ L : Fin k → List (Fin 3) → ℝ → Phys → K,
    (∀ e : Fin k, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
      IsHilbertSobolevJetOn (ball 0 s) 2 (fun v => L e v t) ∧
      ∀ᵐ y ∂ν, L e [] t y = slot e t y) ∧
    ∀ v : List (Fin 3), v.length ≤ 2 → ∀ e : Fin k,
      ∃ u : ℕ → ℝ → H, ∃ J : List (Fin (2*e.val+3)) → PartialWaveSpace e.val → H,
        G2TopShellRows e.val (2*k+1) r (BT e) (-ε) u ∧
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r → ∀ᵐ y ∂ν,
          u 0 (Real.log t) y = L e v t y) ∧
        IsHilbertSobolevJetOn (ball 0 r) (e.val+3) J ∧
        localJetNormSq (ball 0 r) J (e.val+3) ≤ (BL e)^2 ∧
        ∀ᵐ X ∂(volume : Measure (PartialWaveSpace e.val)).restrict (ball 0 r),
          ∀ᵐ y ∂ν, J [] X y = L e v ‖X‖ y

private theorem radius_read (d : ℕ) {r : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r → P t) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)).restrict (ball 0 r), P ‖X‖ := by
  filter_upwards [ae_restrict_of_ae (ae_norm_of_ae (volume : Measure (PartialWaveSpace d))
    (P := fun t => t < r → P t) h),ae_restrict_mem measurableSet_ball] with x hx hx'
  exact hx (mem_ball_zero_iff.mp hx')

private theorem zero_shell {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k : ℕ) (r ε : ℝ) :
    G2TopShellRows k (k+2) r 0 (1-ε) (fun _ _ => (0 : H)) := by
  constructor
  · intro i hi φ hd hc hs
    simp
  · intro i hi t ht htr S
    exact ⟨MemLp.zero',by simp⟩

private theorem order_index {n p : ℕ} {w : List (Fin n)} (hw : w.length = p) :
    ∃ i : Fin p → Fin n, List.ofFn i = w := by
  subst p
  exact ⟨w.get,List.ofFn_get w⟩

/-- The promoted lower tower pays the last X row for every receiver word.
The estimate precedes the Hilbert space and covers the empty lower sum. -/
theorem promote_lower (k : ℕ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε' : ε < 1/2)
    (μ BT BL : Fin k → ℝ) (hT : ∀ e, 0 ≤ BT e) (hL : ∀ e, 0 ≤ BL e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (s : ℝ)
      (slot : Fin k → ℝ → Phys → K), LowerRows k r s ε BT BL slot →
      ReceiverRows k r s A (fun x y => ∑ e, Real.exp (μ e * ‖x‖) • slot e ‖x‖ y) := by
  classical
  choose D hD word using fun i : Fin (k+2) → Fin (2*k+3) =>
    g2_top_shellRates_budget.{0} k hε hε' hr (List.ofFn i) (by simp) μ 0 BT BL le_rfl hT hL
  let M := ∑ i, D i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hD i
  refine ⟨((2*k+3 : ℕ) : ℝ)^(k+2) * M,by positivity,?_⟩
  intro K _ _ _ _ s slot rows
  letI : InnerProductSpace ℝ K := InnerProductSpace.complexToReal
  letI : IsScalarTower ℝ ℂ K := ⟨fun a b z => mul_smul (a : ℂ) b z⟩
  let ν := (volume : Measure Phys).restrict (ball 0 s)
  let H := Lp K 2 ν
  let X := ball (0 : PartialWaveSpace k) r
  obtain ⟨L,hjet,pay⟩ := rows
  let P := fun v (x : PartialWaveSpace k) y => ∑ e, Real.exp (μ e * ‖x‖) • L e v ‖x‖ y
  have onX := ae_all_iff.mpr fun e : Fin k => radius_read k (hjet e)
  refine ⟨P,?_,?_,?_⟩
  · filter_upwards [onX] with x hx
    exact G2Top.sum_receiver_jet (f := fun e v y => Real.exp (μ e * ‖x‖) • L e v ‖x‖ y)
      (fun e => G2Top.scale_receiver_jet (hx e).1 _)
  · filter_upwards [onX] with x hx
    filter_upwards [ae_all_iff.mpr (fun e => (hx e).2)] with y hy
    exact Finset.sum_congr rfl fun e _ => congrArg (Real.exp (μ e * ‖x‖) • ·) (hy e)
  intro v hv
  choose u J hu hu₀ hJ hcost hJ₀ using pay v hv
  have hmatch (e : Fin k) : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace e.val)).restrict (ball 0 r),
      J e [] x = u e 0 (Real.log ‖x‖) := by
    filter_upwards [hJ₀ e,radius_read e.val (hu₀ e)] with x hx hy
    apply Lp.ext
    filter_upwards [hx,hy] with y he he'
    exact he.trans he'.symm
  have perWord (w : List (Fin (2*k+3))) (hw : w.length = k+2) :
      ∃ G : List (Fin (2*k+3)) → PartialWaveSpace k → H,
        IsHilbertSobolevJetOn X (k+2) G ∧
        (∀ᵐ x ∂volume.restrict X, ∀ᵐ y ∂ν, G [] x y = P v x y) ∧
        (∫ x in X, ‖G w x‖^2) ≤ M := by
    obtain ⟨i,rfl⟩ := order_index hw
    obtain ⟨G,hG,base,cost⟩ := word i H (fun _ _ => 0) u J (zero_shell k r ε) hu
      (fun e => ⟨hJ e,hcost e,hmatch e⟩)
    refine ⟨G,hG,?_,cost.trans (Finset.single_le_sum (f := D) (fun j _ => hD j)
      (Finset.mem_univ i))⟩
    have hp : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)), 0 < ‖x‖ :=
      ae_norm_of_ae _ (P := fun t => 0 < t) (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ae_restrict_of_ae hp,ae_all_iff.mpr (fun e => radius_read k (hu₀ e))]
      with x hx hu'
    let A := fun e => Real.exp (μ e * ‖x‖)
    let V := fun e => u e 0 (Real.log ‖x‖)
    let T := fun e => (A e • V e : H)
    have hb : G [] x = ∑ e, T e := by simpa only [zero_add] using base x hx
    rw [hb]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ T,
      ae_all_iff.mpr (fun e => Lp.coeFn_smul (A e) (V e)),ae_all_iff.mpr hu'] with y hsum hsm hy
    rw [hsum]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (hsm e).trans (congrArg (A e • ·) (hy e))
  obtain ⟨G,hG,hbase,hbound⟩ := g2_top_common_jet (k := k) (ν := ν) (P v) perWord
  obtain ⟨F,hF,_,hread,_⟩ := g2_top_joint_row (hG.memLp [] (Nat.zero_le _))
  refine ⟨F,hF,?_,fun w hw => g2_top_joint_test hG hbound hF hread w hw⟩
  filter_upwards [hbase,hread] with x hx hx'
  exact hx'.symm.trans hx

end G2Top
end ThermalCrystals.Ground

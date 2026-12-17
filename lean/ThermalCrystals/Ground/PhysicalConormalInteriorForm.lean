import ThermalCrystals.Ground.PhysicalConormalFamily
import ThermalCrystals.Ground.GenericConormalInteriorStep

/-! # The all-order full form of the physical conormal interior chart -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.AngularChartDomain.Mask.ChartForm
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n k m : ℕ} {G : AngularChartDomain F Q H n} {J : G.Mask} {U O : Set Phys} {σ C₁ C₂ : ℝ}

/-- Restrict every primitive of a chart to the inner region, retaining the
identical physical actions and finite-system derivative operators. -/
def restrict (A : J.ChartForm U k m σ C₁ C₂) (subset : O⊆U) : J.ChartForm O k m σ C₁ C₂ where
  frozen := A.frozen
  spec := A.spec
  pair := A.pair
  spec_smooth f h := (A.spec_smooth f h).mono subset
  pair_smooth f h := (A.pair_smooth f h).mono subset
  spec_bound j hj x hx := A.spec_bound j hj x (subset hx)
  pair_bound j hj x hx := A.pair_bound j hj x (subset hx)
  multiply x hx := A.multiply x (subset hx)
  derivative := A.derivative
  ims x hx := A.ims x (subset hx)
  coercive x hx := A.coercive x (subset hx)

omit [CompleteSpace F] [CompleteSpace Q] in
private theorem smooth_full (A : J.ChartForm U k m σ C₁ C₂) (f h : F) :
    ContDiffOn ℝ k (fun x => A.full x f h) U :=
  contDiffOn_const.add ((A.spec_smooth (G.spectator f) (G.spectator h)).add (A.pair_smooth _ _))

omit [CompleteSpace F] [CompleteSpace Q] in
private theorem jet_full (A : J.ChartForm U k m σ C₁ C₂) (ho : IsOpen U) :
    ∃ c : ℝ, 0≤c ∧ ∀ j≤k, ∀ x∈U, ∀ f h : F, ‖iteratedFDeriv ℝ j (fun z => A.full z f h) x‖≤c*‖f‖*‖h‖ := by
  let c := ‖A.frozen‖+|C₁|+|C₂|
  have hc : 0≤c := by dsimp [c]; positivity
  refine ⟨c*‖G.spectator‖^2,by positivity,?_⟩
  intro j hj x hx f h
  let p := G.spectator f
  let q := G.spectator h
  have down : c*‖p‖*‖q‖≤c*‖G.spectator‖^2*‖f‖*‖h‖ := calc
    _ ≤ c*(‖G.spectator‖*‖f‖)*(‖G.spectator‖*‖h‖) := by
      gcongr <;> apply G.spectator.le_opNorm
    _ = _ := by ring
  apply le_trans _ down
  have s := A.spec_bound j hj x hx p q
  have t := A.pair_bound j hj x hx p q
  cases j with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at *
    exact (A.bounded x hx p q).trans (by dsimp [c]; gcongr <;> apply le_abs_self)
  | succ j =>
    have ls := ((A.spec_smooth p q x hx).contDiffAt (ho.mem_nhds hx)).of_le (by exact_mod_cast hj : ((j+1:ℕ) : WithTop ℕ∞)≤k)
    have lt := ((A.pair_smooth p q x hx).contDiffAt (ho.mem_nhds hx)).of_le (by exact_mod_cast hj : ((j+1:ℕ) : WithTop ℕ∞)≤k)
    change ‖iteratedFDeriv ℝ (j+1) ((fun _ : Phys => A.frozen p q)+((fun z => A.spec z p q)+(fun z => A.pair z p q))) x‖ ≤ _
    rw [iteratedFDeriv_add_apply (f:=fun _ : Phys => A.frozen p q)
      (g:=(fun z => A.spec z p q)+(fun z => A.pair z p q)) contDiffAt_const (ls.add lt),
      iteratedFDeriv_add_apply ls lt,iteratedFDeriv_succ_const,Pi.zero_apply,zero_add]
    apply (norm_add_le _ _).trans
    calc _ ≤ C₁*‖p‖*‖q‖+C₂*‖p‖*‖q‖ := add_le_add s t
         _ ≤ c*‖p‖*‖q‖ := by
           rw [←add_mul,←add_mul]
           gcongr
           dsimp [c]
           linarith [le_abs_self C₁,le_abs_self C₂,norm_nonneg A.frozen]

/-- Finite charts that measure the same complete physical action define one
smooth conormal form with bounds for each finite jet. -/
def commonFull {C B : ℕ → ℝ} (ho : IsOpen U) (A : ∀ k, J.ChartForm U k m σ (C k) (B k))
    (same : ∀ k, ∀ x∈U, (A k).full x=(A 0).full x) : ConormalChartForm F U where
  val := (A 0).full
  smooth f h := contDiffOn_infty.mpr (fun k => (smooth_full (A k) f h).congr
    (fun x hx => congrArg (fun T : F →L⋆[ℂ] F →L[ℂ] ℂ => T f h) (same k x hx).symm))
  bound k := by
    obtain ⟨c,hc,cap⟩ := jet_full (A k) ho
    refine ⟨c,hc,fun j hj x hx f h => ?_⟩
    have eq : (fun z => (A 0).full z f h) =ᶠ[𝓝 x] (fun z => (A k).full z f h) :=
      Filter.mem_of_superset (ho.mem_nhds hx) (fun z hz => congrArg (fun T : F →L⋆[ℂ] F →L[ℂ] ℂ => T f h) (same k z hz).symm)
    rw [(eq.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    exact cap j hj x hx f h

end ThermalCrystals.Ground.ColumnEngine.AngularChartDomain.Mask.ChartForm

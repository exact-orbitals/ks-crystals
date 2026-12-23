module

public import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordCut
public import ThermalCrystals.Ground.TwoHoleShellRatesRadialCutoff

/-! # The commutator with a cutoff coordinate

Where the radial cutoff `τ` is one, the commutator of `½Δ` with `xᵢ τ` acts on a column as the
derivative `∂ᵢ`. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- A radial pad, supported strictly inside the tested ball. -/
theorem oneHole_regular_pad (n : ℕ) {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < R) :
    ∃ ψ : Cutoff n, tsupport (⇑ψ) ⊆ ball 0 R ∧
      (∀ x ∈ ball (0 : Euclid n) a, ⇑ψ =ᶠ[𝓝 x] fun _ => 1) ∧
      ∃ p : ℝ → ℝ, ∀ x, ψ x = p ‖x‖ := by
  let ψ : Cutoff n := ⟨ShellRates.radialCutoff ha hab,ShellRates.radialCutoff_contDiff ha hab,
    ShellRates.radialCutoff_hasCompactSupport ha hab,fun _ _ => trivial⟩
  refine ⟨ψ,(ShellRates.radialCutoff_tsupport (n := n) ha hab).trans (closedBall_subset_ball hb),?_,
    (fun r => ShellRates.radialBump ha hab (r^2)),fun _ => rfl⟩
  exact fun x hx => ShellRates.radialCutoff_eventually_one ha hab (mem_ball_zero_iff.mp hx)

/-- The first order error of the kinetic operator with a cutoff. -/
def oneHoleCutError (χ : Cutoff 3) (V : Column 3 H) (g : Fin 3 → Column 3 H) :=
  ∑ j, (cutColumn (cutDeriv j χ) (g j) +
    (1/2 : ℝ) • cutColumn (cutDeriv j (cutDeriv j χ)) V)

private theorem plateau_deriv (i j : Fin 3) (τ : Cutoff 3) (x : Phys)
    (flat : ⇑τ =ᶠ[𝓝 x] fun _ => 1) :
    let θ := oneHoleCoordCut τ i
    cutDeriv j θ x = (EuclideanSpace.single j (1:ℝ)) i ∧
      cutDeriv j (cutDeriv j θ) x = 0 := by
  intro θ
  let e := EuclideanSpace.single j (1:ℝ)
  let p := (EuclideanSpace.proj i : Phys →L[ℝ] ℝ)
  have near : ⇑θ =ᶠ[𝓝 x] ⇑p := by
    filter_upwards [flat] with y h
    change τ y * y i = y i
    rw [h,one_mul]
  have d : ⇑(cutDeriv j θ) =ᶠ[𝓝 x] fun _ => p e := by
    filter_upwards [eventually_eventually_nhds.mpr near] with y hy
    have eq : ⇑θ =ᶠ[𝓝 y] ⇑p := hy
    change fderiv ℝ θ y e = p e
    rw [eq.fderiv_eq,p.hasFDerivAt.fderiv]
  refine ⟨d.eq_of_nhds,?_⟩
  change fderiv ℝ (cutDeriv j θ) x e = 0
  rw [d.fderiv_eq]
  simp

omit [TopologicalSpace.SeparableSpace H] in
omit [CompleteSpace H] in
theorem plateau_error (i : Fin 3) (χ τ : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), ⇑τ =ᶠ[𝓝 x] fun _ => 1)
    (V : Column 3 H) (g : Fin 3 → Column 3 H) :
    cutColumn χ (oneHoleCutError (oneHoleCoordCut τ i) V g) = cutColumn χ (g i) := by
  let θ := oneHoleCoordCut τ i
  let u := fun j => cutColumn (cutDeriv j θ) (g j) +
    (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j θ)) V
  have read (j : Fin 3) : ∀ᵐ x ∂volume, x ∈ tsupport (⇑χ) →
      u j x = (EuclideanSpace.single j (1:ℝ)) i • g j x := by
    let a := cutColumn (cutDeriv j θ) (g j)
    let b := cutColumn (cutDeriv j (cutDeriv j θ)) V
    filter_upwards [Lp.coeFn_add a ((1/2:ℝ) • b),Lp.coeFn_smul (1/2:ℝ) b,
      cutColumn_ae (cutDeriv j θ) (g j),cutColumn_ae (cutDeriv j (cutDeriv j θ)) V]
      with x p q r s hx
    obtain ⟨one,two⟩ := plateau_deriv i j τ x (flat x hx)
    change (a + (1/2:ℝ) • b) x = _
    rw [p,Pi.add_apply,q,Pi.smul_apply]
    unfold a b
    rw [r,s,one,two,zero_smul,smul_zero,add_zero]
  change cutColumn χ (∑ j, u j) = _
  apply Lp.ext
  filter_upwards [cutColumn_ae χ (∑ j, u j),cutColumn_ae χ (g i),
    Lp.coeFn_fun_finsetSum Finset.univ u,ae_all_iff.mpr read] with x a b c d
  rw [a,b,c]
  by_cases hx : x ∈ tsupport (⇑χ)
  · simp [fun j => d j hx,EuclideanSpace.single,PiLp.single_apply,ite_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]

end ThermalCrystals.Ground.LiftRegularity

import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordCommutator
import ThermalCrystals.Ground.OneHoleJetLiftRegularRadial

/-! # Separating the coordinate derivative from the radial collar

On the support of χ the outer pad τ is identically one. Write the
commutator of xᵢχ as that of χ acting on xᵢτV, plus χ∂ᵢV. Thus the
whole collar uses the already available coordinate column.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private free_test_ext from ThermalCrystals.Ground.OneHoleJetLiftLocalTailCommutator
open private raw_id from ThermalCrystals.Ground.OneHoleJetLiftModeTrace
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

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

private theorem plateau_error (i : Fin 3) (χ τ : Cutoff 3)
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

/-- Exact splitting, requiring only the original weak gradient. -/
theorem oneHole_plateau_split (i : Fin 3) (χ τ : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), ⇑τ =ᶠ[𝓝 x] fun _ => 1)
    (V : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN V (fun j => g j)) :
    let θ := oneHoleCoordCut τ i
    let d := fun j => cutColumn (cutDeriv j θ) V + cutColumn θ (g j)
    oneHoleCutError (oneHoleCoordCut χ i) V g =
      oneHoleCutError χ (cutColumn θ V) d + cutColumn χ (g i) := by
  intro θ d
  let φ := oneHoleCoordCut χ i
  let I := (ContinuousLinearMap.id ℂ H).restrictScalars ℝ
  let w := energyOf I V g (by rw [show I.compLpL 2 volume V = V from raw_id V]; exact weak)
  have wv : energyValue I w = V := raw_id V
  have wg (j) : energyGradient I j w = g j := gradient_rowsOf V g j
  have eq (a : Column 3 H) : cutColumn χ (cutColumn θ a) = cutColumn φ a := by
    apply Lp.ext
    filter_upwards [cutColumn_ae χ (cutColumn θ a),cutColumn_ae θ a,cutColumn_ae φ a]
      with x e f r
    rw [e,f,r]
    change χ x • ((τ x * x i) • a x) = (χ x * x i) • a x
    by_cases hx : x ∈ tsupport (⇑χ)
    · rw [(flat x hx).eq_of_nhds,one_mul,smul_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_mul,zero_smul]
  have rev (a : Column 3 H) : cutColumn θ (cutColumn χ a) = cutColumn φ a := by
    rw [← eq]
    apply Lp.ext
    filter_upwards [cutColumn_ae χ (cutColumn θ a),cutColumn_ae θ (cutColumn χ a),
      cutColumn_ae θ a,cutColumn_ae χ a] with x e f r s
    rw [e,f,r,s,smul_comm]
  have join (ψ ρ : Cutoff 3) (he : ∀ a : Column 3 H, cutColumn ψ (cutColumn ρ a) = cutColumn φ a)
      (v : energyGraph 3 I) : cutEnergy I ψ (cutEnergy I ρ v) = cutEnergy I φ v := by
    apply energyValue_injective I (fun _ _ h => h)
    rw [cutEnergy_value,cutEnergy_value,cutEnergy_value,he]
  have law : chartError I φ w = chartError I χ (cutEnergy I θ w) +
      cutColumn χ (chartError I θ w) := by
    apply free_test_ext
    intro z
    have a := chart_energy_commutator I χ (cutEnergy I θ w) z
    have b := chart_energy_commutator I θ w (cutEnergy I χ z)
    rw [join χ θ eq] at a
    rw [join θ χ rev,cutEnergy_value] at b
    -- The tested pairing is the L² real inner product.
    rw [@inner_add_left ℝ _ _ _ MeasureTheory.L2.innerProductSpace,cutColumn_symmetric]
    linarith only [a,b,chart_energy_commutator I φ w z]
  rw [← plateau_error i χ τ flat V g]
  simpa only [chartError,oneHoleCutError,cutEnergy_gradient,cutEnergy_value,wv,wg,φ,θ,d] using law

end ThermalCrystals.Ground.LiftRegularity

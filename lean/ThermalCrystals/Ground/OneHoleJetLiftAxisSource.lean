import ThermalCrystals.Ground.OneHoleJetLiftAxisDirection
import ThermalCrystals.Ground.OneHoleJetLiftDoubleCut
import ThermalCrystals.Ground.OneHoleJetLiftPairRows
import ThermalCrystals.Ground.OneHoleJetLiftRegularCut

/-! # Two physical differences with a coordinate weight

Use the Hessian of the *whole* coordinate-cut source. The derivative of
the weaker IMS column is cut only after constructing its own third row.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

def oneHoleAxisSourceCost (Z D B N S : ℝ) : ℝ :=
  let Q := 4*D*B
  let U := |Z| * oneHoleAxisDirectionCost (D*B+D*B) Q
  let n := ((3 : ℕ) : ℝ)
  ((S + N*Q) + 1*(n*U) + |Z^2/2| * Q) + n*(Q+(1/2)*Q)

def oneHoleAxisCost (Z D B N S C Y E X : ℝ) : ℝ :=
  Real.sqrt (4 * ((oneHoleAxisSourceCost Z D B N S)^2 + C * (4*D*Y+4*D*Y)^2)) + 17*E*X

private theorem axis_derivative_cut (φ : Cutoff 3) {D B : ℝ} (cap : OneHoleCutBudget φ D)
    (u : Column 3 H) (g : Fin 3 → Column 3 H) (h : HasHilbertWeakGradientN u (fun k => g k))
    (m : ‖u‖ ≤ B) (b : ∀ k, ‖g k‖ ≤ B) (third : ∀ k, OneHoleGradient (g k) B) :
    OneHoleHessian (cutColumn φ u) (4*D*B) := by
  unfold OneHoleGradient at third
  choose p w bd using third
  exact oneHole_hessian_cut φ cap u g p h w m b bd

theorem oneHole_axis_source (I : F →L[ℝ] H) (w : energyGraph 3 I) (K : H →L[ℝ] H)
    (Z t : ℝ) (A V : Column 3 H) (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    {U : Set Phys} (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (energyValue I w x))
    (weak : HasHilbertWeakGradientN V (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    {D B S N : ℝ} (mass : ‖V‖ ≤ B) (bg : ∀ i, ‖g i‖ ≤ B) (bp : ∀ i j, ‖p i j‖ ≤ B)
    (third : ∀ i j, OneHoleGradient (p i j) B) (ht : |t| ≤ N)
    (ζ : Cutoff 3) (j : Fin 3) (cap : OneHoleCutBudget ζ D)
    (axis : OneHoleRegularCut (oneHoleCoordCut ζ j) D)
    (inside : tsupport (⇑(oneHoleCoordCut ζ j)) ⊆ U)
    (src : OneHoleHessian (tagMaskedColumn (oneHoleCoordCut ζ j) K (A - t • energyValue I w)) S) :
    let φ := oneHoleCoordCut ζ j
    OneHoleHessian (K.compLpL 2 volume
      (cutColumn φ (originalDriftForcing I Z (⇑A) w) - chartError I φ w))
      (oneHoleAxisSourceCost Z D B N S) := by
  intro φ
  have val := oneHole_hessian_cut φ axis.cap V g p weak grad mass bg bp
  rw [oneHole_axis_source_split I w K Z t A V g same weak φ inside]
  refine oneHole_hessian_sub (oneHole_hessian_add (oneHole_hessian_add
    (oneHole_hessian_add src (oneHole_hessian_smul val ht))
    (oneHole_hessian_smul (oneHole_hessian_sum _ ?_) (by norm_num : |(-1:ℝ)| ≤ 1)))
    (oneHole_hessian_smul val (le_refl _))) (oneHole_hessian_sum _ ?_)
  · intro i
    exact oneHole_axis_direction Z i j ζ cap axis.cap (g i) (p i) (grad i) (bg i) (bp i) (third i)
  · intro i
    exact oneHole_hessian_add
      (axis_derivative_cut _ (axis.first i) (g i) (p i) (grad i) (bg i) (bp i) (third i))
      (oneHole_hessian_smul (oneHole_hessian_cut _ (axis.second i i) V g p weak grad mass bg bp)
        (by norm_num : |(1/2:ℝ)| ≤ 1/2))

private theorem plateau_axis (ζ χ : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ), ζ x = 1)
    (K : H →L[ℝ] H) (v : Column 3 H) (j : Fin 3) :
    tagMaskedColumn (oneHoleCoordCut χ j) K v =
      cutColumn (oneHoleCoordCut ζ j) (tagMaskedColumn χ K v) := by
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae (oneHoleCoordCut χ j) K v,
    cutColumn_ae (oneHoleCoordCut ζ j) (tagMaskedColumn χ K v),tagMaskedColumn_ae χ K v]
    with x a b c
  rw [a,b,c,smul_smul]
  change (χ x * x j) • K (v x) = (ζ x * x j * χ x) • K (v x)
  by_cases hx : x ∈ tsupport (⇑χ)
  · rw [flat x hx,one_mul,mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,mul_zero]

/-- The column with the extra count has its own three-derivative bound Y.
The two unscaled IMS Hessian terms cost 4DY each. The plateau
identity applies to the input of the equation before either difference. -/
theorem oneHole_axis_paid_coord (I : F →L[ℝ] H) (inj : Function.Injective I) (D₀ : F → Prop)
    (w : energyGraph 3 I) (A : Column 3 H) (U : Set Phys) (Z t : ℝ)
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D₀ (energyTransverse I θ x)) →
        EnergyEquationAt I w θ (originalDriftForcing I Z (⇑A) w) 0)
    (L : F →L[ℝ] F) (K J : H →L[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (compat : I.comp L = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖L f‖^2 ≤ inner ℝ f (L (L f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D₀ (L (L f)))
    (V W : Column 3 H)
    (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (energyValue I w x))
    (loss : ∀ᵐ x ∂volume, x ∈ U → W x = J (energyValue I w x))
    {D B S N Y E X : ℝ} (col : OneHolePhysicalThree V B) (err : OneHolePhysicalThree W Y)
    (ht : |t| ≤ N) (χ ζ : Cutoff 3) (flat : ∀ x ∈ tsupport (⇑χ), ζ x = 1)
    (j : Fin 3) (cap : OneHoleCutBudget χ D)
    (axis : OneHoleRegularCut (oneHoleCoordCut χ j) D)
    (outer : OneHoleRegularCut (oneHoleCoordCut ζ j) E)
    (inside : tsupport (⇑(oneHoleCoordCut χ j)) ⊆ U)
    (src : OneHoleHessian (tagMaskedColumn (oneHoleCoordCut χ j) K (A - t • energyValue I w)) S)
    (cut : OneHolePhysicalThree (tagMaskedColumn χ K (energyValue I w)) X)
    (p : Fin 3 → Fin 3 → Column 3 H)
    (hp : OneHoleHessianRows (tagMaskedColumn χ K (energyValue I w)) p)
    (a b i k : Fin 3) (s h : ℝ) :
    ‖cutColumn (oneHoleCoordCut ζ j) (oneHoleDouble i k s h (p a b))‖ ≤
      oneHoleAxisCost Z D B N S C Y E X := by
  let φ := oneHoleCoordCut χ j
  have law := oneHole_double_energy I inj D₀ w _ U base L K J hC compat sym ims range φ inside
  rw [plateau_axis ζ χ flat K _ j,oneHole_coord_match J _ W loss φ inside] at law
  obtain ⟨g,z,weak,grad,mass,bg,bp,third⟩ := col
  have pay := oneHole_axis_source I w K Z t A V g z same weak grad mass bg bp third ht
    χ j cap axis inside src
  obtain ⟨y,r,h₀,h₁,m,c,d,e⟩ := err
  let l := fun u => cutColumn (cutDeriv u φ) W + cutColumn φ (y u)
  have hl : OneHoleHessian (l a) (4*D*Y+4*D*Y) :=
    oneHole_hessian_add (oneHole_hessian_cut _ (axis.first a) W y r h₀ h₁ m c d)
      (axis_derivative_cut φ axis.cap (y a) (r a) (h₁ a) (c a) (d a) (e a))
  obtain ⟨u,q,du,dq,bu,cu,bq,cq⟩ := cut
  obtain ⟨f,df,dp⟩ := hp
  have same₁ : f a = u a := tendsto_nhds_unique
    (difference_tendsto _ _ df a) (difference_tendsto _ _ du a)
  have da := dp a
  rw [same₁] at da
  have same₂ : p a b = q a b := tendsto_nhds_unique
    (difference_tendsto _ _ da b) (difference_tendsto _ _ (dq a) b)
  rw [same₂]
  exact oneHole_double_coord I hC _ outer.cap outer.first outer.second _ _ _ law u l q du dq
    (cutColumn_gradient φ W y h₀) bu cu bq cq a b pay hl i k s h

end ThermalCrystals.Ground.LiftRegularity

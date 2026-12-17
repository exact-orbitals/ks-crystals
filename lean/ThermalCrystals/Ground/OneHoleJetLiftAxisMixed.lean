import ThermalCrystals.Ground.OneHoleJetLiftAxisData

/-! # Mixed third derivatives in the unprojected gauged equation -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private coordinate_mixed from ThermalCrystals.Ground.OneHoleJetLiftCoordinate
open private match_grad from ThermalCrystals.Ground.OneHoleJetLiftCoordinateCut
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {T : ℝ}

def OneHolePhysicalThree (V : Column 3 H) (B : ℝ) : Prop :=
  ∃ (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H),
    HasHilbertWeakGradientN V (fun i => g i) ∧
    (∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) ∧
    ‖V‖ ≤ B ∧ (∀ i, ‖g i‖ ≤ B) ∧ (∀ i j, ‖p i j‖ ≤ B) ∧
    ∀ i j, OneHoleGradient (p i j) B

/-- Read all occurrences of the gauged drift in the padded physical
representative, including the gradient in the cutoff commutator. -/
theorem oneHole_axis_source_split (I : F →L[ℝ] H) (w : energyGraph 3 I) (K : H →L[ℝ] H)
    (Z t : ℝ) (A V : Column 3 H) (g : Fin 3 → Column 3 H)
    {U : Set Phys} (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (energyValue I w x))
    (weak : HasHilbertWeakGradientN V (fun i => g i)) (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ U) :
    let P := tagMaskedColumn φ K (A - t • energyValue I w)
    let G := originalDriftForcing I Z (⇑A) w
    K.compLpL 2 volume (cutColumn φ G - chartError I φ w) =
      ((P + t • cutColumn φ V) + (-1:ℝ) • (∑ j, oneHoleAxisDir Z j (cutColumn φ (g j))) +
        (Z^2/2) • cutColumn φ V) -
      ∑ j, (cutColumn (cutDeriv j φ) (g j) +
        (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) V) := by
  intro P G
  have ds (ψ : Cutoff 3) (sub : tsupport (⇑ψ) ⊆ U) (j : Fin 3) :
      tsupport (⇑(cutDeriv j ψ)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1:ℝ))).trans sub
  have chart : K.compLpL 2 volume (chartError I φ w) =
      ∑ j, (cutColumn (cutDeriv j φ) (g j) +
        (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) V) := by
    simp only [chartError,map_sum,map_add,map_smul,cutColumn_compLp]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg₂ (· + ·) (match_grad I w K V g same weak _ (ds φ inside j) j)
      (congrArg (fun u => (1/2:ℝ) • u) (oneHole_coord_match K _ V same _ (ds _ (ds φ inside j) j)))
  have axis (j : Fin 3) :
      tagMaskedColumn φ K (oneHoleAxisDir Z j (energyGradient I j w)) =
        oneHoleAxisDir Z j (cutColumn φ (g j)) := by
    rw [← match_grad I w K V g same weak φ inside j]
    apply Lp.ext
    filter_upwards [tagMaskedColumn_ae φ K (oneHoleAxisDir Z j (energyGradient I j w)),
      tagMaskedColumn_ae φ K (energyGradient I j w),
      oneHole_axis_dir_ae Z j (energyGradient I j w),
      oneHole_axis_dir_ae Z j (tagMaskedColumn φ K (energyGradient I j w))] with x a b c d
    rw [a,d,c,b,map_smul,smul_comm]
  have val := oneHole_coord_match K _ V same φ inside
  have shift : tagMaskedColumn φ K A = P + t • cutColumn φ V := by
    unfold P
    rw [map_sub,map_smul,val,sub_add_cancel]
  rw [map_sub,chart,cutColumn_compLp]
  apply congrArg (fun f => f - ∑ j, (cutColumn (cutDeriv j φ) (g j) +
    (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j φ)) V))
  have eq : G = A + (-1:ℝ) • (∑ j, oneHoleAxisDir Z j (energyGradient I j w)) +
      (Z^2/2) • energyValue I w := by
    unfold G originalDriftForcing
    rw [show jetColumn (⇑A) = A by simp [jetColumn,Lp.memLp]]
    rfl
  change tagMaskedColumn φ K G = _
  simp only [eq,map_add,map_smul,map_sum,shift,val,axis]

def oneHoleAxisFirstCost (Z D B N S : ℝ) : ℝ :=
  let Q := D*B+D*B
  ((S + N*Q) + 1*(3*oneHolePoleCoordCost Z Q) + |Z^2/2| * Q) + 3*(Q+(1/2)*Q)

def oneHoleAxisThreeCost (Z D B N S C Y : ℝ) : ℝ :=
  max (D*B) (max (D*B+D*B) (max (4*D*B) (Real.sqrt 2 *
    (Real.sqrt 2 * oneHoleAxisFirstCost Z D B N S + Real.sqrt C * (4*D*Y)))))

theorem oneHole_axis_three_cut (I : F →L[ℝ] H) (D₀ : F → Prop)
    (w : energyGraph 3 I) (A : Column 3 H) (U : Set Phys) (Z t : ℝ)
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D₀ (energyTransverse I θ x)) →
        EnergyEquationAt I w θ (originalDriftForcing I Z (⇑A) w) 0)
    (L : F →L[ℝ] F) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp L = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖L f‖^2 ≤ inner ℝ f (L (L f)) + ‖(Real.sqrt C • J) (I f)‖^2)
    (range : ∀ f, D₀ (L (L f))) (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ U)
    {D B Y S N : ℝ} (cap : OneHoleCutBudget φ D)
    (first : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (V W : Column 3 H) (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (energyValue I w x))
    (loss : ∀ᵐ x ∂volume, x ∈ U → W x = J (energyValue I w x))
    (col : OneHolePhysicalTwo V B) (err : OneHolePhysicalTwo W Y) (ht : |t| ≤ N)
    (src : OneHoleGradient (tagMaskedColumn φ K (A - t • energyValue I w)) S) :
    OneHolePhysicalThree (tagMaskedColumn φ K (energyValue I w))
      (oneHoleAxisThreeCost Z D B N S C Y) := by
  obtain ⟨g,p,h,d,m,b,e⟩ := col
  obtain ⟨y,r,w₀,w₁,m₀,b₀,e₀⟩ := err
  let Q := D*B+D*B
  have val := oneHole_coord_match K _ V same φ inside
  have loss₂ : OneHoleHessian (tagMaskedColumn φ J (energyValue I w)) (4*D*Y) := by
    rw [oneHole_coord_match J _ W loss φ inside]
    exact oneHole_hessian_cut φ cap W y r w₀ w₁ m₀ b₀ e₀
  have v := oneHole_gradient_cut φ cap.1 cap.2.1 V g h m b
  have energy : OneHoleGradient (K.compLpL 2 volume
      (cutColumn φ (originalDriftForcing I Z (⇑A) w) - chartError I φ w))
      (oneHoleAxisFirstCost Z D B N S) := by
    rw [oneHole_axis_source_split I w K Z t A V g same h φ inside]
    refine oneHole_gradient_sub (oneHole_gradient_add (oneHole_gradient_add
      (oneHole_gradient_add src (oneHole_gradient_smul v ht))
      (oneHole_gradient_smul (oneHole_gradient_sum _ ?_) (by norm_num : |(-1:ℝ)| ≤ 1)))
      (oneHole_gradient_smul v (le_refl _))) (oneHole_gradient_sum _ ?_)
    · intro i
      exact oneHole_axis_dir_gradient Z i (oneHole_gradient_cut φ cap.1 cap.2.1
        (g i) (p i) (d i) (b i) (e i))
    · intro i
      exact oneHole_gradient_add
        (oneHole_gradient_cut _ (cap.2.1 i) (cap.2.2 i) _ _ (d i) (b i) (e i))
        (oneHole_gradient_smul (oneHole_gradient_cut _ (cap.2.2 i i) ((first i).2.2 i)
          V g h m b) (by norm_num : |(1/2:ℝ)| ≤ 1/2))
  have H₂ := oneHole_hessian_cut φ cap V g p h d m b e
  rw [← val] at H₂ v
  obtain ⟨a,z,wa,wz,hz⟩ := H₂
  obtain ⟨f,wf,hf⟩ := v
  have same₁ (i : Fin 3) : a i = f i := tendsto_nhds_unique
    (difference_tendsto _ _ wa i) (difference_tendsto _ _ wf i)
  refine ⟨a,z,wa,wz,?_,?_,?_,?_⟩
  · rw [val]
    exact (oneHole_cut_le _ _ cap.1 m).trans (le_max_left _ _)
  · intro i
    rw [same₁ i]
    exact (hf i).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun i j => (hz i j).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · intro i j
    obtain ⟨b',hb',bb'⟩ := coordinate_mixed I D₀ w _ U base L K J C compat sym ims range φ inside
      loss₂ energy a z wa wz i j
    exact ⟨b',hb',fun k => (bb' k).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

end ThermalCrystals.Ground.LiftRegularity

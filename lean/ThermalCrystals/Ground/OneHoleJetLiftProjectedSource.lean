import ThermalCrystals.Ground.OneHoleJetLiftProjectedStep

/-! # First derivative budget for the free projected equation

The padded Hessian controls every gauge drift and cutoff contribution
in this auxiliary equation. Only the first derivative of the projected
physical trace enters from outside. These estimates do not differentiate
the drift in the original many-body mixed equation.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private id_on_column from ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
open private gradient_rowsOf energy_norm_rows from ThermalCrystals.Ground.LiftChartEnergy
open private gradient_add gradient_smul gradient_sum from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private source_sub from ThermalCrystals.Ground.OneHoleJetLiftWeakColumns
open private compact_mass compact_grad from ThermalCrystals.Ground.OneHoleJetLiftPairCut
open private padded_rows chart_split from ThermalCrystals.Ground.OneHoleJetLiftCutSplit

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "IdH" => (ContinuousLinearMap.id ℝ H)

private theorem id_tag (φ : Cutoff n) (u : Column n H) :
    tagMaskedColumn φ IdH u = cutColumn φ u := by
  change cutColumn φ ((IdH).compLpL 2 volume u) = _
  rw [id_on_column]

private theorem cut_graph (φ : Cutoff n) (u : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN u (fun i => g i)) {D P B : ℝ}
    (cap : OneHoleCutBudget φ D) (val : ‖u‖ ≤ P) (der : ∀ i, ‖g i‖ ≤ B) :
    ∃ v : energyGraph n IdH, energyValue IdH v = cutColumn φ u ∧
      ‖v‖ ≤ D*P + (n:ℝ)*(D*P+D*B) := by
  let d := fun i => cutColumn (cutDeriv i φ) u + cutColumn φ (g i)
  have w : HasHilbertWeakGradientN ((IdH).compLpL 2 volume (cutColumn φ u))
      (fun i => d i) := by
    rw [id_on_column]
    exact cutColumn_gradient φ u g weak
  let v := energyOf IdH (cutColumn φ u) d w
  refine ⟨v,id_on_column _,(energy_norm_rows IdH v).trans (add_le_add
    (oneHole_cut_le φ u cap.1 val) ?_)⟩
  have bd (i : Fin n) : ‖energyGradient IdH i v‖ ≤ D*P+D*B := by
    rw [show energyGradient IdH i v = d i from gradient_rowsOf _ _ _]
    exact (norm_add_le _ _).trans (add_le_add
      (oneHole_cut_le _ _ (cap.2.1 i) val) (oneHole_cut_le _ _ cap.1 (der i)))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => bd i)

private theorem projected_chart (b : energyGraph n IdH)
    (p : Fin n → Fin n → Column n H)
    (grad : ∀ i, HasHilbertWeakGradientN (energyGradient IdH i b) (fun j => p i j))
    (φ : Cutoff n) {D M P B : ℝ}
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (val : ‖energyValue IdH b‖ ≤ M) (g : ∀ i, ‖energyGradient IdH i b‖ ≤ P)
    (hess : ∀ i j, ‖p i j‖ ≤ B) :
    ∃ r : Fin n → Column n H, HasHilbertWeakGradientN (chartError IdH φ b) (fun k => r k) ∧
      ∀ k, ‖r k‖ ≤ (n:ℝ)*((D*P+D*B)+(1/2)*(D*M+D*P)) := by
  let u := energyValue IdH b
  let v := fun i => energyGradient IdH i b
  let d := fun i => cutDeriv i φ
  let e := fun i => cutDeriv i (d i)
  let f := fun i => cutColumn (d i) (v i) + (1/2:ℝ) • cutColumn (e i) u
  let t := fun i k => (cutColumn (cutDeriv k (d i)) (v i) + cutColumn (d i) (p i k)) +
    (1/2:ℝ) • (cutColumn (cutDeriv k (e i)) u + cutColumn (e i) (v k))
  have weak (i : Fin n) : HasHilbertWeakGradientN (f i) (fun k => t i k) :=
    gradient_add (cutColumn_gradient (d i) (v i) (p i) (grad i))
      (gradient_smul _ (cutColumn_gradient (e i) u v (energyValue_gradient IdH b)))
  refine ⟨fun k => ∑ i, t i k,gradient_sum Finset.univ f t (fun i _ => weak i),?_⟩
  intro k
  have bd (i : Fin n) : ‖t i k‖ ≤ (D*P+D*B)+(1/2)*(D*M+D*P) := by
    unfold t
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (oneHole_cut_le _ _ (cap.2.2 i k) (g i))
        (oneHole_cut_le _ _ (cap.2.1 i) (hess i k)))) ?_)
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (oneHole_cut_le _ _ ((dcap i).2.2 i k) val) (oneHole_cut_le _ _ (cap.2.2 i i) (g k)))) (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => bd i)

def oneHoleProjectedCost (n : ℕ) (κ R D B T : ℝ) : ℝ :=
  let P := 3*R*B
  let M := 3*R*P
  let V := D*P + (n:ℝ)*(D*P+D*B)
  (T + oneHoleForceCost n κ (max (D*M) (D*P)) V 0) +
    (n:ℝ)*((D*P+D*B)+(1/2)*(D*M+D*P))

/-- All costs refer to the same free projection of the signed column.
The original mixed right hand side is not used here. -/
theorem oneHole_projected_source (hn : 2 < n) (w : energyGraph n IdH) (κ : ℝ)
    (S : Column n H) {R D B T : ℝ} (hR : 0 < R)
    (ψ φ : Cutoff n) (outer : tsupport (⇑ψ) ⊆ ball 0 R)
    (flat : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (pad : OneHoleHessian (cutColumn ψ (energyValue IdH w)) B)
    (dS : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN (cutColumn φ S) (fun i => dS i))
    (cost : ∀ i, ‖dS i‖ ≤ T) (k : Fin n) (h : ℝ) :
    ‖difference (EuclideanSpace.single k 1) h
      (cutColumn φ (originalDriftForcing IdH κ (⇑S) w) - chartError IdH φ w)‖ ≤
      oneHoleProjectedCost n κ R D B T := by
  let P := 3*R*B
  let M := 3*R*P
  let V := D*P+(n:ℝ)*(D*P+D*B)
  let b := cutEnergy IdH ψ w
  have eq : energyValue IdH b = cutColumn ψ ((IdH).compLpL 2 volume (energyValue IdH w)) := by
    rw [id_on_column]
    exact cutEnergy_value IdH ψ w
  obtain ⟨g,p,d,dp,pb⟩ := pad
  have a := energyValue_gradient IdH (cutEnergy IdH ψ w)
  rw [cutEnergy_value] at a
  have same (i : Fin n) : energyGradient IdH i b = g i :=
    tendsto_nhds_unique (difference_tendsto _ _ a i) (difference_tendsto _ _ d i)
  have gr (i : Fin n) : HasHilbertWeakGradientN (energyGradient IdH i b) (fun j => p i j) := by
    rw [same i]
    exact dp i
  have gb (i : Fin n) : ‖energyGradient IdH i b‖ ≤ P := by
    rw [same i]
    exact compact_grad ψ hR outer _ g p d dp pb i
  have mass : ‖energyValue IdH b‖ ≤ M := by
    rw [eq,id_on_column]
    exact (compact_mass ψ hR outer _ g d k).trans
      (mul_le_mul_of_nonneg_left (compact_grad ψ hR outer _ g p d dp pb k) (by positivity))
  have gEq := (padded_rows IdH IdH w b ψ φ flat eq).2
  have val (i : Fin n) : ‖tagMaskedColumn (cutDeriv i φ) IdH (energyValue IdH w)‖ ≤
      max (D*M) (D*P) := by
    have sub : tsupport (⇑(cutDeriv i φ)) ⊆ tsupport (⇑φ) :=
      tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))
    rw [(padded_rows IdH IdH w b ψ _ (fun x hx => flat x (sub hx)) eq).1]
    exact (oneHole_cut_le _ _ (cap.2.1 i) mass).trans (le_max_left _ _)
  have der (i : Fin n) : ‖tagMaskedColumn φ IdH (energyGradient IdH i w)‖ ≤
      max (D*M) (D*P) := by
    rw [gEq]
    exact (oneHole_cut_le _ _ cap.1 (gb i)).trans (le_max_right _ _)
  have graph (i : Fin n) : ∃ z : energyGraph n IdH,
      energyValue IdH z = tagMaskedColumn φ IdH (energyGradient IdH i w) ∧ ‖z‖ ≤ V := by
    rw [gEq]
    exact cut_graph φ _ _ (gr i) cap (gb i) (pb i)
  have vpos : 0 ≤ V := by
    obtain ⟨z,_,hz⟩ := graph k
    exact (norm_nonneg _).trans hz
  obtain ⟨df,wf,cf⟩ := oneHole_force_derivative_cost hn κ _ V 0 vpos le_rfl IdH φ IdH w S 0
    (by simp) val der graph dS (by rw [zero_smul,sub_zero,id_tag]; exact weak)
  rw [id_tag] at wf
  obtain ⟨r,wr,cr⟩ := projected_chart b p gr φ cap dcap mass gb pb
  have chart := chart_split IdH IdH w b ψ φ flat eq
  rw [id_on_column] at chart
  rw [chart]
  exact (difference_norm_le _ _
    (source_sub _ _ df r wf wr) k h).trans ((norm_sub_le _ _).trans
      (add_le_add ((cf k).trans (add_le_add (cost k) le_rfl)) (cr k)))

end ThermalCrystals.Ground.LiftRegularity

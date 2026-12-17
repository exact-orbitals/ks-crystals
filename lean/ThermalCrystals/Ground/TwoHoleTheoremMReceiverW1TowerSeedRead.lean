import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWord
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftSliceTransport

/-! # The two wide readings of the actual paired receiver seed -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open scoped ContDiff

variable {n p : ℕ} {Q E H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "Sheet" => List (Fin n) → List (Fin 3) → Z → H
local notation "IdH" => ContinuousLinearMap.id ℝ H

omit [CompleteSpace H] in
private theorem zero_scalar_smul {c : ℝ} (hc : c = 0) (u v : H) : c • u = c • v := by
  rw [hc,zero_smul,zero_smul]

private theorem seed_probe_match (ξ : Cutoff n) («ω» : Cutoff 3)
    {O : Set Z} (ho : MeasurableSet O) (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑«ω») ⊆ O)
    {f g : Z → H} (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (eq : f =ᵐ[volume.restrict O] g)
    {D : Phys → ℝ} (hd : Continuous D) (cd : HasCompactSupport D)
    (sd : tsupport D ⊆ tsupport (⇑«ω»)) (d : MemLp D 2 volume) :
    cutColumn ξ (probe (H := Column n H) d (topZeroOuter f)) =
      cutColumn ξ (probe (H := Column n H) d (topZeroOuter g)) := by
  rw [EventuallyEq,ae_restrict_iff' ho,Measure.volume_eq_prod] at eq
  refine (congrArg (cutColumn ξ) (topZero_outer_probe mf hd cd)).trans (Eq.trans ?_
    (congrArg (cutColumn ξ) (topZero_outer_probe mg hd cd)).symm)
  apply Lp.ext
  filter_upwards [cutColumn_ae ξ ((probe (H := H) d).compLpL 2 volume (topZeroSlices f)),
    cutColumn_ae ξ ((probe (H := H) d).compLpL 2 volume (topZeroSlices g)),
    (probe (H := H) d).coeFn_compLpL (topZeroSlices f),(probe (H := H) d).coeFn_compLpL (topZeroSlices g),
    topZeroSlices_ae mf,topZeroSlices_ae mg,Measure.ae_ae_of_ae_prod eq] with x a b e h r t u
  refine a.trans (Eq.trans ?_ b.symm)
  by_cases hx : x ∈ tsupport (⇑ξ)
  · refine congrArg (fun v : H => ξ x • v) ((e.trans (probe_apply d _)).trans
      (Eq.trans (integral_congr_ae ?_) (h.trans (probe_apply d _)).symm))
    filter_upwards [r,t,u] with y i j k
    by_cases hy : y ∈ tsupport D
    · exact congrArg (fun v : H => D y • v) (i.trans ((k (sub ⟨hx,sd hy⟩)).trans j.symm))
    · exact zero_scalar_smul (image_eq_zero_of_notMem_tsupport hy) _ _
  · exact zero_scalar_smul (image_eq_zero_of_notMem_tsupport hx) _ _

/-- Match the paired graph directly to a mixed jet after the chosen
observation. For the raw Q reading take W to be the identity and T the
unit jet of the half-scale lift. -/
theorem m1_tower_pair_project (V : E →L[ℝ] Column n H) (L W : H →L[ℝ] H)
    (ξ : Cutoff n) («ω» : Cutoff 3)
    (w dw : energyGraph 3 V) (j k : Fin 3) (read : energyValue V dw = energyGradient V k w)
    {f g : Z → H} (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (root : energyValue V w = topZeroOuter g)
    (seed : cutColumn «ω» ((L.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
      ((tagCutMap ξ).compLpL 2 volume (energyGradient V j dw))) = topZeroOuter f)
    {O : Set Z} (ho : MeasurableSet O) (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑«ω») ⊆ O)
    {T : Sheet} (jt : IsMixedSobolevJet p 2 T)
    (eq : (fun z => W (L (g z))) =ᵐ[volume.restrict O] T [] []) :
    (W.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (topZeroSlices f) =
      m1_box ξ «ω» (T [] [j,k]) := by
  refine (SliceTransport.map_slices W mf).trans (ColumnTransport.ext_of_inner_probes fun φ hs hc => ?_)
  intro b
  let ψ := φ * ⇑«ω»
  have sp : ContDiff ℝ ∞ ψ := hs.mul «ω».contDiff
  have cp : HasCompactSupport ψ := hc.mul_right
  let D := yTestDerivative k (yTestDerivative j ψ)
  have hd : ContDiff ℝ ∞ D := yTestDerivative_smooth k (yTestDerivative_smooth j sp)
  have cd : HasCompactSupport D := (cp.fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k)
  have sj : tsupport (yTestDerivative j ψ) ⊆ tsupport (⇑«ω») :=
    (tsupport_fderiv_apply_subset ℝ (yAxis j)).trans tsupport_mul_subset_right
  have sd : tsupport D ⊆ tsupport (⇑«ω») := (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans sj
  have c : MemLp ψ 2 volume := sp.continuous.memLp_of_hasCompactSupport cp
  have d : MemLp D 2 volume := hd.continuous.memLp_of_hasCompactSupport cd
  have mu := jt.memLp [] [] (by simp) (by simp)
  have mk := jt.memLp [] [k] (by simp) (by simp)
  have mj := jt.memLp [] [j,k] (by simp) (by simp)
  have low := topZero_outer_weakY mu (fun i => jt.memLp [] [i] (by simp) (by simp))
    (jt.weakY [] [] (by simp) (by simp))
  have high := topZero_outer_weakY mk (fun i => jt.memLp [] [i,k] (by simp) (by simp))
    (jt.weakY [] [k] (by simp) (by simp))
  have twice : probe (H := Column n H) d (topZeroOuter (T [] [])) =
      probe (H := Column n H) c (topZeroOuter (T [] [j,k])) := by
    have step : yProbe D (topZeroOuter (T [] [])) =
        -yProbe (yTestDerivative j ψ) (topZeroOuter (T [] [k])) :=
      yProbe_first low _ (yTestDerivative_smooth j sp) (cp.fderiv_apply ℝ _) k
    exact (probe_apply d _).trans (step.trans ((congrArg Neg.neg (yProbe_first high ψ sp cp j)).trans
      ((neg_neg _).trans (probe_apply c _).symm)))
  have match₀ := seed_probe_match ξ «ω» ho sub (W.comp_memLp' (L.comp_memLp' mg)) mu eq
    hd.continuous cd sd d
  have r : (probe (H := H) b).comp (tagCutMap «ω») = probe c :=
    ColumnTransport.probe_cut_comp «ω» b c
  have lhs : (probe (H := H) b).compLpL 2 volume (topZeroSlices fun z => W (f z)) =
      cutColumn ξ ((probe (H := H) c).compLpL 2 volume (topZeroSlices (T [] [j,k]))) :=
    (topZero_outer_probe (W.comp_memLp' mf : MemLp (fun z => W (f z)) 2 volume) hs.continuous hc).symm.trans
      ((m1_mode_graph_probe V L W ξ «ω» w dw j k read mf mg root seed hs hc b d).trans
        (match₀.trans (congrArg (cutColumn ξ) (twice.trans (topZero_outer_probe mj sp.continuous cp)))))
  have fc : (probe (H := H) b).compLpL 2 volume ((tagCutMap «ω»).compLpL 2 volume (topZeroSlices (T [] [j,k]))) =
      ((probe (H := H) b).comp (tagCutMap «ω»)).compLpL 2 volume (topZeroSlices (T [] [j,k])) :=
    fiber_comp _ _ _
  have rc : ((probe (H := H) b).comp (tagCutMap «ω»)).compLpL 2 volume (topZeroSlices (T [] [j,k])) =
      (probe (H := H) c).compLpL 2 volume (topZeroSlices (T [] [j,k])) :=
    congrArg (fun K : Column 3 H →L[ℝ] H => K.compLpL 2 volume (topZeroSlices (T [] [j,k]))) r
  have box : m1_box ξ «ω» (T [] [j,k]) =
      cutColumn ξ ((tagCutMap «ω»).compLpL 2 volume (topZeroSlices (T [] [j,k]))) := rfl
  have rhs : (probe (H := H) b).compLpL 2 volume (m1_box ξ «ω» (T [] [j,k])) =
      cutColumn ξ ((probe (H := H) c).compLpL 2 volume (topZeroSlices (T [] [j,k]))) :=
    (DFunLike.congr_arg ((probe (H := H) b).compLpL 2 (volume : Measure (Space n))) box).trans
    ((cutColumn_compLp (probe (H := H) b) ξ _).trans (congrArg (cutColumn ξ)
      (fc.trans rc)))
  exact lhs.trans rhs.symm

/-- Apply with each wide multiplier W. The readings retain the seed mask
L. The ordered weak jet is used only after fixing the smooth test. -/
theorem m1_tower_pair_value (V : E →L[ℝ] Column n H) (L W : H →L[ℝ] H)
    (comm : ∀ x, W (L x) = L (W x)) (ξ : Cutoff n) («ω» : Cutoff 3)
    (w dw : energyGraph 3 V) (j k : Fin 3) (read : energyValue V dw = energyGradient V k w)
    {f g : Z → H} (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (root : energyValue V w = topZeroOuter g)
    (seed : cutColumn «ω» ((L.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
      ((tagCutMap ξ).compLpL 2 volume (energyGradient V j dw))) = topZeroOuter f)
    {O : Set Z} (ho : MeasurableSet O) (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑«ω») ⊆ O)
    {U : Sheet} (jet : IsMixedSobolevJet p 2 U)
    (base : (fun z => W (g z)) =ᵐ[volume.restrict O] U [] []) :
    (W.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (topZeroSlices f) =
      m1_box ξ «ω» (fun z => L (U [] [j,k] z)) := by
  let T := fun a v z => L (U a v z)
  have jt : IsMixedSobolevJet p 2 T := jet.map_clm L
  have eq : (fun z => W (L (g z))) =ᵐ[volume.restrict O] T [] [] := by
    filter_upwards [base] with z e
    exact (comm _).trans (DFunLike.congr_arg L e)
  exact m1_tower_pair_project (T := T) V L W ξ «ω» w dw j k read mf mg root seed ho sub jt eq

end ThermalCrystals.Ground.LiftRegularity

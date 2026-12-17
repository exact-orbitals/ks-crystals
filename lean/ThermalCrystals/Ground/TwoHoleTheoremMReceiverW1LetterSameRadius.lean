import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterGateValue
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterBottom
import ThermalCrystals.Ground.DyadicAssemblyRadial

/-! # Apply the G1 field gate to the unweighted fine receiver rows -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff BoundedContinuousFunction ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private graphColumn graphColumn_test from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraph
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space n × Phys
local notation "IdH" => ContinuousLinearMap.id ℝ H

private theorem radius_slices {a : ℝ} {u : Z → H}
    (m : MemLp u 2 (volume.restrict (ball 0 a))) :
    ∀ᵐ x ∂(volume : Measure (Space n)).restrict (ball 0 a),
      MemLp (fun y => u (x,y)) 2 (volume.restrict (ball 0 a)) := by
  have sub : ball (0 : Space n) a ×ˢ ball (0 : Phys) a ⊆ ball (0 : Z) a := by
    intro z hz
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hz.1) (mem_ball_zero_iff.mp hz.2)
  have h := m.mono_measure (Measure.restrict_mono_set _ sub)
  rw [Measure.volume_eq_prod (Space n) Phys,← Measure.prod_restrict] at h
  filter_upwards [(h.integrable_norm_pow (by norm_num)).prod_right_ae,
    h.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq_norm hm).2 hx

/-- Both tested sides are integrable on the same half ball. A bounded
operator at this cell commutes with the two Bochner integrals. -/
private theorem radius_order (P : H →L[ℝ] H) {r : ℝ} (hr : 0 < r)
    (V : List (Fin 3) → Z → H) (j : Fin 3)
    (order : M1ModeLetter (ball 0 (r/2)) (ball 0 r) V [] j)
    (m : MemLp (V []) 2 (volume.restrict (ball 0 (r/2))))
    (d : MemLp (V [j]) 2 (volume.restrict (ball 0 (r/2)))) :
    M1ModeLetter (ball 0 (r/2)) (ball 0 (r/2)) (fun w z => P (V w z)) [] j := by
  unfold M1ModeLetter at order ⊢
  filter_upwards [order,radius_slices m,radius_slices d] with x h a b
  intro ψ hs hc sub
  have left := DyadicAssembly.integrable_test_smul measurableSet_ball a
    (yTestDerivative_smooth j hs).continuous (hc.fderiv_apply ℝ (yAxis j))
    ((tsupport_fderiv_apply_subset ℝ (yAxis j)).trans sub)
  have right := DyadicAssembly.integrable_test_smul measurableSet_ball b hs.continuous hc sub
  have eq := congrArg P (h ψ hs hc (sub.trans (ball_subset_ball (half_le_self hr.le))))
  rw [map_neg,← P.integral_comp_comm left,← P.integral_comp_comm right] at eq
  simpa only [Function.comp_def,map_smul] using eq

private theorem radius_cut {a : ℝ} (ξ : Cutoff n) (η : Cutoff 3)
    (sx : tsupport (⇑ξ) ⊆ ball 0 a) (sy : tsupport (⇑η) ⊆ ball 0 a)
    {f : Z → H} (mf : MemLp f 2 (volume.restrict (ball 0 a))) :
    MemLp (m1LetterCut ξ η f) 2 volume := by
  let O := ball (0 : Z) a
  have m : MemLp (O.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr mf
  have x : MemLp (fun z : Z => ξ z.1) ∞ volume :=
    memLp_top_of_bound (ξ.continuous.comp continuous_fst).aestronglyMeasurable
      ‖(ξ : Space n →ᵇ ℝ)‖ (.of_forall fun z => (ξ : Space n →ᵇ ℝ).norm_coe_le_norm z.1)
  have y : MemLp (fun z : Z => η z.2) ∞ volume :=
    memLp_top_of_bound (η.continuous.comp continuous_snd).aestronglyMeasurable
      ‖(η : Phys →ᵇ ℝ)‖ (.of_forall fun z => (η : Phys →ᵇ ℝ).norm_coe_le_norm z.2)
  have xm : MemLp (fun z : Z => ξ z.1 • O.indicator f z) 2 volume := x.smul m
  have cut : MemLp (fun z : Z => η z.2 • ξ z.1 • O.indicator f z) 2 volume := y.smul xm
  refine cut.ae_eq ?_
  filter_upwards with z
  change η z.2 • ξ z.1 • O.indicator f z = η z.2 • ξ z.1 • f z
  by_cases ix : z.1 ∈ tsupport (⇑ξ)
  · by_cases iy : z.2 ∈ tsupport (⇑η)
    · have hz : z ∈ O := by
        change z ∈ ball (0 : Z) a
        rw [mem_ball_zero_iff,Prod.norm_def]
        exact max_lt (mem_ball_zero_iff.mp (sx ix)) (mem_ball_zero_iff.mp (sy iy))
      rw [indicator_of_mem hz]
    · simp only [image_eq_zero_of_notMem_tsupport iy,zero_smul]
  · simp only [image_eq_zero_of_notMem_tsupport ix,zero_smul,smul_zero]

/-- At ξ,η the fine seed already has both derivatives. Read its
receiver graph after applying P, and its X derivative through the
same multiplier. No bound on the norm of P is used. -/
private theorem radius_kinetic (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (P : H →L[ℝ] H) (u : Column n (Column 3 H)) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let K := P.compLpL 2 (volume : Measure Phys)
    (∃ w : energyGraph n J, energyValue J w = u) →
    ∃ W : Column n (energyGraph 3 IdH), ∃ DX : Fin n → Column n (Column 3 H),
      (energyValue (n := 3) IdH).compLpL 2 volume W = K.compLpL 2 volume u ∧
      HasHilbertWeakGradientN ((energyValue (n := 3) IdH).compLpL 2 volume W) (fun i => DX i) := by
  intro J K seed
  refine seed.elim fun w e => ?_
  let t := R.toContinuousLinearMap.compLpL 2 volume (energyTransverse J w)
  let v := K.compLpL 2 volume u
  let g := fun j => K.compLpL 2 volume ((energyGradient (n := 3) I j).compLpL 2 volume t)
  have ev : energyValue J w = J.compLpL 2 volume (energyTransverse J w) := rfl
  have read : (energyValue (n := 3) I).compLpL 2 volume t = u := by
    refine Eq.trans ?_ (ev.symm.trans e)
    apply Lp.ext
    filter_upwards [(energyValue (n := 3) I).coeFn_compLpL t,
      R.toContinuousLinearMap.coeFn_compLpL (energyTransverse J w),
      J.coeFn_compLpL (energyTransverse J w)] with x h1 h2 h3
    exact h1.trans ((congrArg (energyValue (n := 3) I) h2).trans h3.symm)
  have id (x : Column 3 H) : (IdH).compLpL 2 volume x = x := Lp.ext ((IdH).coeFn_compLpL x)
  have test {φ : Space n → ℝ} (b : MemLp φ 2 volume) :
      HasHilbertWeakGradientN ((IdH).compLpL 2 volume (probe (H := Column 3 H) b v))
        (fun j => probe (H := Column 3 H) b (g j)) := by
    have e1 : (IdH).compLpL 2 volume (probe (H := Column 3 H) b v) =
        K (energyValue (n := 3) I (probe b t)) :=
      (id _).trans ((probe_fiber K b u).trans (congrArg K
        ((congrArg (probe b) read.symm).trans (probe_fiber (energyValue (n := 3) I) b t))))
    have e2 : ∀ j, probe (H := Column 3 H) b (g j) = K (energyGradient (n := 3) I j (probe b t)) :=
      fun j => (probe_fiber K b _).trans (congrArg K (probe_fiber (energyGradient (n := 3) I j) b t))
    have h := weakGradient_fiber P _ _ (energyValue_gradient (n := 3) I (probe b t))
    exact (congrArg₂ (fun (T : Column 3 H) (G : Fin 3 → Column 3 H) =>
      HasHilbertWeakGradientN ⇑T (fun j => ⇑(G j))) e1 (funext e2)).mpr h
  let W := graphColumn IdH v g
  have hit : (energyValue (n := 3) IdH).compLpL 2 volume W = v := by
    apply topZero_probe_ext
    intro φ hs hc b
    rw [probe_fiber]
    exact (congrArg (energyValue (n := 3) IdH) (graphColumn_test IdH v g b (test b))).trans (id _)
  refine ⟨W,fun i => K.compLpL 2 volume (energyGradient J i w),hit,?_⟩
  have kin := weakGradient_fiber K _ _ (energyValue_gradient J w)
  have same : (energyValue (n := 3) IdH).compLpL 2 volume W = K.compLpL 2 volume (energyValue J w) :=
    hit.trans (congrArg (K.compLpL 2 volume) e).symm
  exact (congrArg (fun T : Column n (Column 3 H) =>
    HasHilbertWeakGradientN (⇑T) (fun i => ⇑(K.compLpL 2 volume (energyGradient J i w)))) same).mpr kin

end ThermalCrystals.Ground.LiftRegularity


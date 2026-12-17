import ThermalCrystals.Ground.SobolevTraceMixed
import ThermalCrystals.Ground.PhysicalSecondTagSourceTests
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftColumnTransport

/-! # Identify the first y readout by the ordered empty-word test -/

noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys

/-- For each fixed receiver test, the scalar weak derivative is
identified as an X column. No exceptional set uniform in the test
is required. -/
private theorem letter_slice_test {u : Z → ℝ} {dy : Fin 3 → Z → ℝ}
    (mu : MemLp u 2 volume) (md : ∀ i, MemLp (dy i) 2 volume)
    (wy : HasMixedWeakGradientY u dy) (k : Fin 3)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (c : MemLp ψ 2 volume) (d : MemLp (yTestDerivative k ψ) 2 volume) :
    ∀ᵐ x ∂(volume : Measure (Space n)),
      probe d (topZeroSlices u x) = -probe c (topZeroSlices (dy k) x) := by
  have weak := topZero_outer_weakY mu md wy
  have hit : probe d (topZeroOuter u) = -probe c (topZeroOuter (dy k)) := by
    rw [probe_apply,probe_apply]
    exact yProbe_first weak ψ hs hc k
  have tr : probe d (topZeroOuter u) =
      (probe d).compLpL 2 volume (topZeroSlices u) :=
    topZero_outer_probe mu (yTestDerivative_smooth k hs).continuous (hc.fderiv_apply ℝ _)
  have ts : probe c (topZeroOuter (dy k)) =
      (probe c).compLpL 2 volume (topZeroSlices (dy k)) := topZero_outer_probe (md k) hs.continuous hc
  rw [tr,ts] at hit
  have e := (probe d).coeFn_compLpL (topZeroSlices u)
  rw [hit] at e
  filter_upwards [e,Lp.coeFn_neg ((probe c).compLpL 2 volume (topZeroSlices (dy k))),
    (probe c).coeFn_compLpL (topZeroSlices (dy k))] with x a b h
  exact a.symm.trans (b.trans (congrArg Neg.neg h))

set_option maxHeartbeats 1150000 in
private theorem letter_cut_read (ξ : Cutoff n) (η : Cutoff 3)
    {X : Set (Space n)} {Y : Set Phys} (hx : MeasurableSet X)
    (sx : tsupport (⇑ξ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (B : List (Fin 3) → Z → H) (k : Fin 3) (first : M1ModeLetter X Y B [] k)
    {g : Z → H} (mg : MemLp g 2 volume)
    {u : Z → ℝ} {dy : Fin 3 → Z → ℝ}
    (mu : MemLp u 2 volume) (md : ∀ i, MemLp (dy i) 2 volume)
    (wy : HasMixedWeakGradientY u dy) (L : H →L[ℝ] ℝ)
    (base : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑ξ) → y ∈ tsupport (⇑η) →
        g (x,y) = B [] (x,y) ∧ L (g (x,y)) = u (x,y))
    (V : Column n (Column 3 H))
    (rep : ∀ᵐ x ∂volume, ⇑(V x) =ᵐ[volume] fun y => η y • ξ x • B [k] (x,y)) :
    let M := L.compLpL 2 (volume : Measure Phys)
    M.compLpL 2 volume V = cutColumn ξ ((tagCutMap η).compLpL 2 volume (topZeroSlices (dy k))) := by
  intro M
  apply ColumnTransport.ext_of_inner_probes
  intro φ hs hc b
  let ψ := φ * ⇑η
  let D := yTestDerivative k ψ
  have sp : ContDiff ℝ ∞ ψ := hs.mul η.contDiff
  have cp : HasCompactSupport ψ := hc.mul_right
  have c : MemLp ψ 2 volume := sp.continuous.memLp_of_hasCompactSupport cp
  have d : MemLp D 2 volume := (yTestDerivative_smooth k sp).continuous.memLp_of_hasCompactSupport
    (cp.fderiv_apply ℝ _)
  have sub : tsupport D ⊆ tsupport (⇑η) :=
    (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans tsupport_mul_subset_right
  have mode := M1ModeLetter.test ξ η hx sx sy B k first mg
    (base.mono fun _ h => h.mono fun _ e a b => (e a b).1) V rep hs hc b d
  have scalar := letter_slice_test mu md wy k sp cp c d
  let W := topZeroSlices (dy k)
  let T := (tagCutMap η).compLpL 2 volume W
  apply Lp.ext
  filter_upwards [(probe b).coeFn_compLpL (M.compLpL 2 volume V), M.coeFn_compLpL V,
    (probe b).coeFn_compLpL (cutColumn ξ T), cutColumn_ae ξ T,
    (tagCutMap η).coeFn_compLpL W,mode,scalar,base,topZeroSlices_ae mu,topZeroSlices_ae mg]
    with x h₁ h₂ h₃ h₄ h₅ q p a e r
  change (probe b).compLpL 2 volume (M.compLpL 2 volume V) x =
    (probe b).compLpL 2 volume (cutColumn ξ T) x
  change T x = tagCutMap η (W x) at h₅
  change probe d (topZeroSlices u x) = -probe c (W x) at p
  rw [h₁,h₂,h₃,h₄,h₅,tagCutMap_apply,map_smul,ColumnTransport.probe_cut η b c]
  change probe b (L.compLpL 2 volume (V x)) = _
  rw [ColumnTransport.probe_map,q,map_neg,map_smul]
  by_cases ix : x ∈ tsupport (⇑ξ)
  · have val : L (probe d (topZeroSlices g x)) = probe d (topZeroSlices u x) := by
      rw [← ColumnTransport.probe_map, probe_apply d (topZeroSlices u x)]
      refine ColumnTransport.probe_local d _ (⇑(topZeroSlices u x)) ?_
      filter_upwards [L.coeFn_compLpL (topZeroSlices g x), a, e, r] with y h hy ey ry iy
      change topZeroSlices g x y = g (x,y) at ry
      change topZeroSlices u x y = u (x,y) at ey
      rw [h, ry, ey, (hy ix (sub iy)).2]
    rw [val,p,smul_neg,neg_neg]
  · rw [image_eq_zero_of_notMem_tsupport ix,zero_smul,zero_smul,neg_zero]

set_option maxHeartbeats 1050000 in
/-- Apply FirstLiftOrdered [] k on the same padded ξ,η as flux_input.
The scalar case uses the bottom energy at P²(I θ), with g = P(I V₀)
and a = P(I θ). The hypotheses compare only the empty word. The
conclusion is the actual readout for all four kinetic and drift terms. -/
theorem m1_letter_dy_read (ξ : Cutoff n) (η : Cutoff 3)
    {X : Set (Space n)} {Y : Set Phys} (hx : MeasurableSet X)
    (sx : tsupport (⇑ξ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (B : List (Fin 3) → Z → H) (k : Fin 3) (first : M1ModeLetter X Y B [] k)
    {g : Z → H} (mg : MemLp g 2 volume)
    {u : Z → ℂ} {dy : Fin 3 → Z → ℂ}
    (mu : MemLp u 2 volume) (md : ∀ i, MemLp (dy i) 2 volume)
    (wy : HasMixedWeakGradientY u dy) (a : H)
    (base : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑ξ) → y ∈ tsupport (⇑η) →
        g (x,y) = B [] (x,y) ∧ inner ℝ (g (x,y)) a = (u (x,y)).re)
    (V : Column n (Column 3 H))
    (rep : ∀ᵐ x ∂volume, ⇑(V x) =ᵐ[volume] fun y => η y • ξ x • B [k] (x,y))
    {φ : Space n → ℝ} («ω» : Cutoff 3)
    (px : ∀ x ∈ tsupport φ, ξ x = 1) (py : ∀ y ∈ tsupport (⇑«ω»), η y = 1) :
    ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (V x y) a = (dy k (x,y)).re := by
  let L := innerSLFlip ℝ a
  let M := L.compLpL 2 (volume : Measure Phys)
  let C := Complex.reCLM
  let W := topZeroSlices (fun z => C (dy k z))
  let T := (tagCutMap η).compLpL 2 volume W
  have eq : M.compLpL 2 volume V = cutColumn ξ T :=
    letter_cut_read ξ η hx sx sy B k first mg (u := fun z => C (u z))
      (dy := fun i z => C (dy i z)) (C.comp_memLp' mu) (fun i => C.comp_memLp' (md i))
      (wy.map_clm (mu.locallyIntegrable (by norm_num))
        (fun i => (md i).locallyIntegrable (by norm_num)) C) L base V rep
  have e := M.coeFn_compLpL V
  rw [eq] at e
  filter_upwards [e,cutColumn_ae ξ T,(tagCutMap η).coeFn_compLpL W,
    topZeroSlices_ae (C.comp_memLp' (md k))] with x h p q r
  change T x = tagCutMap η (W x) at q
  have hit : M (V x) = ξ x • cutColumn η (W x) := h.symm.trans
    (p.trans (congrArg (fun t => ξ x • t) q))
  filter_upwards [L.coeFn_compLpL (V x),Lp.coeFn_smul (ξ x) (cutColumn η (W x)),
    cutColumn_ae η (W x),r] with y hy sy ey ry
  intro ix iy
  change M (V x) y = L (V x y) at hy
  change W x y = C (dy k (x,y)) at ry
  change L (V x y) = C (dy k (x,y))
  rw [← hy,hit,sy,Pi.smul_apply,ey,ry,px x ix,py y iy,one_smul,one_smul]

end ThermalCrystals.Ground.LiftRegularity

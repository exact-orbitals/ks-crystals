import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterFormJoin
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftColumnTransport

/-! # The kinetic gate match from the two empty-word tests -/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys

set_option maxHeartbeats 850000 in
private theorem letter_field_test (L : Q →L[ℝ] H) (ξ : Cutoff n) (η «ω» : Cutoff 3)
    (py : ∀ y ∈ tsupport (⇑«ω»), η y = 1)
    {X : Set (Space n)} {Y : Set Phys} (hx : MeasurableSet X)
    (sx : tsupport (⇑ξ) ⊆ X) (sy : tsupport (⇑«ω») ⊆ Y)
    (B : List (Fin 3) → Z → H) (k : Fin 3) (order : M1ModeLetter X Y B [] k)
    (f : Z → Q) (mf : MemLp (m1LetterCut ξ η f) 2 volume)
    (base : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑ξ) → y ∈ tsupport (⇑«ω») → L (f (x,y)) = B [] (x,y))
    (V : Column n (Column 3 H))
    (rep : ∀ᵐ x ∂volume, ⇑(V x) =ᵐ[volume] fun y => η y • ξ x • B [k] (x,y))
    {φ : Space n → ℝ} (b : MemLp φ 2 volume)
    {β : Phys → ℝ} (hs : ContDiff ℝ ∞ β) (hc : HasCompactSupport β)
    (sub : tsupport β ⊆ tsupport (⇑«ω»)) (c : MemLp β 2 volume)
    (d : MemLp (yTestDerivative k β) 2 volume) :
    probe c (probe b V) = -L (probe d (probe b (topZeroSlices (m1LetterCut ξ η f)))) := by
  unfold M1ModeLetter at order
  let D := yTestDerivative k β
  let U := topZeroSlices (m1LetterCut ξ η f)
  let T := L.compLpL 2 (volume : Measure Phys)
  have sd : tsupport D ⊆ tsupport (⇑«ω») := (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans sub
  have pair : (probe (H := H) c).compLpL 2 volume V =
      -(probe d).compLpL 2 volume (T.compLpL 2 volume U) := by
    apply Lp.ext
    filter_upwards [(probe c).coeFn_compLpL V,Lp.coeFn_neg ((probe d).compLpL 2 volume
      (T.compLpL 2 volume U)),(probe d).coeFn_compLpL (T.compLpL 2 volume U),
      T.coeFn_compLpL U,rep,topZeroSlices_ae mf,base,(ae_restrict_iff' hx).mp order]
      with x p q r e first empty hit law
    rw [p,q,Pi.neg_apply,r,e]
    have left : probe c (V x) = ξ x • ∫ y, β y • B [k] (x,y) := by
      rw [probe_apply,← integral_smul]
      apply integral_congr_ae
      filter_upwards [first] with y h
      by_cases hy : y ∈ tsupport β
      · change V x y = η y • ξ x • B [k] (x,y) at h
        rw [h,py y (sub hy),one_smul,smul_comm (β y) (ξ x)]
      · simp only [image_eq_zero_of_notMem_tsupport hy,zero_smul,smul_zero]
    rw [left]
    by_cases ix : x ∈ tsupport (⇑ξ)
    · have right : probe d (T (U x)) = ξ x • ∫ y, D y • B [] (x,y) := by
        rw [probe_apply,← integral_smul]
        apply integral_congr_ae
        filter_upwards [L.coeFn_compLpL (U x),empty,hit] with y u v h
        change T (U x) y = L (U x y) at u
        change U x y = η y • ξ x • f (x,y) at v
        change D y • T (U x) y = ξ x • D y • B [] (x,y)
        by_cases hy : y ∈ tsupport D
        · rw [u,v,py y (sd hy),one_smul,map_smul,h ix (sd hy),smul_comm (D y) (ξ x)]
        · simp only [image_eq_zero_of_notMem_tsupport hy,zero_smul,smul_zero]
      have diff : (∫ y, D y • B [] (x,y)) = -∫ y, β y • B [k] (x,y) :=
        law (sx ix) β hs hc (sub.trans sy)
      rw [right,diff,smul_neg,neg_neg]
    · have zero : U x = 0 := by
        apply Lp.ext
        filter_upwards [empty,Lp.coeFn_zero Q 2 (volume : Measure Phys)] with y v z
        change U x y = η y • ξ x • f (x,y) at v
        rw [v,image_eq_zero_of_notMem_tsupport ix,zero_smul,smul_zero,z] <;> rfl
      rw [image_eq_zero_of_notMem_tsupport ix,zero_smul,zero,map_zero,map_zero,neg_zero]
  have eq := congrArg (probe (H := H) b) pair
  simp only [T,ColumnTransport.probe_map,map_neg] at eq
  exact eq

set_option maxHeartbeats 1250000 in
/-- Read the single kinetic gate on the first graph by weak uniqueness.
Compare the empty words only. The first field Q preimage and a second
form derivative are unnecessary for this comparison. -/
theorem m1_letter_gate_value (I : Q →L[ℝ] H) (P : H →L[ℝ] H)
    (ξ : Cutoff n) (η «ω» : Cutoff 3) {Y₀ : Set Phys} (oy : IsOpen Y₀)
    (small : tsupport (⇑«ω») ⊆ Y₀) (one : ∀ y ∈ Y₀, η y = 1)
    {X : Set (Space n)} {Y : Set Phys} (hx : MeasurableSet X)
    (sx : tsupport (⇑ξ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (B : List (Fin 3) → Z → H) (k : Fin 3) (order : M1ModeLetter X Y B [] k)
    (f : Z → Q) (df : Fin 3 → Z → Q)
    {O : Set Z} (ho : MeasurableSet O) (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑«ω») ⊆ O)
    (base : (fun z => P (I (f z))) =ᵐ[volume.restrict O] B [])
    (mf : MemLp (m1LetterCut ξ η f) 2 volume)
    (md : ∀ j, MemLp (m1LetterCut ξ η (df j)) 2 volume)
    (me : ∀ j, MemLp (m1LetterEdge ξ η f df j) 2 volume)
    (edge : HasHilbertWeakGradientN (topZeroOuter (m1LetterCut ξ η f))
      (fun j => topZeroOuter (m1LetterEdge ξ η f df j)))
    (u V : Column n (Column 3 H))
    (eval : ∀ᵐ x ∂volume, I.compLpL 2 volume (topZeroSlices (m1LetterCut ξ «ω» (df k)) x) = u x)
    (rep : ∀ᵐ x ∂volume, ⇑(V x) =ᵐ[volume] fun y => η y • ξ x • B [k] (x,y)) :
    (P.compLpL 2 (volume : Measure Phys)).compLpL 2 volume u =
      (tagCutMap «ω»).compLpL 2 volume V := by
  let L := P.comp I
  have py : ∀ y ∈ tsupport (⇑«ω»), η y = 1 := fun y h => one y (small h)
  have sw : tsupport (⇑«ω») ⊆ Y := by
    intro y hy
    apply sy
    by_contra e
    exact one_ne_zero ((py y hy).symm.trans (image_eq_zero_of_notMem_tsupport e))
  have both : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑ξ) → y ∈ tsupport (⇑«ω») → L (f (x,y)) = B [] (x,y) := by
    rw [EventuallyEq,ae_restrict_iff' ho,Measure.volume_eq_prod] at base
    filter_upwards [Measure.ae_ae_of_ae_prod base] with x ex
    filter_upwards [ex] with y ey a b
    exact ey (sub ⟨a,b⟩)
  have value : u = (I.compLpL 2 (volume : Measure Phys)).compLpL 2 volume
      (topZeroSlices (m1LetterCut ξ «ω» (df k))) := by
    apply Lp.ext
    filter_upwards [eval,(I.compLpL 2 (volume : Measure Phys)).coeFn_compLpL
      (topZeroSlices (m1LetterCut ξ «ω» (df k)))] with x h e
    exact h.symm.trans e.symm
  apply topZero_probe_ext
  intro φ hs hc b
  have seed := m1_seed_form_column ξ η oy one hs.continuous hc f df mf me edge md
  have cut : cutColumn «ω» (probe b (topZeroSlices (m1LetterCut ξ η (df k)))) =
      probe b (topZeroSlices (m1LetterCut ξ «ω» (df k))) :=
    (m1_seed_form_cut ξ η «ω» py b (df k) (md k)).2
  rw [ColumnTransport.probe_map, ColumnTransport.probe_map, tagCutMap_apply, value,
    ColumnTransport.probe_map, ← cut, cutColumn_compLp,
    cutColumn_compLp]
  apply topZero_probe_ext
  intro ψ sp cp a
  let β := ψ * ⇑«ω»
  have sb : ContDiff ℝ ∞ β := sp.mul «ω».contDiff
  have cb : HasCompactSupport β := cp.mul_right
  have supp : tsupport β ⊆ tsupport (⇑«ω») := tsupport_mul_subset_right
  have c : MemLp β 2 volume := sb.continuous.memLp_of_hasCompactSupport cb
  have d : MemLp (yTestDerivative k β) 2 volume :=
    (yTestDerivative_smooth k sb).continuous.memLp_of_hasCompactSupport (cb.fderiv_apply ℝ _)
  let U := topZeroSlices (m1LetterCut ξ η f)
  let D := topZeroSlices (m1LetterEdge ξ η f df k)
  let R := topZeroSlices (m1LetterCut ξ η (df k))
  have hit : probe c (probe b V) = -L (probe d (probe b U)) :=
    letter_field_test L ξ η «ω» py hx sx sw B k order f mf both V rep b sb cb supp c d
  have diff : probe d (probe b U) = -probe c (probe b D) := by
    rw [probe_apply d,probe_apply c]
    exact yProbe_first seed.1 β sb cb k
  have same : probe c (probe b D) = probe c (probe b R) := by
    rw [probe_apply c (probe b D),probe_apply c (probe b R)]
    apply integral_congr_ae
    filter_upwards [seed.2 k] with y h
    by_cases e : y ∈ tsupport β
    · exact congrArg (fun q : Q => β y • q) (h (small (supp e)))
    · simp only [image_eq_zero_of_notMem_tsupport e,zero_smul]
  have back : -L (probe d (probe b U)) = L (probe c (probe b R)) := by
    rw [diff,same,map_neg,neg_neg]
  exact (ColumnTransport.probe_cut «ω» a c _).trans <| (ColumnTransport.probe_map P c _).trans <|
    (congrArg P (ColumnTransport.probe_map I c _)).trans <| back.symm.trans <| hit.symm.trans
      (ColumnTransport.probe_cut «ω» a c _).symm

end ThermalCrystals.Ground.LiftRegularity

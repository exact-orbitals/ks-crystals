import ThermalCrystals.Ground.G2TopReceiverJoin
import ThermalCrystals.Ground.G2TopCutoffTrace

/-! # Identify both receiver orders with the once-gated mixed jet -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open DyadicAssembly
open private liftedDrift_iterated_mixed_identity from ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator

namespace G2Top

variable {n p : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  {r s : ℝ}

/-- Only the joint representative needs joint measurability. -/
private theorem test_read {F : Space n × Phys → K} (hF : MemLp F 2 volume)
    {P : Space n → Phys → K}
    (he : ∀ᵐ x ∂(volume : Measure (Space n)).restrict (ball 0 r),
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), F (x,y) = P x y)
    {φ : Space n × Phys → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball (0 : Space n) r ×ˢ ball (0 : Phys) s) :
    (∫ z, φ z • F z) = ∫ x in ball (0 : Space n) r, ∫ y, φ (x,y) • P x y := by
  have hi := (hF.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hd.continuous hc
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have hx : (∫ x in ball (0 : Space n) r, ∫ y, φ (x,y) • F (x,y)) =
      ∫ x, ∫ y, φ (x,y) • F (x,y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hzero (y : Phys) : φ (x,y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs h).1)
    simp only [hzero,zero_smul,integral_zero]
  rw [← hx]
  apply integral_congr_ae
  filter_upwards [he] with x h
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp h] with y hy
  by_cases hmem : y ∈ ball (0 : Phys) s
  · rw [hy hmem]
  · rw [image_eq_zero_of_notMem_tsupport (show (x,y) ∉ tsupport φ from
      fun h' => hmem (hs h').2),zero_smul,zero_smul]

private theorem mixed_read
    {J : List (Fin n) → List (Fin 3) → Space n × Phys → K} (hJ : IsMixedSobolevJet p 2 J)
    {P : List (Fin 3) → Space n → Phys → K}
    (hP : ∀ᵐ x ∂(volume : Measure (Space n)).restrict (ball 0 r),
      IsHilbertSobolevJetOn (ball 0 s) 2 (fun v => P v x))
    (he : ∀ᵐ x ∂(volume : Measure (Space n)).restrict (ball 0 r),
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), J [] [] (x,y) = P [] x y)
    (v : List (Fin 3)) (hv : v.length ≤ 2)
    {φ : Space n × Phys → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball (0 : Space n) r ×ˢ ball (0 : Phys) s) :
    (∫ z, φ z • J [] v z) = ∫ x in ball (0 : Space n) r, ∫ y, φ (x,y) • P v x y := by
  induction v generalizing φ with
  | nil => exact test_read (hJ.memLp [] [] (Nat.zero_le _) (Nat.zero_le _)) he hd hc hs
  | cons i v ih =>
    have hlt : v.length < 2 := by simpa using hv
    let e := EuclideanSpace.single i (1 : ℝ)
    have hd' : ContDiff ℝ ∞ (dy i φ) :=
      (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hw : (∫ z, dy i φ z • J [] v z) = -∫ z, φ z • J [] (i::v) z := by
      simpa [dy,e,ite_smul] using hJ.weakY [] v (Nat.zero_le _) hlt φ hd hc e
    apply neg_injective
    rw [← hw,ih hlt.le hd' (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs),
      ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hP] with x hx
    let ψ : Phys → ℝ := fun y => φ (x,y)
    have hψ : ContDiff ℝ ∞ ψ := hd.comp (contDiff_const.prodMk contDiff_id)
    have hψc : HasCompactSupport ψ := by
      apply (hc.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (hc.image continuous_snd).isClosed
      exact fun y hy => ⟨(x,y),subset_tsupport _ hy,rfl⟩
    have hψs : tsupport ψ ⊆ ball 0 s := by
      intro y hy
      have hxy : (x,y) ∈ tsupport φ :=
        tsupport_comp_subset_preimage φ (f := fun t => (x,t)) (continuous_const.prodMk continuous_id) hy
      exact (hs hxy).2
    have hder (y : Phys) : fderiv ℝ ψ y e = dy i φ (x,y) := by
      have h := ((hd.differentiable (by simp) (x,y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv
      exact congrArg (fun L : Phys →L[ℝ] ℝ => L e) h
    have h := hx.weak v hlt ψ hψ hψc hψs e
    simp_rw [hder] at h
    simpa [ψ,e,ite_smul] using h

/-- The ordered top test for each receiver word acts on the actual
mixed G1 representative. This comparison is local in both variables. -/
theorem ReceiverRows.identify {k : ℕ} {A : ℝ} {U : PartialWaveSpace k → Phys → K}
    (h : ReceiverRows k r s A U)
    {J : List (Fin (2*k+3)) → List (Fin 3) → PartialWaveSpace k × Phys → K}
    (hJ : IsMixedSobolevJet (k+1) 2 J)
    (he : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 r),
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), J [] [] (x,y) = U x y)
    (v : List (Fin 3)) (hv : v.length ≤ 2) (w : List (Fin (2*k+3))) (hw : w.length = k+2) :
    ∃ f : PartialWaveSpace k × Phys → K, MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ A ∧
      ∀ φ : PartialWaveSpace k × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball (0 : PartialWaveSpace k) r ×ˢ ball (0 : Phys) s →
        (-1 : ℝ)^w.length • (∫ z, mixedTestDerivX w φ z • J [] v z) = ∫ z, φ z • f z := by
  obtain ⟨P,hP,hp,rows⟩ := h
  have he' : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 r),
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), J [] [] (x,y) = P [] x y := by
    filter_upwards [he,hp] with x hx hx'
    filter_upwards [hx,hx'] with y hy hy'
    exact hy.trans hy'.symm
  obtain ⟨F,hF,hread,top⟩ := rows v hv
  obtain ⟨f,hf,hcost,test⟩ := top w hw
  refine ⟨f,hf,hcost,?_⟩
  intro φ hd hc hs
  obtain ⟨hd',hc',hs'⟩ := x_test w hd hc
  rw [← test φ hd hc hs,mixed_read hJ hP he' v hv hd' hc' (hs'.trans hs),
    test_read hF hread hd' hc' (hs'.trans hs)]

/-- The common cutoff receives no additional hypothesis on weak derivatives. -/
theorem receiver_trace (k : ℕ) (hr : 0 < r) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (J : List (Fin (2*k+3)) → List (Fin 3) → PartialWaveSpace k × Phys → K)
      (U : PartialWaveSpace k → Phys → K) (A B : ℝ),
      IsMixedSobolevJet (k+1) 2 J → mixedJetNormSq J (k+1) 2 ≤ A →
      (∃ P : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
        J [] [] z = P (‖z.1‖,z.2)) →
      ReceiverRows k r s B U →
      (∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 r),
        ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), J [] [] (x,y) = U x y) →
      ∃ G : List (Fin (2*k+3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
        IsMixedSobolevJet (k+2) 2 G ∧ mixedJetNormSq G (k+2) 2 ≤ C * max A B ∧
        (∃ P : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
          G [] [] z = P (‖z.1‖,z.2)) ∧
        (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
          z.1 ∈ ball 0 (r/2) → z.2 ∈ ball 0 (s/2) → G [] [] z = J [] [] z) ∧
        IsHilbertSobolevJet 2 (fun v => ⇑(mixedTrace G v 0)) ∧
        hilbertJetNormSq (fun v => ⇑(mixedTrace G v 0)) 2 ≤ C * max A B := by
  obtain ⟨C,hC,cut⟩ := cutoff_trace.{0} k 2 le_rfl hr hs
  refine ⟨C,hC,?_⟩
  intro K _ _ _ _ _ J U A B hJ hA hp hrows he
  refine cut K J (J [] []) (max A B) hJ (hA.trans (le_max_left _ _)) hp
    (.of_forall fun _ _ _ => rfl) ?_ ?_
  · intro w hw
    obtain ⟨f,hf,hB,ht⟩ := hrows.identify hJ he [] (Nat.zero_le _) w hw
    exact ⟨f,hf,hB.trans (le_max_right _ _),ht⟩
  intro w hw i v _ hv
  obtain ⟨f,hf,hB,ht⟩ := hrows.identify hJ he v hv (i::w) (by simp [hw])
  refine ⟨f,hf,hB.trans (le_max_right _ _),?_⟩
  intro φ hd hc hsup
  have hj : IsMixedSobolevJet (k+1) 0 (fun u (_ : List (Fin 3)) => J u v) :=
    ⟨fun u _ hu _ => hJ.memLp u v hu hv,fun u _ hu _ => hJ.weakX u v hu hv,
      fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  have hd' : ContDiff ℝ ∞ (dx i φ) :=
    (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hx := liftedDrift_iterated_mixed_identity hj w [] (by simpa using hw.le)
    (dx i φ) hd' (hc.fderiv_apply ℝ _)
  rw [List.append_nil] at hx
  have h := ht φ hd hc hsup
  change (-1 : ℝ)^(w.length+1) • (∫ z, mixedTestDerivX w (dx i φ) z • J [] v z) = _ at h
  rw [pow_succ',mul_smul,hx,neg_one_smul] at h
  simpa only [neg_neg] using congrArg Neg.neg h

end G2Top
end ThermalCrystals.Ground

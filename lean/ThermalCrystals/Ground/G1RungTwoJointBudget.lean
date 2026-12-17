import ThermalCrystals.Ground.G1RungTwoCommonRows
import ThermalCrystals.Ground.G1RungTwoCommonLaws
import ThermalCrystals.Ground.G1RungTwoCutBudget

/-! # One joint log tower for the two signed local costs -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- The same envelope controls every jointly equivalent tower. The
exceptional set of receivers is chosen before the real window top. -/
theorem g1_common_window_congr {K : Type} [NormedAddCommGroup K]
    {k : ℕ} {ε R : ℝ} {E : Phys → ℝ} {P U : ℕ → List (Fin 3) → ℝ → Phys → K}
    (hR : 0 < R)
    (eq : ∀ᵐ z ∂(volume : Measure (ℝ × Phys)), Real.exp z.1 ≤ 4*R →
      ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 → P j v z.1 z.2 = U j v z.1 z.2)
    (h : G1CommonWindowControl k ε R P E) : G1CommonWindowControl k ε R U E := by
  rw [Measure.volume_eq_prod] at eq
  have swap := (Measure.measurePreserving_swap (μ := (volume : Measure Phys))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae eq
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  filter_upwards [h.2.2.2,Measure.ae_ae_of_ae_prod swap] with y hy he
  intro v hv j hj t ht htR I
  have e : (fun x => P j v x y) =ᵐ[volume.restrict I] (fun x => U j v x y) := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Icc] with x hx hxI
    have hx' : Real.exp x ≤ t := (Real.exp_le_exp.mpr hxI.2).trans_eq (Real.exp_log ht)
    exact hx (show Real.exp x ≤ 4*R by linarith) j hj v hv
  obtain ⟨hm,hmass⟩ := hy v hv j hj t ht htR
  refine ⟨hm.ae_eq e,le_of_eq_of_le (integral_congr_ae ?_) hmass⟩
  filter_upwards [e] with x hx
  exact congrArg (fun a : K => ‖a‖^2) hx.symm

/-- The cap is fixed before the Hilbert space, the cell and all
representatives. Both the originally supplied sum and its strongly
measurable version have the same receiver envelope. The two weak laws
can be supplied afterwards on the original signed rows. -/
theorem g1_rungTwo_joint_budget (k : ℕ) {R ε₀ ε : ℝ}
    (hR : 0 < R) (hgap : ε₀ < ε) (hε : 0 ≤ ε)
    {χ : Phys → ℝ} (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {Y : Set Phys} (hY : MeasurableSet Y) (hs : tsupport χ ⊆ Y) (A B : ℝ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
      (V W : ℕ → List (Fin 3) → ℝ → Phys → K),
      G1LocalShellCost k R ε₀ A Y V → G1LocalShellCost k R ε₀ B Y W →
      let U := fun j v x y => g1ReceiverCut χ Y V j v x y + g1ReceiverCut χ Y W j v x y
      ∃ (P : ℕ → List (Fin 3) → ℝ → Phys → K) (E : Phys → ℝ),
      (∀ j v, StronglyMeasurable (fun z : ℝ × Phys => P j v z.1 z.2)) ∧
      (∫ y, E y ^ 2) ≤ M₀^2 ∧ G1CommonWindowControl k ε R P E ∧
      G1CommonWindowControl k ε R U E ∧
      (∀ᵐ z ∂(volume : Measure (ℝ × Phys)), Real.exp z.1 ≤ 4*R →
        ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 → P j v z.1 z.2 = U j v z.1 z.2) ∧
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), ‖z.1‖ ≤ 4*R →
        ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 →
          P j v (Real.log ‖z.1‖) z.2 = U j v (Real.log ‖z.1‖) z.2) ∧
      ((∀ j ≤ k+1, ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 R),
        IsHilbertSobolevJetOn Y 2 (fun v => V j v (Real.log ‖x‖)) ∧
        IsHilbertSobolevJetOn Y 2 (fun v => W j v (Real.log ‖x‖))) →
      (∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys),
        ∀ j < k+1, HasLogShellDerivativeOn (Iio (Real.log (2*R)))
          (fun x => U j v x y) (fun x => U (j+1) v x y)) →
       G1RungTwoSlicedData k ε R P E) := by
  obtain ⟨D,_,cut⟩ := g1_receiver_cut_window hd hc
  obtain ⟨C,_,sliced⟩ := g1_rungTwo_paid_sliced k
  let a := fun (_ : ℕ) w => D w * A
  let b := fun (_ : ℕ) w => D w * B
  let M₀ := Real.sqrt (g1CommonWindowSq (Real.log (2*R)) ε₀ ε
    (∑ i : G1WindowIndex k, g1WindowSlotMass C a b i))
  refine ⟨M₀,Real.sqrt_nonneg _,?_⟩
  intro K _ _ V W hV hW U
  have paid (j : ℕ) (hj : j ≤ k+1) (w : List (Fin 3)) (hw : w.length ≤ 2)
      (t : ℝ) (ht : 0 < t) (htR : t ≤ 2*R) :
      G1PairedShell k t ε₀ (a j w) (b j w) (U j w) := by
    have cv := cut (k := k) hY t ε₀ A ht (V j) w hw (hV t ht htR j hj)
    have cw := cut (k := k) hY t ε₀ B ht (W j) w hw (hW t ht htR j hj)
    exact ⟨_,_,cv.1,cw.1,cv.2,cw.2,.of_forall fun _ => rfl⟩
  obtain ⟨P,hm,he,hl,hP⟩ := g1_rungTwo_common_rows k hR a b U paid
  obtain ⟨E,hE,control,data⟩ := sliced R ε₀ ε hR hgap hε a b K P (fun j _ v _ => hm j v) hP
  refine ⟨P,E,hm,hE,control,g1_common_window_congr hR he control,he,hl,?_⟩
  intro jets radial
  refine data (g1_common_log_law hR he radial) (g1_common_receiver_law hR hl ?_)
  intro j hj
  filter_upwards [jets j hj] with x hx
  exact (shellRates_global_cutoff_jet hY hx.1 hd hc hs).add (shellRates_global_cutoff_jet hY hx.2 hd hc hs)

end ThermalCrystals.Ground

import ThermalCrystals.Ground.G2TopReceiverIdentify
import ThermalCrystals.Ground.G2TopReceiverPromotion
import ThermalCrystals.Ground.G2TopSourceChart
import ThermalCrystals.Ground.GenericMultiplierGroundTagPoles
import ThermalCrystals.Ground.TheoremJBSourceMultiplier

/-! # Join the signed physical source and take its mixed trace -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- Use the G1 representative, the signed upper rows and the lower action
on their common open chart. The three observation radii are independent.
Only the chart cutoff reduces the radii, and no second mask is applied. -/
theorem g2_top_receiver_physical {Λ : Lattice} (M : NeutralMotif Λ)
    (c R : Phys) (hRc : R ≠ c) {D δ : ℝ} (hD : 0 < D) (sep : ChartSeparated M c D)
    (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∃ L₀ : ℕ,
    ∀ (r s ε : ℝ), 0 < r → r ≤ L → 0 < s → s ≤ L → 0 < ε → ε < 1/2 →
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ L/2 →
    ∀ (Z ζ oG oB oL : ℝ) (k : ℕ) (C A : ℝ) (BT BL : Fin k → ℝ),
      (∀ e, 0 ≤ BT e) → (∀ e, 0 ≤ BL e) →
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (a : Fin (2*k+1)),
      let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
      let rem := E.g2TopRemainder hN g η c R Z ζ oB δ k
      let slot := E.g2TopLowerSlot hN g η c R Z ζ oL δ k a
      let f := E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a
      let W := E.twoHoleWeightW1Mul η c R Z ζ oG .one
      G2Top.ReceiverRows k r s A (fun x y =>
        -(Real.exp (twoHoleKappa Z k * ‖x‖) * (‖x‖⁻¹ ^ k)) •
          angCoeff ⟨k,a⟩ (fun z => rem (z,y)) ‖x‖) →
      G2Top.LowerRows k r s ε BT BL (fun e t y =>
        ∑ ι : Fin (k-e.val) → Fin 3, slot e.val ι t y) →
      ∀ J : List (Fin (2*k+3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
      IsMixedSobolevJet (k+1) 2 J → mixedJetNormSq J (k+1) 2 ≤ C^2 →
      (∃ p : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
        J [] [] z = p (‖z.1‖,z.2)) →
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
        J [] [] z = E.twoHoleDepthSmoothMask c R δ 0 (W (f z))) →
      ∃ G : List (Fin (2*k+3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
        IsMixedSobolevJet (k+2) 2 G ∧ mixedJetNormSq G (k+2) 2 ≤ P ∧
        (∃ p : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
          G [] [] z = p (‖z.1‖,z.2)) ∧
        (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
          z.1 ∈ ball 0 (r/2) → z.2 ∈ ball 0 (s/2) →
          G [] [] z = E.twoHoleDepthSmoothMask c R δ 0 (f z)) ∧
        IsHilbertSobolevJet 2 (fun v => ⇑(mixedTrace G v 0)) ∧
        hilbertJetNormSq (fun v => ⇑(mixedTrace G v 0)) 2 ≤ P := by
  obtain ⟨L,hL,L₀,chart⟩ := g2_top_source_chart M c R hRc hD sep hδ
  refine ⟨L,hL,L₀,?_⟩
  intro r s ε hr hrL hs hsL hε hε' η ρ hη hρ Z ζ oG oB oL k C A BT BL hT hB
  let μ := fun e : Fin k => twoHoleKappa Z k - twoHoleKappa Z e.val
  obtain ⟨B,_,promote⟩ := G2Top.promote_lower k hr hε hε' μ BT BL hT hB
  obtain ⟨T,hT',trace⟩ := G2Top.receiver_trace k hr hs
  refine ⟨T * max (C^2) (2*(A+B)),mul_nonneg hT' ((sq_nonneg _).trans (le_max_left _ _)),?_⟩
  intro l hl hl₀ E hN g a K rem slot f W upper lower J hJ hcost hp hbase
  have hW : W = ContinuousLinearMap.id ℂ K := by
    change E.twoHoleWeightMul η c R Z ζ oG 0 0 = _
    unfold GroundCell.twoHoleWeightMul
    simp only [Real.rpow_zero,mul_one,spectatorMul'_const,Complex.ofReal_one,one_smul]
    rfl
  simp only [hW,ContinuousLinearMap.id_apply] at hbase
  let V := fun (e : ℕ) (t : ℝ) (y : Phys) => ∑ ι : Fin (k-e) → Fin 3, slot e ι t y
  let U := fun (x : PartialWaveSpace k) (y : Phys) =>
    -(Real.exp (twoHoleKappa Z k * ‖x‖) * (‖x‖⁻¹ ^ k)) •
      angCoeff ⟨k,a⟩ (fun z => rem (z,y)) ‖x‖ +
    ∑ e : Fin k, Real.exp (μ e * ‖x‖) • V e.val ‖x‖ y
  have hU : G2Top.ReceiverRows k r s (2*(A+B)) U :=
    upper.add (promote K s (fun e => V e.val) lower)
  have he : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 r),
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), J [] [] (x,y) = U x y := by
    have hc := chart r s hrL hsL η hη hρ l hl hl₀ E hN g Z ζ oB oL k a
    have hb := hbase
    simp only [GroundCell.twoHoleDepthSmoothMask,pow_zero,div_one] at hb
    rw [Measure.volume_eq_prod] at hc hb
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hc),
      ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hb),ae_restrict_mem measurableSet_ball]
      with x hcx hbx hx
    filter_upwards [ae_restrict_of_ae hcx,ae_restrict_of_ae hbx,ae_restrict_mem measurableSet_ball]
      with y hcy hby hy
    refine (hby hx hy).trans (((hcy hx hy).2.2).trans ?_)
    exact congrArg (fun z : K => -(Real.exp (twoHoleKappa Z k * ‖x‖) * (‖x‖⁻¹ ^ k)) •
      angCoeff ⟨k,a⟩ (fun q => rem (q,y)) ‖x‖ + z)
      (Fin.sum_univ_eq_sum_range (fun e : ℕ =>
        Real.exp ((twoHoleKappa Z k - twoHoleKappa Z e) * ‖x‖) • V e ‖x‖ y) k).symm
  obtain ⟨G,hG,hP,hp',hb,ht,htrace⟩ := trace K J U (C^2) (2*(A+B)) hJ hcost hp hU he
  refine ⟨G,hG,hP,hp',?_,ht,htrace⟩
  filter_upwards [hb,hbase] with z hz hz' hx hy
  exact (hz hx hy).trans (hz' (ball_subset_ball (by linarith : r/2 ≤ r) hx)
    (ball_subset_ball (by linarith : s/2 ≤ s) hy))

end ThermalCrystals.Ground

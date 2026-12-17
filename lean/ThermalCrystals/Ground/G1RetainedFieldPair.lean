import ThermalCrystals.Ground.G1RetainedModeRows

/-! # The two measured field powers and the tight receiver jet -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

set_option maxHeartbeats 1500000 in
/-- The wide square carries one smooth gate and two field factors.
It pairs with the bare jet for interpolation. The tight jet is the
contraction of the single-field jet, with equality on every row. -/
theorem g1_retained_field_pair (m : ℕ) (Z : ℝ) {rB sB b C ε : ℝ}
    (hb : 0 < b) (hr : b < min rB 1 / 4) (hs : b < sB)
    (hC : 0 ≤ C) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) {hn : 2 ≤ M.q*l^3} {c R : Phys} {ζ δ o ρ Csh : ℝ}
      {η : NeutralSmear}, 0 < δ → GreenSmear ρ η.profile →
    TwoHoleTailCell M c R Z ζ m (m+1) 1 (ε/2) (δ/4) rB sB o η ρ Csh C l hl E hn →
    ∀ d ≤ m, ∀ a : Fin (2*d+1),
      let F := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .field
      let J := E.twoHolePhysicalSmoothMask c R δ
      let P := E.twoHolePhysicalSmoothMask c R (2*δ)
      let f := E.twoHoleLiftedMode hn c R Z ζ d a
      ∃ U V, G1RetainedModeJet (d := d) b D (fun z => J (F (f z))) U ∧
        G1RetainedModeJet (d := d) b D (fun z => J (F (F (f z)))) V ∧
        G1RetainedModeJet (d := d) b D (fun z => P (F (f z)))
          (fun i v z => P (U i v z)) := by
  obtain ⟨D,hD,rows⟩ := g1_retained_mode_rows m Z hb hr hs hC he he'
  refine ⟨D,hD,?_⟩
  intro Λ M l hl E hn c R ζ δ o ρ Csh η hδ hη cell d hd a F J P f
  obtain ⟨U,jet,cost,base⟩ := rows E hη cell d hd a .one
  obtain ⟨V,square⟩ := rows E hη cell d hd a .field
  let S := Λ.supercell l hl
  let K := ColumnSpace' S (M.q*l^3-2)
  have one : E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .one = ContinuousLinearMap.id ℂ K := by
    change E.twoHoleWeightMul η c R Z ζ (o+ρ) 0 0 = _
    unfold GroundCell.twoHoleWeightMul
    simp only [Real.rpow_zero,mul_one,spectatorMul'_const,Complex.ofReal_one,one_smul] <;> rfl
  have wide : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)).restrict (ball 0 b),
      U [] [] z = J (F (f z)) := by
    filter_upwards [base] with z hz
    rw [one] at hz
    change U [] [] z = J ((ContinuousLinearMap.id ℂ K) (F (f z))) at hz
    simpa only [ContinuousLinearMap.id_apply] using hz
  let L := P.restrictScalars ℝ
  have hL : ‖L‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le S (M.q*l^3-2) (cellPoint S c) (cellPoint S R)
      ((2*δ)/(l:ℝ))
  refine ⟨U,V,⟨jet,cost,wide⟩,square,jet.map_clm L,?_,?_⟩
  · have hsq : ‖L‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
    exact (mixedJetNormSq_map_clm_le jet L).trans
      ((mul_le_of_le_one_left (mixedJetNormSq_nonneg _ _ _) hsq).trans cost)
  filter_upwards [wide] with z hz
  exact (congrArg (fun v => P v) hz).trans
    (E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl _)

end ThermalCrystals.Ground

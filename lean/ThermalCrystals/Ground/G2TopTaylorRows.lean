import ThermalCrystals.Ground.G2TopTaylorCost
import ThermalCrystals.Ground.G2TopTaylorT2
import ThermalCrystals.Ground.G2TopReceiverLowerMatch

/-! # Lower signed receiver rows at all degrees -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- At degree d and input band e the cost uses the full finite index
of Taylor words, harmonics and ordered receiver splits. Choose all rates
before the cell. The two observations share only the literal lower slot
on the common receiver ball. The zero degree has empty lower index. -/
theorem g2_top_taylor_rows :
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
      (r₀ s₀ : ℝ), TwoHoleCentreData M c p_R r₀ s₀ →
      ∀ (m₀ : ℕ) (ε δ oB oL : ℝ), 0 < ε → ε < 1/2 → 0 < δ → 0 < oB → 0 < oL →
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ u : ℝ, 0 < u ∧ ∃ v : ℝ, 0 < v ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ (r s rB sB rL sL : ℝ), 0 < r → r ≤ u → r ≤ 1 → r ≤ r₀ → r ≤ oB →
        r ≤ rB → r ≤ rL → 0 < s → s ≤ v → s ≤ s₀ → s ≤ sB → s ≤ sL →
      ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
      ∀ (C_shift C B : ℝ), 0 ≤ C_shift → 0 ≤ C → 0 ≤ B →
      ∃ L₀ : ℕ, ∃ BT BL : (d : Fin (m₀+1)) → Fin d.val → ℝ,
        (∀ d e, 0 ≤ BT d e) ∧ (∀ d e, 0 ≤ BL d e) ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
          (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
          (d : Fin (m₀+1)) (a : Fin (2*d.val+1)),
          let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
          let J₁ := E.twoHolePhysicalSmoothMask c R (2*δ)
          let W := E.twoHoleWeightW1Mul η c R Z ζ (oL+ρ) .field
          let slot := E.g2TopLowerSlot hN g η c R Z ζ (oL+ρ) δ d.val a
          TwoHoleTailCell M c R Z ζ m₀ (2*m₀+2) 1 ε δ rB sB oB η ρ C_shift C l hl E hN →
          (∀ e : Fin d.val, ∀ β : Fin (2*e.val+1),
            ∃ J : List (Fin (2*e.val+3)) → List (Fin 3) → PartialWaveSpace e.val × Phys → K,
              IsMixedSobolevJet (e.val+3) 2 J ∧ mixedJetNormSq J (e.val+3) 2 ≤ B^2 ∧
              (∃ p : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace e.val × Phys)),
                J [] [] z = p (‖z.1‖,z.2)) ∧
              (∀ᵐ z ∂(volume : Measure (PartialWaveSpace e.val × Phys)),
                z.1 ∈ ball 0 rL → z.2 ∈ ball 0 sL →
                J [] [] z = J₁ (W (E.twoHoleLiftedMode hN c R Z ζ e.val β z)))) →
          G2Top.LowerRows d.val r s ε (BT d) (BL d) (fun e t y =>
            ∑ ι : Fin (d.val-e.val) → Fin 3, slot e.val ι t y) := by
  intro Λ M c p_R r₀ s₀ data m₀ ε δ oB oL _ _ hδ hoB hoL R Z ζ
  obtain ⟨L,hL,ρ₀,hρ₀,action⟩ := g2_top_taylor_signed M c p_R data hδ m₀
  have hr₀ := data.r₀_pos
  obtain ⟨Lm,hLm,L₀,matchRows⟩ := g2_top_lower_rows_iff M c R data.ne_centre
    (show 0 < 4*r₀ by positivity) data.sep_c hδ
  refine ⟨1,zero_lt_one,min L Lm,lt_min hL hLm,min ρ₀ (Lm/2),lt_min hρ₀ (half_pos hLm),?_⟩
  intro r s rB sB rL sL hr _ hr1 _ _ hrB hrL hs hs' hs₀ hsB hsL
    η ρ hη hρ C_shift C B _ hC _
  obtain ⟨hsA,hsM⟩ := le_min_iff.mp hs'
  obtain ⟨hρA,hρM⟩ := le_min_iff.mp hρ
  obtain ⟨LT,DT,hDT,actT⟩ := action s oB hs hs₀ hsA hoB η hη hρA
  obtain ⟨LX,DX,hDX,actX⟩ := action s oL hs hs₀ hsA hoL η hη hρA
  choose D hD project using fun d : Fin (m₀+1) => g2_top_taylor_T2 d.val Z hr hr1
  let BT := fun (d : Fin (m₀+1)) (e : Fin d.val) => g2TaylorCost e (DT d.val e) (D d e*(2*C))
  let BL := fun (d : Fin (m₀+1)) (e : Fin d.val) => g2TaylorCost e (DX d.val e) B
  refine ⟨max L₀ (max LT LX),BT,BL,fun _ _ => Real.sqrt_nonneg _,fun _ _ => Real.sqrt_nonneg _,?_⟩
  intro l hl hl₀ E hN g d a K J₁ W slot tail lift
  have hk : d.val ≤ m₀ := Nat.lt_succ_iff.mp d.isLt
  obtain ⟨hlm,hlt,hlx⟩ := (show L₀ ≤ l ∧ LT ≤ l ∧ LX ≤ l by
    simpa only [max_le_iff] using hl₀)
  have proj := project d tail hC hk (by omega) hrB hsB
  apply (matchRows r s ε oB oL hsM η hη hρM d.val (BT d) (BL d)
    l hl hlm E hN g Z ζ a).mpr
  constructor
  · intro e v hv
    obtain ⟨P,jetT,zeroT,termsT⟩ := actT l hl hlt E hN g d.val hk a e
    choose F hF rows using proj e
    obtain ⟨A,hA,readT⟩ := termsT v hv
    have hCe : 0 ≤ D d e * (2*C) := mul_nonneg (hD d e) (by positivity)
    obtain ⟨u,hu,read⟩ := g2_top_taylor_log (ε := ε) (s := s) e hr hCe (hDT d.val e) v hv A F hA rows
    refine ⟨fun w t => P (fun β z => F β z t) w,u,?_,hu,?_⟩
    · filter_upwards [ae_all_iff.mpr hF] with t ht htr
      refine ⟨jetT (fun β z => F β z t) (fun β => (ht β htr).1),?_⟩
      filter_upwards [ae_all_iff.mpr (fun β => (ht β htr).2),ae_restrict_mem measurableSet_ball]
        with y hy hy'
      exact zeroT (fun β z => F β z t) y hy' t hy
    · filter_upwards [read] with t ht htr
      filter_upwards [ht htr,ae_restrict_mem measurableSet_ball] with y hy hy'
      exact hy.trans (readT (fun β z => F β z t) y hy').symm
  · intro e v hv
    obtain ⟨Q,jetX,zeroX,termsX⟩ := actX l hl hlx E hN g d.val hk a e
    choose J hj cost _profile base using lift e
    obtain ⟨A,hA,readX⟩ := termsX v hv
    obtain ⟨trace,read,G,hG,budget,level⟩ :=
      g2_top_taylor_cartesian (r := r) (s := s) e (hDX d.val e) v hv A hA J hj cost
    let H := fun X β w => ⇑(mixedTrace (J β) w X)
    have literal (β : Fin (2*e.val+1)) :
        ∀ᵐ X ∂(volume : Measure (PartialWaveSpace e.val)).restrict (ball 0 r),
          ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
            H X β [] y = J₁ (W (E.twoHoleLiftedMode hN c R Z ζ e.val β (X,y))) := by
      have b := base β
      rw [Measure.volume_eq_prod] at b
      filter_upwards [read β,ae_restrict_of_ae (Measure.ae_ae_of_ae_prod b),
        ae_restrict_mem measurableSet_ball] with X hx hb hx'
      filter_upwards [hx,ae_restrict_of_ae hb,ae_restrict_mem measurableSet_ball] with y hy hy' hys
      exact hy.trans (hy' (ball_subset_ball hrL hx') (ball_subset_ball hsL hys))
    refine ⟨fun w X => Q (H X) w,G,?_,hG,budget,?_⟩
    · filter_upwards [ae_all_iff.mpr literal] with X hx
      refine ⟨jetX (H X) (fun β => trace β X),?_⟩
      filter_upwards [ae_all_iff.mpr hx,ae_restrict_mem measurableSet_ball] with y hy hys
      exact zeroX (H X) y hys ‖X‖ hy
    · filter_upwards [level] with X hx
      filter_upwards [hx,ae_restrict_mem measurableSet_ball] with y hy hy'
      exact hy.trans (readX (H X) y hy').symm

end ThermalCrystals.Ground

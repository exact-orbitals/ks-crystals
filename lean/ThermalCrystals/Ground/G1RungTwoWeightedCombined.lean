import ThermalCrystals.Ground.G1RungTwoWeightedShell
import ThermalCrystals.Ground.G1PhysicalShellLift
import ThermalCrystals.Ground.G1RungTwoIntegratedSource
import ThermalCrystals.Ground.G1RungTwoPaidBase
import ThermalCrystals.Ground.G1RungTwoUpperLog
import ThermalCrystals.Ground.G1RungTwoCutLog
import ThermalCrystals.Ground.G1RungTwoJointBudget

/-! # A common depth-two receiver envelope for all degrees and weights -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine

/-- Project the recombined physical tower in dimension 2k+3.
All log and receiver tests share the same representative. The cap
depends on the degree and cutoff and precedes the cell and harmonic. -/
theorem g1_rungTwo_weighted_combined {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys)
    (hRc : R ≠ c) (k : ℕ) {D δ : ℝ} (hD : 0 < D) (sep : ChartSeparated M c D) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧
    ∀ {r s T : ℝ}, 0 < r → r ≤ 1 → r ≤ L → 0 < s → s ≤ L →
      r ≤ T/4 → s < T/4 → s + T ≤ ‖R-c‖/2 → T+T ≤ D →
      ‖toCoordCLM Λ‖ * (T+T) < δ/4 →
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ L/2 → r + ρ < T →
    ∀ {C ε₀ ε : ℝ}, 0 ≤ C → ε₀ < ε → 0 ≤ ε →
    ∀ {θ : Phys → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ ball 0 s →
    ∃ L₀ : ℕ, ∃ N : ℝ, 0 ≤ N ∧
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ hN : 2 ≤ M.q*l^3,
    let S := Λ.supercell l hl
    ∀ E : GroundCell M l hl, T < greenInjectivityRadius S →
    4*(((δ/4)/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R) →
    ∀ (g : GreenLocalRepresentative S E.cell.green)
      {m₀ j₀ : ℕ} {ζ q_max rB sB o C_shift : ℝ},
    let Z := centreCharge M c
    TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε₀ δ rB sB o η ρ C_shift C l hl E hN →
    1 ≤ q_max → k ≤ m₀ → k+1 ≤ j₀ → r ≤ rB → s ≤ sB → r ≤ o →
    ∀ (w : TwoHoleWeightW1) (a : Fin (2*k+1)),
    let K := ColumnSpace' S (M.q*l^3-2)
    ∃ (P : ℕ → List (Fin 3) → ℝ → Phys → K) (F : Phys → ℝ),
      (∀ j v, StronglyMeasurable (fun z : ℝ × Phys => P j v z.1 z.2)) ∧
      (∫ y, F y ^ 2) ≤ N^2 ∧ G1CommonWindowControl k ε (r/4) P F ∧
      (∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys),
        ∀ j < k+1, HasLogShellDerivativeOn (Iio (Real.log (2*(r/4))))
          (fun x => P j v x y) (fun x => P (j+1) v x y)) ∧
      (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 (r/4)),
        IsHilbertSobolevJet 2 (fun v y => P 0 v (Real.log ‖X‖) y)) ∧
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
        z.1 ∈ ball 0 (r/4) → z.2 ∈ ball 0 s → θ z.2 = 1 →
        P 0 [] (Real.log ‖z.1‖) z.2 = E.twoHolePhysicalSmoothMask c R (2*δ)
          (E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) w
            (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a z))) := by
  classical
  obtain ⟨L,hL,LI,identify⟩ := g1_rungTwo_projection_identity M c R hRc hD sep hδ
  refine ⟨L,hL,?_⟩
  intro r s T hr hr1 hrL hs hsL hrT hsT hsep hTD hfit η ρ hη hρ hrρ C ε₀ ε hC hgap hε
    θ hdθ hcθ hsθ
  have hr4 : 0 < r/4 := by positivity
  let Y := ball (0 : Phys) s
  have hY : MeasurableSet Y := measurableSet_ball
  obtain ⟨LP,A,hA,shell⟩ := g1_rungTwo_weighted_shell M c R hRc η hη k hC
  choose Dp hDp project using fun j : ℕ =>
    g2_top_joint_log_cost k j (twoHoleKappa (centreCharge M c) k) 1 hr
  let Q := ∑ j ∈ Finset.range (k+2), Dp j
  obtain ⟨N,hN₀,budget⟩ := g1_rungTwo_joint_budget k hr4 hgap hε hdθ hcθ hY hsθ (Q*A) 0
  refine ⟨max LI LP,N,hN₀,?_⟩
  intro l hl hl₀ hN S E hinj hdist g m₀ j₀ ζ q_max rB sB o C_shift Z tail hq hk hj₀ hrB hsB ho w a K
  obtain ⟨hlI,hlP⟩ := max_le_iff.mp hl₀
  obtain ⟨H,raw,rows⟩ := shell hδ hr hr1 hrT hs hsT hsep hrρ hfit sep hTD l hl hlP hN E
    hinj hdist g tail hq hk hj₀ hrB hsB ho w
  let V := fun i v x y => g1LogLiftTower k a (twoHoleKappa Z k) (fun _ => 1) 1
    (fun q z => H q v (z,y)) i x
  have cost : G1LocalShellCost k (r/4) ε₀ (Q*A) Y V := by
    intro t ht htR j hj v hv
    have htr : t ≤ r/2 := by linarith only [htR]
    let u := fun i => H i v
    obtain ⟨hm,hbound⟩ := project j K a Y hY u t A (-ε₀) ht htr hA
      (fun i hi => (rows t ht htr).2.2 v hv i (hi.trans hj))
    have hle : Dp j ≤ Q := Finset.single_le_sum (f := Dp) (fun i _ => hDp i)
      (Finset.mem_range.mpr (by omega))
    exact ⟨hm,hbound.trans (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (hDp j) hA) (Real.rpow_nonneg ht.le _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hA)
        (Real.rpow_nonneg ht.le _)) 2)⟩
  obtain ⟨bottom,logs⟩ := g1_rungTwo_upper_log (s := s) k hr a (twoHoleKappa Z k) H (by
    intro t ht htr O Y' μ
    obtain ⟨base,weak,mass⟩ := rows t ht htr
    refine ⟨base,?_⟩
    intro v hv i hi
    exact ⟨(mass v hv i hi.le).1,(mass v hv (i+1) hi).1,weak v hv i hi⟩)
  -- There is no residual lower sum after recombination.
  let O : ℕ → List (Fin 3) → ℝ → Phys → K := fun _ _ _ _ => 0
  have zeroCost : G1LocalShellCost k (r/4) ε₀ 0 Y O := by
    intro t ht htr j hj v hv X G
    exact ⟨MemLp.zero',by simp [G,O]⟩
  obtain ⟨P,F,hm,hF,control,_,he,hlift,_⟩ := budget K V O cost zeroCost
  let Uc := fun j v x y => g1ReceiverCut θ Y V j v x y + g1ReceiverCut θ Y O j v x y
  have radial := g1_rungTwo_cut_log (k := k) (L := Real.log (2*(r/4))) θ hY V O logs (by
    intro v hv
    refine .of_forall fun _ => ⟨fun _ _ => locallyIntegrableOn_zero,?_⟩
    intro i hi φ hd hc hφ
    simp [O])
  have bot : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 (r/4)),
      IsHilbertSobolevJet 2 (fun v y => Uc 0 v (Real.log ‖X‖) y) := by
    have hz : IsHilbertSobolevJetOn Y 2 (fun _ : List (Fin 3) => fun _ => (0 : K)) := by
      refine ⟨fun _ _ => MemLp.zero',?_⟩
      intro w hw φ hd hc hφ x
      simp
    filter_upwards [bottom] with x hx
    exact (shellRates_global_cutoff_jet hY hx hdθ hcθ hsθ).add (shellRates_global_cutoff_jet hY hz hdθ hcθ hsθ)
  refine ⟨P,F,hm,hF,control,g1_common_log_law (k := k) hr4 he radial,
    g1_common_receiver_law (k := k) (V := fun _ => P 0) (U := fun _ => Uc 0)
      hr4 (hlift.mono fun _ h ht _ _ => h ht 0 (Nat.zero_le _)) (fun _ _ => bot) 0 (Nat.zero_le _),?_⟩
  let U := E.g1RungTwoPaidSplit hN g η c R Z ζ (o+ρ) δ k
  let W := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) w
  let G := fun z => W (U z)
  -- The unit instance provides the unweighted sphere integrability needed
  -- for the Bochner integral. It is never used to bound a weighted norm.
  obtain ⟨H₀,raw₀,rows₀⟩ := shell hδ hr hr1 hrT hs hsT hsep hrρ hfit sep hTD l hl hlP hN E
    hinj hdist g tail hq hk hj₀ hrB hsB ho .one
  have hW₀ : E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .one = ContinuousLinearMap.id ℂ K := by
    change E.twoHoleWeightMul η c R Z ζ (o+ρ) 0 0 = _
    unfold GroundCell.twoHoleWeightMul
    simp only [Real.rpow_zero,mul_one,spectatorMul'_const,Complex.ofReal_one,one_smul]
    rfl
  have spheres := g1_rungTwo_joint_spheres k (s := s) hr U (by
    intro t ht htr
    have hO : IsOpen (g1RungTwoAnnulus t) :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    refine (((rows₀ t ht htr).2.2 [] (by simp) 0 (Nat.zero_le _)).1).ae_eq ?_
    filter_upwards [ae_restrict_of_ae raw₀,ae_restrict_mem (hO.measurableSet.prod hY)] with z hz hm
    have hxr : z.1 ∈ ball 0 r := mem_ball_zero_iff.mpr (hm.1.2.trans_le (by linarith only [htr]))
    have hz' := hz hxr hm.2
    change H₀ 0 [] z = E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .one (U z) at hz'
    rw [hW₀, ContinuousLinearMap.id_apply] at hz'
    exact hz')
  have paid := g1_rungTwo_paid_base k a (twoHoleKappa Z k) (s := s) hr (fun i => H i [])
    G (fun _ => 0) (fun _ _ => 0)
    (fun t ht htr => ((rows t ht htr).2.2 [] (by simp) 0 (Nat.zero_le _)).1)
    (by
      filter_upwards [raw] with z hz hx hy
      change G z = H 0 [] z + (0 : K)
      rw [add_zero]
      exact (hz hx hy).symm)
    (.of_forall fun z _ _ => by
      simp only [g1CutoffLift, angCoeff]
      constructor
      · refine (integrable_const (0 : K)).congr (.of_forall fun θ => ?_)
        exact (smul_zero (Yk ⟨k,a⟩ (θ : Phys))).symm
      · let c₁ := -(1 * Real.exp (twoHoleKappa Z k * ‖z.1‖)) * 1
        let c₂ := ‖z.1‖⁻¹ ^ k
        let S₁ := sphere (0 : Phys) 1
        let Q₁ : S₁ → K := fun θ => Yk ⟨k,a⟩ θ • (0 : K)
        change (0 : K) = c₁ • c₂ • (∫ θ, Q₁ θ ∂sphMeasure)
        have hq : (∫ θ, Q₁ θ ∂sphMeasure) = (0 : K) := by
          calc
            _ = ∫ _ : S₁, (0 : K) ∂sphMeasure :=
              integral_congr_ae (.of_forall fun θ => smul_zero (Yk ⟨k,a⟩ (θ : Phys)))
            _ = _ := integral_zero _ _
        rw [hq, smul_zero, smul_zero])
  have eq := identify r s hrL hsL η hη hρ l hl hlI E hN g Z ζ (o+ρ) k a
  filter_upwards [hlift,paid,eq,spheres] with z hz hp hsource hsph hx hy hθ
  have hx' := ball_subset_ball (show r/4 ≤ r by linarith only [hr]) hx
  have htop : ‖z.1‖ ≤ 4*(r/4) := by linarith only [hr,mem_ball_zero_iff.mp hx]
  have e : P 0 [] (Real.log ‖z.1‖) z.2 = Uc 0 [] (Real.log ‖z.1‖) z.2 :=
    hz htop 0 (Nat.zero_le _) [] (Nat.zero_le _)
  have comm := (E.g1_rungTwo_weight_transfer η hη c R Z ζ (o+ρ) (2*δ) w _ (BddSymbol.const 1)
    (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a z)).2
  rw [e,comm,hsource hx' hy,← g1CutoffLift_spectator k a (twoHoleKappa Z k) (fun _ => 1)
    (fun _ => 1) W U z (hsph hx' hy).2]
  simpa only [Uc,g1ReceiverCut,chartCutoffJet_nil,Y,indicator_of_mem hy,hθ,one_smul,V,O,G,U,W,add_zero] using
    (hp hx' hy).2.2

end ThermalCrystals.Ground

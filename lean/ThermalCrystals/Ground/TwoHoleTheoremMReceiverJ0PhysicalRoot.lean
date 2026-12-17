import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0RootEntry
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerRootRead
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1UniformTest
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerRootTest
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1UniformRatio

/-! # The physical empty word at J₀ from the unit W₁ test -/

/-! # The two G1 readouts of a single source on the test support -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic AxisBootstrap LiftRegularity
open private mode_gate from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
attribute [local instance] physicalFluxColumnReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S (M.q*l^(3:ℕ)-(2:ℕ))

/-- Multiply the equality on the support once. The target jet has its
own G1 bound. No norm estimate is transported through the ratio. -/
theorem m1_weight_source (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ L r s C : ℝ} (hδ : 0 < δ) (wt : TwoHoleWeightW1)
    (lr : L ≤ r) (ls : L ≤ s) (d : ℕ) (raw : Chart d → K)
    (src : Column (2*d+3) (Column 3 K)) (V : K →L[ℝ] K)
    {Yf Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K} :
    let P := fun w : TwoHoleWeightW1 => (twoHoleColumnMult S
      (E.twoHoleGateRep μ hμ c R Z ζ o w.exponents.1 w.exponents.2 δ 2)).restrictScalars ℝ
    let f := fun w z => E.twoHoleDepthSmoothMask c R δ 2
      (E.twoHoleWeightW1Mul μ c R Z ζ o w (raw z))
    (∀ v, V (P .field v) = P wt v) →
    TopZeroChartJet (d := d) (d+1) C r s (f .field) Yf →
    TopZeroChartJet (d := d) (d+1) C r s (f wt) Y →
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ ball 0 L → y ∈ ball 0 L → P .field (src x y) = Yf [] [] (x,y)) →
    ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ ball 0 L → y ∈ ball 0 L → P wt (src x y) = Y [] [] (x,y) := by
  intro P f ratio jf jw hit
  have act (w : TwoHoleWeightW1) (z : Chart d) : P w (raw z) = f w z := by
    unfold f
    rw [twoHoleDepthSmoothMask,show 8*δ/(2:ℝ)^2 = 2*δ by ring]
    exact (mode_gate E μ hμ c R Z ζ o hδ w).2 (raw z)
  have same : (fun z => V (Yf [] [] z)) =ᵐ[volume.restrict (ball (0 : Chart d) L)] Y [] [] := by
    filter_upwards [topZero_chart_jet_ball jf lr ls,topZero_chart_jet_ball jw lr ls] with z a b
    exact (congrArg V (a.trans (act .field z).symm)).trans
      ((ratio (raw z)).trans ((act wt z).trans b.symm))
  rw [EventuallyEq,ae_restrict_iff' measurableSet_ball,Measure.volume_eq_prod] at same
  filter_upwards [hit,Measure.ae_ae_of_ae_prod same] with x e a
  filter_upwards [e,a] with y h b hx hy
  have xy : (x,y) ∈ ball (0 : Chart d) L := by
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy)
  exact (ratio _).symm.trans ((congrArg V (h hx hy)).trans (b xy))

/-- Repeated wide observation on the twice-sharp test. -/
theorem m1_weight_cancel (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ) (wt : TwoHoleWeightW1) :
    let B := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
    let W := ((E.twoHolePhysicalSmoothMask c R δ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ o wt)).restrictScalars ℝ
    let P := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o
      wt.exponents.1 wt.exponents.2 δ 2)).restrictScalars ℝ
    ∀ v : K, W (W ((B.comp B) v)) = P (P v) := by
  intro B W P
  have left : ∀ v : K, P v = B (W v) := (E.m1_gate_actions μ hμ c R Z ζ o hδ wt).1
  have right (x : K) : W (B x) = P x := by
    change E.twoHolePhysicalSmoothMask c R δ (E.twoHoleWeightW1Mul μ c R Z ζ o wt
      (E.twoHolePhysicalSmoothMask c R (2*δ) x)) = P x
    rw [E.twoHoleWeightW1Mul_comm_mask μ hμ c R Z ζ o (2*δ) wt,
      E.twoHolePhysicalSmoothMask_comp_of_two_le' c R hδ le_rfl]
    exact ((mode_gate E μ hμ c R Z ζ o hδ wt).2 x).symm
  intro x
  have inner : W (B (B x)) = B (P x) :=
    (right (B x)).trans ((left (B x)).trans (congrArg B (right x)))
  exact (congrArg W inner).trans (right (P x))

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GateKinetic ColumnEngine TransverseDomain
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S N₂

open private m1_lift_weight from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 160000 in
/-- Keep the original field test and pass to the unit weight by the
same ratio. The bare lift at Jδ pays the critical kinetic remainder.
The output is the empty entry expected by m2_receiver_apply. -/
theorem m2_receiver_physical_root
    (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = N₂+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ C r L rG sG M₁ : ℝ} (hδ : 0 < δ)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile) (o : ℝ)
    (fit : ‖toCoordCLM S‖ * r < 1/2)
    (small : ∀ x ∈ ball (0 : Phys) r, ‖greenProjection S x‖ ≤ ((δ/2)/2)/(l:ℝ))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R (δ/2) z.1 z.2)
      (closedBall 0 r))
    (lr : L ≤ r) (lg : L ≤ rG) (ls : L ≤ sG)
    (d : ℕ) (i : Fin (2*d+1))
    (Yf Y : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K)
    {a b D : ℝ} {B : ℕ → ℝ} (F : PhysicalSecondTagFields Q a D B)
    (G : FullSpectatorFields Q b B) (ha : 0 < a) (hD : 1 ≤ D)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (cut : FieldTagCutoffs S) (U₀ : Lp Q.Carrier 2 (volume : Measure (Phys × Phys)))
    (rep : (fun z => Q.evaluation (U₀ z)) =ᵐ[volume] (E.physicalFrozenModeData hN F G cut U₀).value)
    (cx : ∀ x ∈ ball (0 : Phys) b, cut.χ (x+c) = 1)
    (cy : ∀ y ∈ ball (0 : Phys) b, cut.η (y+R) = 1)
    (hr : 0 < r) (rb : r ≤ b)
    (fineCont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R ((δ/2)/2) z.1 z.2)
      (closedBall 0 r))
    (ψ : Cutoff 3) (sψ : tsupport (⇑ψ) ⊆ ball 0 r)
    (χ₀ : Cutoff (2*d+3)) (ω : Cutoff 3)
    (sx : tsupport (⇑χ₀) ⊆ ball 0 L) (sy : tsupport (⇑ω) ⊆ ball 0 L)
    (flat : ∀ y ∈ tsupport (⇑ω), ψ y = 1)
    {rW A : ℝ} (lw : L ≤ rW)
    {U : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K} :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    let P := (twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 0 0 δ 2)).restrictScalars ℝ
    let H := P.compLpL 2 (volume : Measure Phys)
    let K₀ := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
    let W := fun t => ((E.twoHolePhysicalSmoothMask c R δ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t)).restrictScalars ℝ
    let J₀ := ((E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ).compLpL
      2 (volume : Measure Phys)
    let g₀ := m2ReceiverRootCost χ₀ ω (twoHoleKappa Z d) ζ C |A|
    PrincipalGaugedFrozenModes Q.evaluation (physicalEvaluation_injective Q)
      (F.lp 0 Fin.elim0) T (measurableSet_ball (x := (0 : Phys)) (ε := b)) b C Z ζ
      (E.physicalFrozenModeData hN F G cut U₀) →
    TopZeroChartJet (d := d) (d+1) M₁ rG sG (fun z =>
      E.twoHoleDepthSmoothMask c R δ 2 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .field
        (E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i z))) Yf →
    TopZeroChartJet (d := d) (d+1) M₁ rG sG (fun z =>
      E.twoHoleDepthSmoothMask c R δ 2 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one
        (E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i z))) Y →
    TopZeroChartJet (d := d) (d+3) A rW rW (fun z =>
      E.twoHolePhysicalSmoothMask c R δ (mode z)) U →
    ∃ w : energyGraph (2*d+3) J,
      (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 r →
        ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r →
          energyValue J w x y = E.twoHolePhysicalSmoothMask c R (δ/2)
            (E.twoHoleLiftedMode hN c R Z ζ d i (x,y))) ∧
    ∀ (gate : T.Carrier →L[ℝ] T.Carrier) (cmp : J.comp gate = H.comp J),
    ∀ N : T.Carrier →L[ℝ] T.Carrier,
      M2ReceiverEntry (d+2) J gate H cmp ((W .one).compLpL 2 volume) χ₀ ω
        (U [] []) (Y [] []) J₀ N g₀ (fun _ => 0) := by
  intro Z ζ mode I T J P H K₀ W J₀ g₀ modes jf jet bare
  have field : M1TowerWide (d := d) rW A (fun z => W .one (mode z)) U := by
    refine ⟨bare.1.of_le (by omega) le_rfl,
      (mixedJetNormSq_mono U (show d+2 ≤ d+3 by omega) (le_refl 2)).trans bare.2.1,?_⟩
    have same : W .one = (E.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ := by
      unfold W
      rw [E.twoHoleWeightW1Mul_one] <;> rfl
    rw [same]
    exact topZero_chart_jet_ball bare le_rfl le_rfl
  refine (E.m1_window_root_test (M₁ := M₁) hN green c R hδ Q
    μ hμ o fit small cont lr lg ls d i Yf F G ha hD mat ba cut U₀ rep cx cy hr rb fineCont ψ sψ
    modes jf).elim fun w test => ?_
  have read := test.1
  refine test.2.elim fun src test => ?_
  have hf := test.1
  refine test.2.elim fun Afr test => ?_
  refine test.elim fun cf original => ?_
  refine (E.m1_weight_ratio μ hμ c R Z ζ (o+ρ) hδ .one Q).elim fun V ratios => ?_
  refine ratios.elim fun Av ratios => ?_
  have actV := ratios.1
  have left := ratios.2.1
  have right := ratios.2.2.1
  have ratio := ratios.2.2.2
  have hit := E.m1_weight_source (C := M₁) (Yf := Yf) (Y := Y) μ hμ c R Z ζ (o+ρ) hδ .one
    lg ls d (E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i) src V ratio jf jet hf
  let rhs := originalDriftForcing J (twoHoleKappa Z d) (fun _ => 0) w +
    ((principalSecondTag I ζ C).comp T.toGraph.toContinuousLinearMap).compLpL 2 volume
      (energyTransverse J w) + src
  refine (m1_ratio_squared_test I (physicalEvaluation_injective Q) T ψ
    (W .field) V (W .one) Av actV left right (ball 0 r) w rhs Afr cf original).elim
    fun A₂ squared => ?_
  refine squared.elim fun cw law => ?_
  refine ⟨w,read,?_⟩
  intro gate cmp N
  let h := E.twoHoleGateRep μ hμ c R Z ζ (o+ρ) 0 0 δ 2
  refine (m1_lift_weight Q (E.twoHoleGateFirst μ hμ c R Z ζ (o+ρ) 0 0 δ 2)
    (E.twoHoleGateRep_perm μ hμ c R Z ζ (o+ρ) 0 0 δ 2)).elim fun Lq act => ?_
  have sym₀ : P.toLinearMap.IsSymmetric := fun x y =>
    congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleColumnMult S h)) x y)
  have lift := (E.m1_tower_root_gates μ hμ c R Z ζ (o+ρ) hδ Q).2.2.2.2
  have project := (E.m1_gate_actions μ hμ c R Z ζ (o+ρ) hδ .one).1
  have cancel := E.m1_weight_cancel μ hμ c R Z ζ (o+ρ) hδ .one
  have rf := E.m1_window_root_read (A := A) (U := U) hN c R Z ζ o μ hμ hδ lr lw d i .one
    (energyValue J w) field read
  have sharp : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ ball 0 L → y ∈ ball 0 L → P (energyValue J w x y) = K₀ (U [] [] (x,y)) := by
    filter_upwards [rf] with x a
    filter_upwards [a] with y e hx hy
    exact (project _).trans (congrArg K₀ (e hx hy))
  have col := F.m1_window_root_column (d := d) (L := L) ha hD P K₀
    (field.1.memLp [] [] (by simp) (by simp)) gate cmp w sharp
  have gated := col.1
  refine col.2.elim fun q qb => ?_
  have mq := qb.1
  have base := qb.2
  let V₀ := fun t e z => K₀ (U t e z)
  have nk : ‖K₀‖ ≤ 1 := by
    unfold K₀
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le ..
  have bound : mixedJetNormSq V₀ (d+3) 2 ≤ |A|^2 := by
    rw [sq_abs]
    exact (mixedJetNormSq_map_clm_le bare.1 K₀).trans
      ((mul_le_of_le_one_left (mixedJetNormSq_nonneg _ _ _)
        (pow_le_one₀ (norm_nonneg _) nk)).trans bare.2.1)
  have rad : ∃ t : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (Chart d)),
      V₀ [] [] z = t (‖z.1‖,z.2) := by
    obtain ⟨t,e⟩ := bare.2.2.1
    exact ⟨fun z => K₀ (t z),e.mono fun z h => congrArg K₀ h⟩
  have nj : ‖J₀‖ ≤ 1 := by
    let M₀ := (E.twoHolePhysicalSmoothMask c R (8*δ)).restrictScalars ℝ
    refine M₀.norm_compLpL_le.trans ?_
    unfold M₀
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le ..
  have supp : tsupport (⇑χ₀) ×ˢ tsupport (⇑ω) ⊆ ball (0 : Chart d) L := by
    intro z e
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp (sx e.1)) (mem_ball_zero_iff.mp (sy e.2))
  refine m2_receiver_root_entry (d := d) (U := V₀) (by omega : 2 < 2*d+3)
    I (physicalEvaluation_injective Q) T Lq P act sym₀ (W .one) (K₀.comp K₀) cancel lift
    (ball 0 r) χ₀ (sx.trans (ball_subset_ball lr)) ψ ω flat (twoHoleKappa Z d) ζ C mq
    (bare.1.map_clm K₀) (abs_nonneg A) bound rad isOpen_ball supp base
    (field.1.memLp [] [] (by simp) (by simp))
    (jet.1.memLp [] [] (by simp) (by simp)) src ?_ gate A₂ cmp cw w law ?_ ?_ J₀ nj N
  · filter_upwards [hit] with x a
    filter_upwards [a] with y e hx hy
    exact e (sx hx) (sy hy)
  · filter_upwards [gated] with x a
    filter_upwards [a] with y e hx hy
    exact e (sx hx) (sy hy)
  · filter_upwards [rf] with x a
    filter_upwards [a] with y e hx hy
    exact e (sx hx) (sy hy)

end ThermalCrystals.Ground.GroundCell

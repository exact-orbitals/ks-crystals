import ThermalCrystals.Ground.G2TopLowerFirstLift
import ThermalCrystals.Ground.G2TopShellRatesBudget
import ThermalCrystals.Ground.G2TopLogProjection
import Mathlib.MeasureTheory.Function.Holder
import ThermalCrystals.Ground.G2TopPhysicalRows
import ThermalCrystals.Ground.G2TopWeakLogRows
import ThermalCrystals.Ground.G2TopReceiverAngular

/-! # The unsummed degree-zero input at the original T2 field radius -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary
open private g2_top_legal_scale from ThermalCrystals.Ground.G2TopWeakLogRows
open private G2Top.receiver_test_sphere G2Top.scale_receiver_jet
  from ThermalCrystals.Ground.G2TopReceiverAngular
open private GroundCell.g2_top_T2_base from ThermalCrystals.Ground.G2TopPhysicalRows

private theorem lower_sphere_jet {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (k : ℕ) {r s : ℝ} (hr : 0 < r)
    (a : Fin (2*k+1)) (κ : ℝ) (H : ℕ → List (Fin 3) → Phys × Phys → K)
    (base : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      (∀ᵐ x ∂(volume : Measure Phys).restrict (g1RungTwoAnnulus t),
        IsHilbertSobolevJetOn (ball 0 s) 2 (fun v y => H 0 v (x,y))) ∧
      ∀ v : List (Fin 3), v.length ≤ 2 → MemLp (H 0 v) 2
        (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s))) :
    ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioi 0), u < r →
      IsHilbertSobolevJetOn (ball 0 s) 2 (fun v y =>
        g1LogLiftTower k a κ (fun _ => 1) (-1) (fun i x => H i v (x,y)) 0 (Real.log u)) := by
  let P (u : ℝ) := IsHilbertSobolevJetOn (ball 0 s) 2 (fun v y =>
    g1LogLiftTower k a κ (fun _ => 1) (-1) (fun i x => H i v (x,y)) 0 (Real.log u))
  have shell (t : ℝ) (ht : 0 < t) (htr : t ≤ r/2) :
      ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioi 0), t/2 < u → u < 2*t → P u := by
    obtain ⟨hy,hm⟩ := base t ht htr
    have hO : IsOpen (g1RungTwoAnnulus t) :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have polar := ae_sphere_of_ae ((ae_restrict_iff' hO.measurableSet).mp hy)
    have mass (v : {v : List (Fin 3) // v.length ≤ 2}) :=
      (ae_restrict_iff' measurableSet_Ioo).mp
        (g1_ae_polar_prod_memLp_shell measurableSet_ball ht (hm v.val v.property))
    filter_upwards [polar,ae_restrict_of_ae (ae_all_iff.mpr mass),ae_restrict_mem measurableSet_Ioi]
      with u hu hmu hu0 hlo hhi
    have jet := G2Top.receiver_test_sphere (s := s) ⟨k,a⟩
      (fun v z => H 0 v (u • (z.1 : Phys),z.2)) (fun v hv => hmu ⟨v,hv⟩ ⟨hlo,hhi⟩)
      (hu.mono fun θ hθ => hθ (by
        change t/2 < ‖u • (θ : Phys)‖ ∧ ‖u • (θ : Phys)‖ < 2*t
        rw [norm_smul,Real.norm_of_nonneg (le_of_lt (show 0 < u from hu0)),
          norm_eq_of_mem_sphere θ,mul_one]
        exact ⟨hlo,hhi⟩))
    simpa [P,g1LogLiftTower,Real.exp_log (show 0 < u from hu0),angCoeff] using
      G2Top.scale_receiver_jet jet (g1LogScalar k κ (fun _ => 1) (-1) (Real.log u))
  have hall : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioi 0), u < r → P u := by
    have hmesh := ae_all_iff.mpr fun m =>
      shell _ (g2_top_legal_scale hr m).1 (g2_top_legal_scale hr m).2
    filter_upwards [hmesh,ae_restrict_mem measurableSet_Ioi] with u hu hu0 hur
    obtain ⟨m,_,_,hlo,hhi,_⟩ := g2_top_shell_selector (show 0 < u from hu0) hur
    exact hu m hlo hhi
  exact hall

end ThermalCrystals.Ground
end

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary
open private GroundCell.g2_top_T2_base from ThermalCrystals.Ground.G2TopPhysicalRows

/-- Read all incoming harmonics from a single split, with the same
receiver words and dilations. The shell factor precedes the cell. -/
theorem g2_top_taylor_T2 (k : ℕ) (Z : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ D : Fin k → ℝ, (∀ e, 0 ≤ D e) ∧
    ∀ {Λ : Lattice} {M : NeutralMotif Λ} {c R : Phys} {ζ : ℝ} {m₀ j₀ : ℕ}
      {ε δ rB sB s oB : ℝ} {η : NeutralSmear} {ρ C_shift C : ℝ}
      {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {hN : 2 ≤ M.q*l^3},
    TwoHoleTailCell M c R Z ζ m₀ j₀ 1 ε δ rB sB oB η ρ C_shift C l hl E hN →
    0 ≤ C → k ≤ m₀ → 2*k+1 ≤ j₀ → r ≤ rB → s ≤ sB →
    let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
    let W := E.twoHoleWeightW1Mul η c R Z ζ (oB+ρ) .field
    let J := E.twoHolePhysicalSmoothMask c R (2*δ)
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    ∀ (e : Fin k) (β : Fin (2*e.val+1)),
    ∃ P : List (Fin 3) → ℝ → Phys → K,
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
        IsHilbertSobolevJetOn (ball 0 s) 2 (fun w => P w t) ∧
        ∀ᵐ y ∂ν, P [] t y = J (W (Real.exp (twoHoleKappa Z e.val * t + ζ * ‖y‖) •
          E.twoHoleHarmonicCoeff hN c R e.val β t y))) ∧
      ∀ w : List (Fin 3), w.length ≤ 2 →
        ∃ u : ℕ → ℝ → Lp K 2 ν, G2TopShellRows e.val (2*k+1) r (D e * (2*C)) (-ε) u ∧
          ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
            ∀ᵐ y ∂ν, u 0 (Real.log t) y = P w t y := by
  choose D hD radial using fun e : Fin k =>
    g2_top_radial_rows e.val (2*k+1) (twoHoleKappa Z e.val) (-1) hr
  refine ⟨D,hD,?_⟩
  intro Λ M c R ζ m₀ j₀ ε δ rB sB s oB η ρ C_shift C l hl E hN tail hC hk hN' hrB hsB K W J ν
  obtain ⟨U⟩ := E.g2_top_T2_split tail hC le_rfl k hk
  intro e β
  let κ := twoHoleKappa Z e.val
  let V := U e.castSucc
  let H := fun j => V.row (List.replicate j .dilation)
  let P := fun w t y => g1LogLiftTower e.val β κ (fun _ => 1) (-1)
    (fun j x => H j w (x,y)) 0 (Real.log t)
  have mass := V.dilationMass hrB hsB hr1 hN'
  refine ⟨P,?_,?_⟩
  · have jet := lower_sphere_jet (s := s) e.val hr β κ H (by
      intro t ht htr
      refine ⟨?_,fun w hw => (mass w hw 0 (Nat.zero_le _) t ht htr).1⟩
      have sub : g1RungTwoAnnulus t ⊆ ball (0 : Phys) rB :=
        fun _ hx => mem_ball_zero_iff.mpr (hx.2.trans_le (by linarith))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (V.receiver [] (Nat.zero_le _))]
        with x hx
      exact ⟨fun w hw => (hx.memLp w hw).mono_measure
        (Measure.restrict_mono (ball_subset_ball hsB) le_rfl),
        fun w hw φ hd hc hφ v => hx.weak w hw φ hd hc (hφ.trans (ball_subset_ball hsB)) v⟩)
    have hb : ∀ᵐ z ∂(volume : Measure (Phys × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
        H 0 [] z = (J.comp W) (E.g1GaugedBand hN c R ζ e.val z) := by
      filter_upwards [V.base] with z hz hx hy
      have h := hz (ball_subset_ball hrB hx) (ball_subset_ball hsB hy)
      change H 0 [] z = (J.comp W) (if e.val < k then E.g1GaugedBand hN c R ζ e.val z
        else E.twoHoleGaugedAngularTail hN c R ζ k z) at h
      rw [if_pos e.isLt] at h
      exact h
    have he := GroundCell.g2_top_T2_base E hN c R Z ζ e.val β (J.comp W) (fun j => H j []) hb
    filter_upwards [jet,he] with t hj ht htr
    exact ⟨hj htr,ht htr⟩
  · intro w hw
    let u := fun j => H j w
    have row := radial e (ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)) β
      (ball 0 s) measurableSet_ball u (2*C) (-ε) (by positivity) (mass w hw)
    refine ⟨g2TopLogRows ν e.val β κ (-1) u,⟨?_,fun j hj => (row j hj).1⟩,(row 0 (Nat.zero_le _)).2⟩
    exact V.logSuccessor hr hrB hsB hr1 hN' w hw β κ (-1)

end ThermalCrystals.Ground

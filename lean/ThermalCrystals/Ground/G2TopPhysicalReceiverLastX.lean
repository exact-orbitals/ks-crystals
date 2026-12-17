import ThermalCrystals.Ground.G2TopPhysicalReceiverProjection
import ThermalCrystals.Ground.G2TopCommonJet
import ThermalCrystals.Ground.G2TopRemainderRows
import ThermalCrystals.Ground.G2TopWeakLogRows
import ThermalCrystals.Ground.G2TopShellRatesBudget
import ThermalCrystals.Ground.EmptyShellGreen
import ThermalCrystals.Ground.TwoHolePacketGeometry
import ThermalCrystals.Ground.G2TopJointTest

/-! # The last Cartesian X derivative of the upper source on the full chart -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open DyadicAssembly ShellRates
open private g2_top_order_sum from ThermalCrystals.Ground.G2TopCommonJet

namespace G2Top

/-- The upper exponent alone pays every ordered word. At this order
the summability margin is exactly 1 − 2ε. The concrete radial jet is
the same for every word, including at the outermost dyadic scale. -/
theorem receiver_cartesian (k : ℕ) {r B ε : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hε : ε < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (v : ℕ → ℝ → H), G2TopShellRows k (k+2) r B (1-ε) v →
      IsHilbertSobolevJetOn (ball 0 r) (k+2) (jet v (2*k+3)) ∧
        localJetIntegral (ball 0 r) (jet v (2*k+3)) (k+2) [] ≤ C := by
  classical
  have hd : 0 < ((2*k+3 : ℕ) : ℝ) - 2*((k+2 : ℕ) : ℝ) + 2*(1-ε) := by
    push_cast
    linarith only [hε]
  obtain ⟨S,hS,rate⟩ := shell_rate.{0} (2*k+3) (by omega)
  choose D hD full using fun i : Fin (k+2) → Fin (2*k+3) =>
    g2_top_full_window_word.{0} (2*k+3) (k+2) (by omega) hr hd (List.ofFn i) (by simp)
  let M := ∑ i, D i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hD i
  let A := Real.sqrt S * B
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hB
  refine ⟨((2*k+3 : ℕ) : ℝ)^(k+2) * (M*A^2),by positivity,?_⟩
  intro H _ _ _ v hv
  have win (j : ℕ) (hj : j ≤ k+2) : WinRate (v j) (r/2) A (1-ε) := by
    refine rate H (v j) (r/2) B (1-ε) hB ?_
    intro t ht htr
    obtain ⟨hm,hc⟩ := hv.2 j hj t ht htr
    refine ⟨hm,?_⟩
    rw [show ((2*k+3 : ℕ) : ℝ) = 2*(k:ℝ)+3 by push_cast; ring]
    exact hc
  have top (i) := full i H v A hA hv.1 win
  have word (w : List (Fin (2*k+3))) (hw : w.length = k+2) :
      (∫ X in ball (0 : PartialWaveSpace k) r, ‖jet v (2*k+3) w X‖^2) ≤ M*A^2 := by
    obtain ⟨i,rfl⟩ : ∃ i : Fin (k+2) → Fin (2*k+3), List.ofFn i = w := by
      rw [← hw]
      exact ⟨w.get,List.ofFn_get w⟩
    exact (top i).2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := D) (fun j _ => hD j) (Finset.mem_univ i)) (sq_nonneg _))
  exact ⟨(top (fun _ => ⟨0,by omega⟩)).1,
    g2_top_order_sum (jet v (2*k+3)) word (k+2) [] (by simp)⟩

end G2Top
end ThermalCrystals.Ground
end

/-! # The signed upper input to the receiver budget from frozen 2B -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

private theorem g2_top_angular_congr {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (k : ℕ) (a : Fin (2*k+1)) {r s : ℝ}
    {f g : Phys × Phys → K} (hb : ∀ᵐ z ∂(volume : Measure (Phys × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → f z = g z) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        angCoeff ⟨k,a⟩ (fun x => f (x,y)) t = angCoeff ⟨k,a⟩ (fun x => g (x,y)) t := by
  have hθ : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
      ∀ᵐ θ : sphere (0 : Phys) 1 ∂sphMeasure,
        ‖z.1‖ • (θ : Phys) ∈ ball (0 : Phys) r → z.2 ∈ ball 0 s →
          f (‖z.1‖ • (θ : Phys),z.2) = g (‖z.1‖ • (θ : Phys),z.2) :=
    Measure.ae_ae_of_ae_prod ((AxisBootstrap.quasiMeasurePreserving_sphereMap (d := k)).ae hb)
  rw [Measure.volume_eq_prod] at hθ
  apply g2_top_ae_radius k
  filter_upwards [Measure.ae_ae_of_ae_prod hθ] with X hX hXr
  filter_upwards [ae_restrict_of_ae hX, ae_restrict_mem measurableSet_ball] with y hy hys
  unfold angCoeff
  refine integral_congr_ae (hy.mono fun θ h => ?_)
  have hx : ‖X‖ • (θ : Phys) ∈ ball (0 : Phys) r := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
      norm_eq_of_mem_sphere θ,mul_one]
    exact hXr
  exact congrArg (Yk ⟨k,a⟩ θ • ·) (h hx hys)

end ThermalCrystals.Ground
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine Transport GroundCell DyadicAssembly
open private g2_top_weak_fin from ThermalCrystals.Ground.G2TopRemainderRows
open private g2_top_legal_scale from ThermalCrystals.Ground.G2TopWeakLogRows
private theorem g2_upper_on_ball (k : ℕ) {r : ℝ} (hr : 0 < r) {P : ℝ → Prop}
    (h : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioo (t/2) (2*t)), P q) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 r), P ‖X‖ := by
  have hm (m : ℕ) : ∀ᵐ q ∂(volume : Measure ℝ), q ∈ Ioo (dyadicShellRadius (r/2) m / 2)
      (2 * dyadicShellRadius (r/2) m) → P q :=
    (ae_restrict_iff' measurableSet_Ioo).mp (h _ (g2_top_legal_scale hr m).1
      (g2_top_legal_scale hr m).2)
  have hp : ∀ᵐ q ∂(volume : Measure ℝ).restrict (Ioi 0), q < r → P q := by
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hm),ae_restrict_mem measurableSet_Ioi]
      with q hq hq₀ hqr
    obtain ⟨m,_,_,lo,hi,_⟩ := g2_top_shell_selector hq₀ hqr
    exact hq m ⟨lo,hi⟩
  filter_upwards [ae_restrict_of_ae (ae_norm_of_ae (volume : Measure (PartialWaveSpace k))
    (P := fun q => q < r → P q) hp),ae_restrict_mem measurableSet_ball] with X hX hx
  exact hX (mem_ball_zero_iff.mp hx)

/-- Only the Taylor remainder is included here. Its projected receiver
jet has the exact signed physical base. Each of its y derivatives through
order two admits a joint test of every last Cartesian X derivative, with
one squared bound fixed before the cell, harmonic and both words. -/
theorem g2_top_physical_receiver_last_x {Λ : Lattice} (M : NeutralMotif Λ)
    (c R : Phys) (hRc : R ≠ c) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (k : ℕ) {r C ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C) (hε : ε < 1/2) :
    ∃ L₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (ζ δ s T D : ℝ), 0 < δ → r ≤ T/4 → 0 < s → s < T/4 →
    s + T ≤ ‖R-c‖/2 → r + ρ < T →
    ‖toCoordCLM Λ‖ * (T+T) < 2*(δ/2) →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c-crystalNucleus M p‖) → T+T ≤ D →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ hN : 2 ≤ M.q*l^3,
    let S := Λ.supercell l hl
    ∀ E : GroundCell M l hl, T < greenInjectivityRadius S →
    4*((δ/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R) →
    ∀ (g : GreenLocalRepresentative S E.cell.green)
      {m₀ j₀ : ℕ} {q_max rB sB r_obs C_shift : ℝ},
    let Z := centreCharge M c
    TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ rB sB r_obs η ρ C_shift C l hl E hN →
    1 ≤ q_max → k ≤ m₀ → k+2 ≤ j₀ → r ≤ rB → s ≤ sB → r ≤ r_obs →
    ∀ a : Fin (2*k+1),
    let K := ColumnSpace' S (M.q*l^3-2)
    let Y := ball (0 : Phys) s
    let X := ball (0 : PartialWaveSpace k) r
    let rem := E.g2TopRemainder hN g η c R Z ζ (r_obs+ρ) δ k
    ∃ P : List (Fin 3) → PartialWaveSpace k → Phys → K,
      (∀ᵐ x ∂volume.restrict X, IsHilbertSobolevJetOn Y 2 (fun v => P v x)) ∧
      (∀ᵐ x ∂volume.restrict X, ∀ᵐ y ∂volume.restrict Y,
        P [] x y = -(Real.exp (twoHoleKappa Z k * ‖x‖) * (‖x‖⁻¹ ^ k)) •
          angCoeff ⟨k,a⟩ (fun z => rem (z,y)) ‖x‖) ∧
      ∀ v : List (Fin 3), v.length ≤ 2 →
      ∃ F : PartialWaveSpace k × Phys → K, MemLp F 2 volume ∧
        (∀ᵐ x ∂volume.restrict X, ∀ᵐ y ∂volume.restrict Y, F (x,y) = P v x y) ∧
        ∀ w : List (Fin (2*k+3)), w.length = k+2 →
          ∃ f : PartialWaveSpace k × Phys → K, MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ A ∧
          ∀ φ : PartialWaveSpace k × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ X ×ˢ Y →
            (-1 : ℝ)^w.length • (∫ z, mixedTestDerivX w φ z • F z) = ∫ z, φ z • f z := by
  obtain ⟨L₀,B,hB,physical⟩ := g2_top_physical_receiver_projection M c R hRc η hη k hr hr1 hC
  obtain ⟨A,hA,cart⟩ := G2Top.receiver_cartesian k hr hB hε
  refine ⟨L₀,A,hA,?_⟩
  intro ζ δ s T D hδ hrT hs hsT hsep hrρ hfit hnuc hD l hl hl₀ hN S E hinj hdist
    g m₀ j₀ q_max rB sB r_obs C_shift Z h2B hq hk hj₀ hrB hsB hobs a K Y X rem
  obtain ⟨U,hu⟩ := physical ζ δ s T D hδ hrT hs hsT hsep hrρ hfit hnuc hD
    l hl hl₀ hN E hinj hdist g h2B hq hk hj₀ hrB hsB hobs
  let b := fun d : Fin (k+1) => E.g2ReceiverSymbol g η c R Z ζ (r_obs+ρ) δ (k-d.val+1)
  let u := fun d i => (U d).row (List.replicate i .dilation)
  let H := fun d j w => G2Top.receiverTower (b d) (u d) j 0 0 w
  let W := fun w j z => ∑ d, H d j w z
  let κ := twoHoleKappa Z k
  let ν := (volume : Measure Phys).restrict Y
  let P := fun v (x : PartialWaveSpace k) y => g1LogLiftTower k a κ (fun _ => 1) 1
    (fun i z => W v i (z,y)) 0 (Real.log ‖x‖)
  have hjet : ∀ᵐ x ∂volume.restrict X, IsHilbertSobolevJetOn Y 2 (fun v => P v x) := by
    refine g2_upper_on_ball k hr (P := fun q => IsHilbertSobolevJetOn Y 2
      (fun v y => g1LogLiftTower k a κ (fun _ => 1) 1 (fun i z => W v i (z,y)) 0 (Real.log q))) ?_
    exact fun t ht htr => ((hu.2 t ht htr).2.1).mono fun _ h => h a
  refine ⟨P,hjet,?_,?_⟩
  · have he := g2_top_angular_congr (r := r) (s := s) (f := W [] 0) (g := rem) k a hu.1
    filter_upwards [ae_restrict_of_ae (ae_norm_of_ae (volume : Measure (PartialWaveSpace k))
      (P := fun q => q < r → ∀ᵐ y ∂ν, angCoeff ⟨k,a⟩ (fun z => W [] 0 (z,y)) q =
        angCoeff ⟨k,a⟩ (fun z => rem (z,y)) q) he),
      ae_restrict_of_ae (ae_norm_of_ae (volume : Measure (PartialWaveSpace k))
        (P := fun q => 0 < q) (ae_restrict_mem measurableSet_Ioi)),
      ae_restrict_mem measurableSet_ball] with x hx hp hx'
    filter_upwards [hx (mem_ball_zero_iff.mp hx')] with y hy
    simp [P,κ,g1LogLiftTower,g1LogScalar,Real.exp_log hp,hy]
    exact neg_smul _ _
  intro v hv
  let V := g2TopLogRows ν k a κ 1 (W v)
  have hm (j : ℕ) (hj : j ≤ k+2) (t : ℝ) (ht : 0 < t) (htr : t ≤ r/2) (d : Fin (k+1)) :
      MemLp (H d j v) 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ Y)) :=
    (hu.2 t ht htr).2.2.1 d v hv j hj
  have rows : G2TopShellRows k (k+2) r B (1-ε) V := by
    constructor
    · refine g2_top_weak_log_rows (s := s) hr k (k+2) a κ 1 (W v)
        (fun j hj t ht htr => memLp_finsetSum (f := fun d => H d j v)
          Finset.univ (fun d _ => hm j hj t ht htr d)) ?_
      intro j hj t ht htr
      have hO : IsOpen (g1RungTwoAnnulus t) :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      exact g2_top_weak_fin hO.measurableSet (fun d => H d j v) (fun d => H d (j+1) v)
        (hm j hj.le t ht htr) (hm (j+1) hj t ht htr)
        (fun d => (hu.2 t ht htr).2.2.2.1 d v hv j hj) Finset.univ
    · intro j hj t ht htr L
      let Q := fun z : PartialWaveSpace k × Phys =>
        g1LogLiftTower k a κ (fun _ => 1) 1 (fun i x => W v i (x,z.2)) j (Real.log ‖z.1‖)
      have hQ : MemLp Q 2 (volume.restrict (L ×ˢ Y)) ∧
          t ^ (-(2*(k:ℝ)+3)) * (∫ z in L ×ˢ Y, ‖Q z‖^2) ≤ (B * t ^ (1-ε))^2 :=
        (hu.2 t ht htr).2.2.2.2 v hv a j hj
      rw [Measure.volume_eq_prod (PartialWaveSpace k) Phys,← Measure.prod_restrict] at hQ
      obtain ⟨hv',he,_⟩ := g2_top_slice_mass hQ.1
      refine ⟨hv',?_⟩
      change t ^ (-(2*(k:ℝ)+3)) * (∫ x in L, ‖g2TopSlice ν (fun y => Q (x,y))‖ ^ 2) ≤ _
      rw [he]
      exact hQ.2
  obtain ⟨hG,hcost⟩ := cart (Lp K 2 ν) V rows
  obtain ⟨F,hF,_,hread,_⟩ := g2_top_joint_row (hG.memLp [] (Nat.zero_le _))
  refine ⟨F,hF,?_,fun w hw => g2_top_joint_test hG hcost hF hread w hw⟩
  filter_upwards [hjet,hread] with x hx he
  rw [jet_nil] at he
  exact he.symm.trans (g2TopSlice_coe (hx.memLp v hv))

end ThermalCrystals.Ground

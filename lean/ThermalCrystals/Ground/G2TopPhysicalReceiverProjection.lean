import ThermalCrystals.Ground.G2TopPositiveReceiverPair
import ThermalCrystals.Ground.G2TopReceiverBase
import ThermalCrystals.Ground.G2TopReceiverProjection
import ThermalCrystals.Ground.G2TopReceiverAngular
import ThermalCrystals.Ground.G2TopPhysicalRows
import ThermalCrystals.Ground.G2TopRemainderPair

/-! # The differentiated upper projection on the physical depth-two T2 witness -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine Transport GroundCell GateKinetic SpectatorSymbol

private theorem g2_receiver_pair_mono {S : Lattice} {n : ℕ} {O Y : Set Phys}
    {b q : Phys × Phys → ColumnIndex' n → ℝ} {B C : ℝ} (h : B ≤ C)
    (H : G1RungTwoShellPair S n O Y B b q) : G1RungTwoShellPair S n O Y C b q :=
  ⟨H.measurable_base,H.measurable_next,H.bounded,
    fun z hz p => ⟨(H.cap z hz p).1.trans h,(H.cap z hz p).2.trans h⟩,H.matrix⟩

private theorem g2_receiver_pairs {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys)
    (hRc : R ≠ c) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (m N : ℕ) :
    ∃ L₀ : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (ζ o δ s T r D : ℝ), 0 < δ → 0 < r → r ≤ 1 → r ≤ T/4 → s ≤ T/4 →
    s + T ≤ ‖R-c‖/2 → r + ρ < T → r + ρ ≤ o →
    ‖toCoordCLM Λ‖ * (T+T) < 2*(δ/2) →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c-crystalNucleus M p‖) → T+T ≤ D →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → 2 ≤ M.q*l^3 →
    let S := Λ.supercell l hl
    ∀ E : GroundCell M l hl, T < greenInjectivityRadius S →
    4*((δ/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R) →
    ∀ (g : GreenLocalRepresentative S E.cell.green) (t : ℝ), 0 < t → t ≤ r/2 →
    let b := E.g2ReceiverSymbol g η c R (centreCharge M c) ζ o δ m
    ∀ w : List (Fin 3), w.length ≤ 2 → ∀ j < N,
      G1RungTwoShellPair S (M.q*l^3-2) (g1RungTwoAnnulus t) (ball 0 s)
        (B*t^m) (b w j) (b w (j+1)) := by
  obtain ⟨L₁,A,hA,empty⟩ := g2_top_remainder_pair M c R hRc η hη m N
  obtain ⟨L₂,B,_,pos⟩ := g2_top_positive_receiver_pair M c R hRc m N
  refine ⟨max L₁ L₂,max A B,hA.trans (le_max_left _ _),?_⟩
  intro ζ o δ s T r D hδ hr hr1 hrT hsT hsep hrρ ho hfit hnuc hD l hl hl₀ hN S E
    hinj hdist g t ht htr b w hw j hj
  by_cases e : w = []
  · subst w
    exact g2_receiver_pair_mono (mul_le_mul_of_nonneg_right (le_max_left A B) (pow_nonneg ht.le m))
      (empty ζ o δ s T r D hδ hr hr1 hrT hsT hsep hrρ ho hfit hnuc hD
        l hl ((le_max_left _ _).trans hl₀) hN E hinj hdist g t ht htr j hj)
  · let W := w.map (fun i => EuclideanSpace.single i (1:ℝ))
    have h₁ : 0 < W.length := by simpa only [W,List.length_map] using List.length_pos_of_ne_nil e
    have h₂ : W.length ≤ 2 := by simpa only [W,List.length_map] using hw
    have hv (i : Fin W.length) : ‖W.get i‖ ≤ 1 := by
      have hmem : W.get i ∈ W := List.get_mem W i
      obtain ⟨a,_,ha⟩ := List.mem_map.mp hmem
      rw [← ha]
      simp [EuclideanSpace.single,PiLp.norm_single]
    have h := pos η hη (centreCharge M c) ζ o δ s T r D hr hr1 hrT hsT hsep hfit hnuc hD
      l hl ((le_max_right _ _).trans hl₀) E hdist g t ht htr W.length h₁ h₂ W.get hv j hj
    simp only [List.ofFn_get] at h
    exact g2_receiver_pair_mono (mul_le_mul_of_nonneg_right (le_max_right A B) (pow_nonneg ht.le m)) h

/-- The same witnesses give the true physical weak y rows at Euler order
zero, both angular receiver derivatives, the dilation successors at
every order, and the normalized projection cost on every window.
The projection is formed after the sum in d.
No estimate on the lower first lift or on a projected derivative is used. -/
theorem g2_top_physical_receiver_projection {Λ : Lattice} (M : NeutralMotif Λ)
    (c R : Phys) (hRc : R ≠ c) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (k : ℕ) {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C) :
    ∃ L₀ : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (ζ δ s T D : ℝ), 0 < δ → r ≤ T/4 → 0 < s → s < T/4 →
    s + T ≤ ‖R-c‖/2 → r + ρ < T →
    ‖toCoordCLM Λ‖ * (T+T) < 2*(δ/2) →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c-crystalNucleus M p‖) → T+T ≤ D →
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ hN : 2 ≤ M.q*l^3,
    let S := Λ.supercell l hl
    ∀ E : GroundCell M l hl, T < greenInjectivityRadius S →
    4*((δ/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R) →
    ∀ (g : GreenLocalRepresentative S E.cell.green)
      {m₀ j₀ : ℕ} {q_max ε rB sB r_obs C_shift : ℝ},
    let Z := centreCharge M c
    TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ rB sB r_obs η ρ C_shift C l hl E hN →
    1 ≤ q_max → k ≤ m₀ → k+2 ≤ j₀ → r ≤ rB → s ≤ sB → r ≤ r_obs →
    let A := fun (d : ℕ) (z : Phys × Phys) => if d < k then E.g1GaugedBand hN c R ζ d z
      else E.twoHoleGaugedAngularTail hN c R ζ k z
    let J := E.twoHolePhysicalSmoothMask c R (2*δ)
    let F := E.twoHoleWeightMul η c R Z ζ (r_obs+ρ) 1 0
    let b := fun d : Fin (k+1) => E.g2ReceiverSymbol g η c R Z ζ (r_obs+ρ) δ (k-d.val+1)
    ∃ U : ∀ d : Fin (k+1), G1RungTwoRawRows (fun z => J (F (A d.val z))) j₀ d.val rB sB ε C,
    let u := fun d i => (U d).row (List.replicate i .dilation)
    let H := fun d j w => G2Top.receiverTower (b d) (u d) j 0 0 w
    let W := fun w j z => ∑ d, H d j w z
    (∀ᵐ z ∂(volume : Measure (Phys × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
      W [] 0 z = E.g2TopRemainder hN g η c R Z ζ (r_obs+ρ) δ k z) ∧
    ∀ t : ℝ, 0 < t → t ≤ r/2 →
    let Y := ball (0 : Phys) s
    let O := g1RungTwoAnnulus t
    let X := (g1ClosedShell t : Set (PartialWaveSpace k)) ×ˢ Y
    (∀ d, ∀ᵐ x ∂(volume : Measure Phys).restrict O,
      IsHilbertSobolevJetOn Y 2 (fun w y => H d 0 w (x,y))) ∧
    (∀ᵐ a₀ ∂(volume : Measure ℝ).restrict (Ioo (t/2) (2*t)), ∀ a : Fin (2*k+1),
      IsHilbertSobolevJetOn Y 2 (fun w y => g1LogLiftTower k a (twoHoleKappa Z k)
        (fun _ => 1) 1 (fun i x => W w i (x,y)) 0 (Real.log a₀))) ∧
    (∀ d, ∀ w : List (Fin 3), w.length ≤ 2 → ∀ j ≤ k+2,
      MemLp (H d j w) 2 (volume.restrict (O ×ˢ Y))) ∧
    (∀ d, ∀ w : List (Fin 3), w.length ≤ 2 → ∀ j < k+2,
      ∀ᵐ y ∂(volume : Measure Phys).restrict Y, ConormalGenerator.dilation.WeakDerivativeOn O
        (fun x => H d j w (x,y)) (fun x => H d (j+1) w (x,y))) ∧
    (∀ w : List (Fin 3), w.length ≤ 2 → ∀ a : Fin (2*k+1), ∀ j ≤ k+2,
      let P := fun z : PartialWaveSpace k × Phys => g1LogLiftTower k a (twoHoleKappa Z k)
        (fun _ => 1) 1 (fun i x => W w i (x,z.2)) j (Real.log ‖z.1‖)
      MemLp P 2 (volume.restrict X) ∧
        t ^ (-(2*(k:ℝ)+3)) * (∫ z in X, ‖P z‖^2) ≤ (B * t ^ (1-ε))^2) := by
  classical
  choose L P hP pair using fun d : Fin (k+1) =>
    g2_receiver_pairs M c R hRc η hη (k-d.val+1) (k+2)
  obtain ⟨B,hB,proj⟩ := G2Top.receiver_projection k (twoHoleKappa (centreCharge M c) k)
    hr hr1 hC P hP
  refine ⟨Finset.univ.sup L,B,hB,?_⟩
  intro ζ δ s T D hδ hrT hs hsT hsep hrρ hfit hnuc hD l hl hl₀ hN S E hinj hdist
    g m₀ j₀ q_max ε rB sB r_obs C_shift Z h2B hq hk hj₀ hrB hsB hobs A J F b
  obtain ⟨U⟩ := E.g2_top_T2_split h2B hC hq k hk
  refine ⟨U,?_⟩
  intro u H W
  have hT : 0 < T := by linarith only [hr,hrT]
  constructor
  · let o := r_obs + ρ
    let n := M.q*l^3-2
    let P := E.g2TopFactor η c R Z ζ o δ
    have hle : T/4 + ρ ≤ T+T := by linarith only [hT,hr,hrρ]
    have hfit' := (mul_le_mul_of_nonneg_left hle (norm_nonneg (toCoordCLM Λ))).trans_lt hfit
    have hinj' : max (T/4) ρ < greenInjectivityRadius S :=
      (max_le (by linarith only [hT] : T/4 ≤ T) (by linarith only [hr,hrρ] : ρ ≤ T)).trans_lt hinj
    obtain ⟨_,_,hV,hxy,_⟩ := E.g1_firstTag_matrix_collar_holds η hη c R Z ζ o δ 0
      hT hfit hnuc hD hdist
    filter_upwards [ae_all_iff.mpr fun d : Fin (k+1) => (U d).base] with z hz hx hy
    let q := fun x => E.firstTagSymbol hN g c R (δ/2) x z.2
    let V := fun d : ℕ => P (g1CartesianRemainder q (k-d+1) z.1) (J (F (A d z)))
    have term (d : Fin (k+1)) : H d 0 [] z = V d.val := by
      have hb : b d [] 0 z = fun p =>
          twoHoleSmooth (cellPoint S c) (cellPoint S R) ((8*δ)/(l:ℝ)) n p *
            (g1CartesianRemainder q (k-d.val+1) z.1 p / E.twoHoleFieldSymbol η c R Z ζ o p) := by
        funext p
        exact (E.g2_top_remainder_symbol hN g η hη c R Z ζ o (hr.trans_le hrT) hfit'
          hnuc (hle.trans hD) hinj' z.2 hV g.smooth (hxy z.2 (ball_subset_ball hsT.le hy))
          (k-d.val+1) p).2 z.1
      change spectatorMul' S n (b d [] 0 z) ((U d).row [] [] z) = _
      rw [hb,hz d (ball_subset_ball hrB hx) (ball_subset_ball hsB hy)] <;> rfl
    have htail : g1CartesianRemainder q 1 = q := E.g2_top_tail_subtraction hN g c R δ z.2
    let band := fun d : ℕ => P (g1CartesianRemainder q (k-d+1) z.1)
      (J (F (E.g1GaugedBand hN c R ζ d z)))
    change (∑ d, H d 0 [] z) = P (q z.1) (J (F (E.twoHoleGaugedAngularTail hN c R ζ k z))) +
      ∑ d ∈ Finset.range k, band d
    have last : H (Fin.last k) 0 [] z =
        P (q z.1) (J (F (E.twoHoleGaugedAngularTail hN c R ζ k z))) := by
      rw [term (Fin.last k)]
      simp only [V,A,Fin.val_last,Nat.sub_self,zero_add,htail,lt_self_iff_false,if_false]
    rw [Fin.sum_univ_castSucc,last,add_comm]
    refine congrArg (P (q z.1) (J (F (E.twoHoleGaugedAngularTail hN c R ζ k z))) + ·)
      (Eq.trans ?_ (Fin.sum_univ_eq_sum_range band k))
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [term d.castSucc]
    simp only [V,A,Fin.val_castSucc,if_pos d.isLt,band]
  intro t ht htr Y O X
  have pairs (d : Fin (k+1)) := pair d ζ (r_obs+ρ) δ s T r D hδ hr hr1 hrT hsT.le hsep hrρ
    (add_le_add hobs le_rfl) hfit hnuc hD l hl
    ((Finset.le_sup (f := L) (Finset.mem_univ d)).trans hl₀) hN E hinj hdist g t ht htr
  have base (d : Fin (k+1)) : ∀ᵐ x ∂(volume : Measure Phys).restrict O,
      IsHilbertSobolevJetOn Y 2 (fun w y => H d 0 w (x,y)) := by
    refine E.g2_receiver_base_jet g η hη c R Z ζ (r_obs+ρ) δ (k-d.val+1) (U d)
      hT hs hsT hsB (by linarith only [htr,hrB] : 2*t ≤ rB)
      (by linarith only [htr,hrT]) hfit hnuc hD hdist ?_
    intro x hx
    exact ((pairs d [] (by simp) 0 (by omega)).bounded (x,0) ⟨hx,mem_ball_self hs⟩).1
  have step (d : Fin (k+1)) := G2Top.receiver_product (m := k-d.val+1)
    (U d) hrB hsB hr1 hj₀ ht htr (hP d) (b d) (pairs d)
  refine ⟨base,?_,?_,?_,?_⟩
  · have angular := G2Top.receiver_angular_jet (s := s) ht k (twoHoleKappa Z k)
      (fun d w => H d 0 w) (fun d w hw => (step d w hw 0 0 0 (by omega)).1.1) base
    filter_upwards [angular,ae_restrict_mem measurableSet_Ioo] with a₀ hjet ha₀ a
    have hpos : 0 < a₀ := (half_pos ht).trans ha₀.1
    have hj := hjet a
    simp [g1LogLiftTower, Real.exp_log hpos, W, Y]
    exact hj
  · intro d w hw j hj
    cases j with
    | zero => exact (step d w hw 0 0 0 (by omega)).1.1
    | succ j => exact (step d w hw j 0 0 (by omega)).2.1.1
  · intro d w hw j hj
    exact (step d w hw j 0 0 (by omega)).2.2
  · exact proj (S := S) (n := M.q*l^3-2) hj₀ hrB hsB (f := fun d z => J (F (A d.val z))) U b t ht htr pairs

end ThermalCrystals.Ground

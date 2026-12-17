import ThermalCrystals.Ground.AuxGain
import ThermalCrystals.Ground.AuxSplit
import ThermalCrystals.Ground.ShortModeBound
import ThermalCrystals.Ground.ShortReceiverAxis
import ThermalCrystals.Ground.TheoremJPairDerivBridge
import ThermalCrystals.Ground.TheoremJBSourcePhysPair

/-! In each lower mode, both receiver increments have a linear factor
in the physical receiver coordinate. The masked column supplies the
remaining three halves of a power on the same sequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology Asymptotics InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport GateKinetic JOrigin

namespace JOrigin
open private flipY flipY_preserves from ThermalCrystals.Ground.AuxGain

/-- The exceptional set is independent of the tolerance and works at
both points of each reflected pair. Only a neighbourhood of zero needs
the linear bound. -/
private theorem motion_gain {d : ℕ} {L a B : ℝ} {f : ℕ → Chart d → ℂ}
    (ha : 0 < a) (hB : 0 ≤ B)
    (bound : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ‖z.2‖ < a → ‖f n z‖ ≤ B * ‖z.2‖ * (‖z.1‖ ^ (3/2:ℝ) + δ)) :
    AuxGain L f := by
  let η := fun k : ℕ => 1 / (k + 1 : ℝ)
  choose N hN using fun k : ℕ => eventually_atTop.mp (bound (η k) (by unfold η; positivity))
  let ok := fun z : Chart d => ∀ k, ∀ n ≥ N k, ‖z.2‖ < a →
    ‖f n z‖ ≤ B * ‖z.2‖ * (‖z.1‖ ^ (3/2:ℝ) + η k)
  have full : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun n => ?_
    by_cases hn : N k ≤ n
    · exact (hN k n hn).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have both : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z ∧ ok (flipY z) := by
    have h := (ae_restrict_iff' measurableSet_ball).mp full
    refine (ae_restrict_iff' measurableSet_ball).mpr ?_
    filter_upwards [h,(flipY_preserves (d := d)).quasiMeasurePreserving.ae h] with z hz hr hz'
    exact ⟨hz hz',hr (by simpa only [flipY,mem_ball_zero_iff,Prod.norm_def,norm_neg] using hz')⟩
  have gain {p : ℝ} (hp : 0 ≤ p) (lt : p < 3/2+1) :=
    (theoremJ_radius_rpow_isLittleO (d := d) hp lt).const_mul_left B
  refine ⟨1,one_pos.le,fun z => ok z ∧ ok (flipY z),both,fun ε hε => ?_⟩
  filter_upwards [ball_mem_nhds (0 : Chart d) ha,
    (gain (p := 3/2) (by norm_num) (by norm_num)).bound one_pos,
    (gain (p := 2) (by norm_num) (by norm_num)).bound (half_pos hε)] with z hz size odd
  intro good δ hδ
  have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have hp : 0 < B * ‖z.2‖ + 1 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (div_pos (half_pos hδ) hp)
  have cap : B * ‖z.2‖ * (‖z.1‖ ^ (3/2:ℝ) + η k) ≤
      B * radius z ^ (3/2+1:ℝ) + δ/2 := by
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have mixed := theoremJ_mixed_le_radius z (a := 3/2) (b := 1) (by norm_num) (by norm_num)
      rw [Real.rpow_one,mul_comm] at mixed
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left mixed hB
    · refine (mul_le_mul_of_nonneg_left hk.le (mul_nonneg hB (norm_nonneg z.2))).trans ?_
      rw [mul_div_assoc',div_le_iff₀ hp]
      linarith only [hδ]
  filter_upwards [eventually_ge_atTop (N k)] with n hn
  have left := (good.1 k n hn hy).trans cap
  have right := good.2 k n hn (by simpa only [flipY,norm_neg] using hy)
  simp only [flipY,norm_neg] at right
  constructor
  · exact left.trans (add_le_add ((Real.le_norm_self _).trans size) (half_le_self hδ.le))
  · exact (norm_sub_le _ _).trans (by
      linarith only [left,right.trans cap,(Real.le_norm_self _).trans odd])

end JOrigin

namespace CFinalGDRetained
open private even_profile contract from ThermalCrystals.Ground.ShortReceiverAxis
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- The even lift and the physical second trace are read at the same
degree, including degree zero. -/
theorem aux_receiver_axis_bound {d : ℕ} (hd : d ≤ T.q) {s L ρ : ℝ} {b : Fin (2*d+1)} {φ : ℕ → ℕ}
    (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ) :
    ∃ D ≥ (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
        ‖(T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
          ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff
            (T.two (φ n)) c R d b ‖z.1‖ z.2)‖ ≤ D * (‖z.1‖^(3/2 : ℝ) + δ) := by
  obtain ⟨B,tail⟩ := lift d (by omega) b
  obtain ⟨C,hC,estimate⟩ := even_lift_bound d (sq_nonneg B)
  have hk : 0 ≤ twoHoleKappa Z d :=
    div_nonneg (centreCharge_nonneg M c) (by positivity)
  have hcharge := M.charge_pos T.p.1
  refine ⟨max C 1,hC.trans (le_max_left _ _),?_⟩
  intro δ hδ
  filter_upwards [tail,low δ hδ] with n jets hn
  obtain ⟨⟨J,hJ⟩,⟨W,hW⟩⟩ := jets
  let E := T.seq.ensemble (φ n)
  filter_upwards [E.lift_read (T.two (φ n)) c R Z (M.charge T.p.1) s L d b hW d,
    ae_restrict_mem measurableSet_ball] with z read mem
  have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem)
  have small := (hn d hd b z.2 (hy.trans_le fit)).1
  rw [E.lift_trace (T.two (φ n)) c R Z (M.charge T.p.1) hs hL d b hJ hW hy] at small
  let X := ‖z.1‖ • chartUnit d
  have diff := estimate _ W hW.1 hW.2.1 (even_profile hW.2.2.1) X z.2
  have normX : ‖X‖ = ‖z.1‖ := by simp [X,chartUnit,norm_smul]
  rw [normX] at diff
  have bound : ‖Real.exp (-(M.charge T.p.1) * ‖z.2‖) • mixedPointValue W X z.2‖ ≤
      C * ‖z.1‖^(3/2:ℝ) + δ := by
    refine (norm_le_norm_sub_add _ (Real.exp (-(M.charge T.p.1) * ‖z.2‖) • mixedPointValue W 0 z.2)).trans
      (add_le_add ?_ small)
    rw [← smul_sub,neg_mul]
    exact (contract (mul_nonneg hcharge.le (norm_nonneg z.2)) _).trans diff
  rw [read,show -(twoHoleKappa Z d * ‖z.1‖ + (M.charge T.p.1) * ‖z.2‖) =
    -(twoHoleKappa Z d * ‖z.1‖) + -(M.charge T.p.1) * ‖z.2‖ by ring,Real.exp_add,mul_smul]
  refine (contract (mul_nonneg hk (norm_nonneg z.1)) _).trans (bound.trans ?_)
  rw [mul_add (max C 1)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (le_mul_of_one_le_left hδ.le (le_max_right _ _))

/-- The separated pair has a uniform first derivative near the receiver
origin, before making any selection for the limiting pair field. -/
private theorem aux_pair_bound (green : T.TestGreen) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ y : Phys, ‖y‖ < ‖R-c‖/2 →
      |twoHoleSelectedPairIncrement (green j) (cellPoint S(j) c)
        (cellPoint S(j) R) 0 y| ≤ C * ‖y‖ := by
  have ne : R-c ≠ 0 := sub_ne_zero.mpr T.pair.ne_centre
  obtain ⟨J,C,hC,bound⟩ := pairLift_bounds theoremJ_pairDeriv_bounded_of_m6 Λ ne 1
  refine ⟨C,hC,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop J] with j hj
  intro y hy
  rw [twoHoleSelectedPairIncrement_eq_lift,sub_zero]
  have hx : R-c ∈ ball (R-c) (‖R-c‖/2) := mem_ball_self ((norm_nonneg _).trans_lt hy)
  have hz : R-c+y ∈ ball (R-c) (‖R-c‖/2) := by
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left]
  let F := S(j).lift (green j).value
  have d (w : Phys) (hw : w ∈ ball (R-c) (‖R-c‖/2)) :
      ContDiffAt ℝ 1 F w ∧ ‖iteratedFDeriv ℝ 1 F w‖ ≤ C := by
    have h := bound _ (T.seq.size_pos j) hj (T.seq.ensemble j).cell.green_eq (green j)
      1 le_rfl le_rfl w hw
    exact ⟨by exact_mod_cast h.1,h.2⟩
  have step := (convex_ball (R-c) (‖R-c‖/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (d w hw).1.differentiableAt one_ne_zero)
    (fun w hw => by rw [← norm_iteratedFDeriv_one]; exact (d w hw).2) hx hz
  rw [add_sub_cancel_left,Real.norm_eq_abs] at step
  exact step

private theorem aux_move_bound {j : ℕ} {s U B C : ℝ} {x : T.TestColumn j}
    {green : T.TestGreen} {d : ℕ} (b : Fin (2*d+1)) (z : Chart d)
    (test : T.axisTest s U j x) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (recBound : ∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 →
      |T.receiverSymbol green j z.2 p| ≤ B * ‖z.2‖)
    (pairBound : |twoHoleSelectedPairIncrement (green j) (cellPoint S(j) c)
      (cellPoint S(j) R) 0 z.2| ≤ C * ‖z.2‖) :
    ‖T.auxMove green s j x d b z‖ ≤ (B+C) * ‖z.2‖ * U *
      ‖(T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
        ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R d b ‖z.1‖ z.2)‖ := by
  let E := T.seq.ensemble j
  let v := E.twoHoleHarmonicCoeff (T.two j) c R d b ‖z.1‖ z.2
  let V := E.twoHolePhysicalSmoothMask c R (2*s) v
  let u := T.receiverSymbol green j z.2
  let w := twoHoleSelectedPairIncrement (green j) (cellPoint S(j) c) (cellPoint S(j) R) 0 z.2
  have hn : M.q * T.seq.size j ^ 3 = N(j)+2 := (Nat.sub_add_cancel (T.two j)).symm
  have mu : Measurable u :=
    (E.measurable_oneTagIncrement hn (green j) (cellPoint S(j) c) (cellPoint S(j) R) z.2).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  change ‖testedSymbol x v u + (w:ℂ) * inner ℂ x v‖ ≤ (B+C) * ‖z.2‖ * U * ‖V‖
  rw [← T.tested_mask test v u, ← T.inner_mask test v]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (norm_testedSymbol_le V mu (mul_nonneg hB (norm_nonneg _)) recBound)
    (mul_le_mul pairBound (norm_inner_le_norm (𝕜 := ℂ) x V) (norm_nonneg _)
      (mul_nonneg hC (norm_nonneg _)))).trans ?_
  calc
    _ = (B+C) * ‖z.2‖ * ‖x‖ * ‖V‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left test.1 (by positivity)) (norm_nonneg _)

set_option maxHeartbeats 450000 in
/-- The full positive receiver displacement is negligible at quadratic
order in every auxiliary equation. The radius for its linear bound is
used locally at zero and places no restriction on the chosen chart. -/
theorem aux_motion (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ →
    ∃ t₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ {K U L ρ : ℝ} {green : T.TestGreen} {φ : ℕ → ℕ} {x : ∀ n, T.TestColumn (φ n)}
      {d : ℕ} (b : Fin (2*d+1)), d ≤ T.q → 0 < L → L ≤ ρ → StrictMono φ →
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ e ≤ T.q, ∀ (i : Fin (2*e+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s e i y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ ε ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ ε) →
    T.liftEnergy s L φ →
    (∀ᶠ n in atTop, T.axisTest s U (φ n) (x n) ∧
      ∀ᵐ p ∂columnMeasure' S(φ n) N(φ n), x n p ≠ 0 → T.auxPlateau η r s K (φ n) p) →
    AuxGain L (fun n => T.auxMove green s (φ n) (x n) d b) := by
  obtain ⟨s₀,hs₀,tag⟩ := mult M c T.p T.r T.r T.pair 0 2
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨a,ha,t₀,ht₀,r₀,hr₀,atScale⟩ := tag s hs small
  refine ⟨t₀,ht₀,r₀,hr₀,?_⟩
  intro η t r hη ht hr cut K U L ρ green φ x d b hd hL fit mono low lift tests
  obtain ⟨J,B,hB,spec⟩ := atScale η hη ht r hr cut (3*K)
  obtain ⟨C,hC,pair⟩ := T.aux_pair_bound green
  obtain ⟨D,hD,axis⟩ := T.aux_receiver_axis_bound hd (b := b) fit low hs hL lift
  have hU : 0 ≤ U := by
    obtain ⟨n,hn⟩ := tests.exists
    exact (norm_nonneg _).trans hn.1.1
  have sep : 0 < ‖R-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr T.pair.ne_centre)
  refine JOrigin.motion_gain (B := (B+C)*U*D) (lt_min ha (half_pos sep)) (by positivity) ?_
  intro δ hδ
  filter_upwards [mono.tendsto_atTop.eventually (T.seq.size_tendsto.eventually_ge_atTop J),
    mono.tendsto_atTop.eventually pair,tests,axis δ hδ] with n hj hp hx hv
  obtain ⟨smooth,_⟩ := spec _ hj (T.seq.size_pos (φ n)) (T.seq.ensemble (φ n)) (green (φ n))
  filter_upwards [hv] with z hz hy
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  have recBound : ∀ᵐ p ∂columnMeasure' S(φ n) N(φ n), x n p ≠ 0 →
      |T.receiverSymbol green (φ n) z.2 p| ≤ B * ‖z.2‖ := by
    filter_upwards [hx.2] with p h nz
    have hh := smooth p (h nz)
    exact receiver_le (u := fun y => T.receiverSymbol green (φ n) y p)
      (twoHoleOneTagIncrement_zero _ _ _ _ _ _) hh.2.1 (fun k _ => hh.2.2.2 k)
      (mem_ball_zero_iff.mpr hy₁)
  refine (T.aux_move_bound (green := green) b z hx.1 hB hC recBound (hp z.2 hy₂)).trans ?_
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (B+C) * ‖z.2‖ * U)).trans_eq
    (by ring)

end CFinalGDRetained
end ThermalCrystals.Ground

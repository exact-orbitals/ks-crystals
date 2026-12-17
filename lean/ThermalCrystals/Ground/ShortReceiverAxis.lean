import ThermalCrystals.Ground.ShortPhysicalLift
import ThermalCrystals.Ground.ShortEvenLift
import ThermalCrystals.Ground.ShortVerticalLift
import ThermalCrystals.Ground.ShortLiftRead
import ThermalCrystals.Ground.ShortLiftTrace
import ThermalCrystals.Ground.ShortModeOsc

/-! Two uses of the physical mixed lift. The first-tag gain uses the
second trace. The receiver modulus uses the same outer masked column. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

private theorem even_profile {d : ℕ} {K : Type*} {f : PartialWaveSpace d × Phys → K}
    (rad : ∃ p : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      f z = p (‖z.1‖,z.2)) :
    ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), f (-z.1,z.2) = f z := by
  obtain ⟨p,hp⟩ := rad
  have mp : MeasurePreserving (fun z : PartialWaveSpace d × Phys => (-z.1,z.2))
      volume volume :=
    ((LinearIsometryEquiv.neg ℝ (E := PartialWaveSpace d)).measurePreserving).prod
      (MeasurePreserving.id (volume : Measure Phys))
  filter_upwards [hp,mp.quasiMeasurePreserving.ae hp] with z h h'
  change f (-z.1,z.2) = p (‖-z.1‖,z.2) at h'
  rw [h',norm_neg,h]

private theorem contract {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {t : ℝ} (ht : 0 ≤ t) (v : K) : ‖Real.exp (-t) • v‖ ≤ ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

/-- The exponential is constant over each receiver sphere. The centre
may use its value at the radius of that sphere. -/
theorem mode_variation {s L : ℝ} {φ : ℕ → ℕ} (lift : T.liftEnergy s L φ) :
    T.modeVariation s L φ := by
  intro e he i
  obtain ⟨B,tail⟩ := lift e he i
  obtain ⟨D,hD,vertical⟩ := vertical_lift_bound e (sq_nonneg B)
  have hk : 0 ≤ twoHoleKappa Z e :=
    div_nonneg (centreCharge_nonneg M c) (by positivity)
  have hz := M.charge_pos T.p.1
  refine ⟨D,hD,?_⟩
  filter_upwards [tail] with n hn
  obtain ⟨J,hJ⟩ := hn.2
  let E := T.seq.ensemble (φ n)
  refine ⟨fun x r => Real.exp (-(twoHoleKappa Z e * ‖x‖ + (M.charge T.p.1) * r)) •
    mixedPointValue J (‖x‖ • chartUnit e) 0,?_⟩
  filter_upwards [E.lift_read (T.two (φ n)) c R Z (M.charge T.p.1) s L e i hJ T.q] with z read
  obtain ⟨val,diff⟩ := vertical _ J hJ.1 hJ.2.1 (‖z.1‖ • chartUnit e) z.2
  have h : 0 ≤ twoHoleKappa Z e * ‖z.1‖ + (M.charge T.p.1) * ‖z.2‖ := by positivity
  refine ⟨(contract h _).trans val,?_⟩
  rw [read,← smul_sub]
  exact (contract h _).trans diff

theorem receiver_axis_bound {s L ρ : ℝ} {b : Fin (2*T.q+1)} {φ : ℕ → ℕ}
    (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ) :
    ∃ D ≥ (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
        ‖(T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
          ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff
            (T.two (φ n)) c R T.q b ‖z.1‖ z.2)‖ ≤ D * (‖z.1‖^(3/2 : ℝ) + δ) := by
  obtain ⟨B,tail⟩ := lift T.q (by omega) b
  obtain ⟨C,hC,estimate⟩ := even_lift_bound T.q (sq_nonneg B)
  have hk : 0 ≤ twoHoleKappa Z T.q :=
    div_nonneg (centreCharge_nonneg M c) (by positivity)
  have hcharge := M.charge_pos T.p.1
  refine ⟨max C 1,hC.trans (le_max_left _ _),?_⟩
  intro δ hδ
  filter_upwards [tail,low δ hδ] with n jets hn
  obtain ⟨⟨J,hJ⟩,⟨W,hW⟩⟩ := jets
  let E := T.seq.ensemble (φ n)
  filter_upwards [E.lift_read (T.two (φ n)) c R Z (M.charge T.p.1) s L T.q b hW T.q,
    ae_restrict_mem measurableSet_ball] with z read mem
  have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem)
  have small := (hn T.q le_rfl b z.2 (hy.trans_le fit)).1
  rw [E.lift_trace (T.two (φ n)) c R Z (M.charge T.p.1) hs hL T.q b hJ hW hy] at small
  let X := ‖z.1‖ • chartUnit T.q
  have diff := estimate _ W hW.1 hW.2.1 (even_profile hW.2.2.1) X z.2
  have normX : ‖X‖ = ‖z.1‖ := by simp [X,chartUnit,norm_smul]
  rw [normX] at diff
  have bound : ‖Real.exp (-(M.charge T.p.1) * ‖z.2‖) • mixedPointValue W X z.2‖ ≤
      C * ‖z.1‖^(3/2:ℝ) + δ := by
    refine (norm_le_norm_sub_add _ (Real.exp (-(M.charge T.p.1) * ‖z.2‖) • mixedPointValue W 0 z.2)).trans
      (add_le_add ?_ small)
    rw [← smul_sub,neg_mul]
    exact (contract (mul_nonneg hcharge.le (norm_nonneg z.2)) _).trans diff
  rw [read,show -(twoHoleKappa Z T.q * ‖z.1‖ + (M.charge T.p.1) * ‖z.2‖) =
    -(twoHoleKappa Z T.q * ‖z.1‖) + -(M.charge T.p.1) * ‖z.2‖ by ring,Real.exp_add,mul_smul]
  refine (contract (mul_nonneg hk (norm_nonneg z.1)) _).trans (bound.trans ?_)
  rw [mul_add (max C 1)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (le_mul_of_one_le_left hδ.le (le_max_right _ _))

end ThermalCrystals.Ground.CFinalGDRetained

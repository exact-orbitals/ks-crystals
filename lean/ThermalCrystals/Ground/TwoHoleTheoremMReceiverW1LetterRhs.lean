import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointWork

/-! # Match the measured first-letter forcing after the one X commutator -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ContDiff Topology ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private split_x map_slices from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private mode_map_outer from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeProbe
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private weak_on_open from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal

variable {n : ℕ} {Q E H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "IdH" => ContinuousLinearMap.id ℝ H

/-- W, DX, Y have already been observed at the field gate. Only the
receiver cutoff is applied here. The X cutoff enters through the
localized equation, including its commutator. -/
def m1LetterOrdinary (hn : 2 < n) (κ ζ C : ℝ) («ω» : Cutoff 3) (k : Fin 3)
    (Y : Space n × Phys → H) (W : Fin 3 → Column n (energyGraph 3 IdH))
    (DX : Fin n → Column n (Column 3 H)) : Column n (Column 3 H) :=
  let v := (energyValue (n := 3) IdH).compLpL 2 volume (W k)
  let X := ∑ i, x_component hn κ i (DX i)
  let T := ∑ t, (m1DriftStep IdH ζ t k).compLpL 2 volume (W t)
  let G := topZeroSlices Y + (κ^2/2 + (C + ζ^2/2)) • v - X - T
  (tagCutMap «ω»).compLpL 2 volume G - (topZeroChartErrorMap IdH «ω»).compLpL 2 volume (W k)

private theorem letter_error (J : E →L[ℝ] Column 3 H) (K : Column 3 H →L[ℝ] Column 3 H)
    (w : energyGraph n J) (χ : Cutoff n) («ω» : Cutoff 3)
    (v : Column n (Column 3 H)) (DX : Fin n → Column n (Column 3 H))
    (weak : HasHilbertWeakGradientN v (fun i => DX i))
    (val : K.compLpL 2 volume (energyValue J w) = (tagCutMap «ω»).compLpL 2 volume v) :
    K.compLpL 2 volume (chartError J χ w) =
      (tagCutMap «ω»).compLpL 2 volume (∑ i, (cutColumn (cutDeriv i χ) (DX i) +
        (1/2:ℝ) • cutColumn (cutDeriv i (cutDeriv i χ)) v)) := by
  have x := weakGradient_fiber K (energyValue J w) (fun i => energyGradient J i w)
    (energyValue_gradient J w)
  have y := weakGradient_fiber (tagCutMap «ω») v DX weak
  have same : ⇑(K.compLpL 2 volume (energyValue J w)) =ᵐ[volume.restrict univ]
      ⇑((tagCutMap «ω»).compLpL 2 volume v) :=
    EventuallyEq.of_eq (congrArg (fun u : Column n (Column 3 H) => (⇑u : Space n → Column 3 H)) val)
  have grad (i) : K.compLpL 2 volume (energyGradient J i w) =
      (tagCutMap «ω»).compLpL 2 volume (DX i) := by
    apply Lp.ext
    simpa only [Measure.restrict_univ] using weak_on_open isOpen_univ x y same i
  have term (i : Fin n) : K.compLpL 2 volume (cutColumn (cutDeriv i χ) (energyGradient J i w) +
      (1/2:ℝ) • cutColumn (cutDeriv i (cutDeriv i χ)) (energyValue J w)) =
      (tagCutMap «ω»).compLpL 2 volume (cutColumn (cutDeriv i χ) (DX i) +
      (1/2:ℝ) • cutColumn (cutDeriv i (cutDeriv i χ)) v) := by
    have a1 := (K.compLpL 2 (volume : Measure (Space n))).map_add
      (cutColumn (cutDeriv i χ) (energyGradient J i w))
      ((1/2:ℝ) • cutColumn (cutDeriv i (cutDeriv i χ)) (energyValue J w))
    have a2 := ((tagCutMap «ω»).compLpL 2 (volume : Measure (Space n))).map_add
      (cutColumn (cutDeriv i χ) (DX i)) ((1/2:ℝ) • cutColumn (cutDeriv i (cutDeriv i χ)) v)
    have s1 := (K.compLpL 2 (volume : Measure (Space n))).map_smul (1/2:ℝ)
      (cutColumn (cutDeriv i (cutDeriv i χ)) (energyValue J w))
    have s2 := ((tagCutMap «ω»).compLpL 2 (volume : Measure (Space n))).map_smul (1/2:ℝ)
      (cutColumn (cutDeriv i (cutDeriv i χ)) v)
    have g1 : K.compLpL 2 volume (cutColumn (cutDeriv i χ) (energyGradient J i w)) =
        (tagCutMap «ω»).compLpL 2 volume (cutColumn (cutDeriv i χ) (DX i)) :=
      (cutColumn_compLp K (cutDeriv i χ) (energyGradient J i w)).trans
        ((congrArg (cutColumn (cutDeriv i χ)) (grad i)).trans
        (cutColumn_compLp (tagCutMap (H := H) «ω») (cutDeriv i χ) (DX i)).symm)
    have g2 : K.compLpL 2 volume (cutColumn (cutDeriv i (cutDeriv i χ)) (energyValue J w)) =
        (tagCutMap «ω»).compLpL 2 volume (cutColumn (cutDeriv i (cutDeriv i χ)) v) :=
      (cutColumn_compLp K (cutDeriv i (cutDeriv i χ)) (energyValue J w)).trans
        ((congrArg (cutColumn (cutDeriv i (cutDeriv i χ))) val).trans
        (cutColumn_compLp (tagCutMap (H := H) «ω») (cutDeriv i (cutDeriv i χ)) v).symm)
    exact a1.trans ((congrArg₂ (· + ·) g1 (s1.trans ((congrArg ((1/2:ℝ) • ·) g2).trans s2.symm))).trans a2.symm)
  have hs := map_sum (K.compLpL 2 (volume : Measure (Space n)))
    (fun j => cutColumn (cutDeriv j χ) (energyGradient J j w) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j χ)) (energyValue J w)) Finset.univ
  have ht := map_sum ((tagCutMap (H := H) «ω»).compLpL 2 (volume : Measure (Space n)))
    (fun j => cutColumn (cutDeriv j χ) (DX j) +
      (1/2:ℝ) • cutColumn (cutDeriv j (cutDeriv j χ)) v) Finset.univ
  exact hs.trans ((Finset.sum_congr rfl fun i _ => term i).trans ht.symm)

/-- The price in the X test is exactly the norm of the same ordinary
RHS as for the y seed, now evaluated on the field observation. The
whole first letter only needs a value match and one weak X gradient. -/
theorem m1_letter_rhs (hn : 2 < n) (κ ζ C : ℝ) (χ : Cutoff n) («ω» : Cutoff 3)
    (k : Fin 3) (Y : Space n × Phys → H)
    (W : Fin 3 → Column n (energyGraph 3 IdH)) (DX : Fin n → Column n (Column 3 H))
    (J : E →L[ℝ] Column 3 H) (K : Column 3 H →L[ℝ] Column 3 H) (w : energyGraph n J) :
    let v := (energyValue (n := 3) IdH).compLpL 2 volume (W k)
    HasHilbertWeakGradientN v (fun i => DX i) →
    K.compLpL 2 volume (energyValue J w) = (tagCutMap «ω»).compLpL 2 volume v →
    cutColumn χ (m1LetterOrdinary hn κ ζ C «ω» k Y W DX) -
      K.compLpL 2 volume (chartError J χ w) = m1AdjointRhs hn κ ζ C χ «ω» k Y W DX := by
  intro v weak val
  have sub (x y : Column n (Column 3 H)) :
      cutColumn χ (x-y) = cutColumn χ x - cutColumn χ y := (tagCutMap χ).map_sub _ _
  have commute (x y z : Column n (Column 3 H)) :
      cutColumn χ ((tagCutMap «ω»).compLpL 2 volume x - y) - (tagCutMap «ω»).compLpL 2 volume z =
        (tagCutMap «ω»).compLpL 2 volume (cutColumn χ x - z) - cutColumn χ y := by
    have h1 := sub ((tagCutMap «ω»).compLpL 2 volume x) y
    have h2 := cutColumn_compLp (tagCutMap «ω») χ x
    have h3 := ((tagCutMap «ω»).compLpL 2 (volume : Measure (Space n))).map_sub (cutColumn χ x) z
    exact (congrArg (· - (tagCutMap «ω»).compLpL 2 volume z) h1).trans ((sub_right_comm _ _ _).trans
      (congrArg (· - cutColumn χ y) (h3.trans (congrArg (· - (tagCutMap «ω»).compLpL 2 volume z) h2)).symm))
  rw [letter_error J K w χ «ω» v DX weak val]
  unfold m1LetterOrdinary m1AdjointRhs
  exact commute _ _ _

end ThermalCrystals.Ground.LiftRegularity

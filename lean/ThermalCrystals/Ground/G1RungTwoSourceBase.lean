import ThermalCrystals.Ground.G1RungTwoSourceBaseStatements
import ThermalCrystals.Ground.G1RungTwoFactor
import ThermalCrystals.Ground.G1PhysicalCartesianTaylor
import ThermalCrystals.Ground.G1PhysicalShellLift

/-! # Match the paid source sum to the literal physical G1 source -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

open private g1_physical_cartesian_cancellation g1_cartesian_multiplier_split
  from ThermalCrystals.Ground.G1PhysicalCartesianTaylor

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

theorem g1_rungTwo_source_base_holds : E.g1_rungTwo_source_base_statement := by
  intro hN g η ρ hη c R Z ζ o δ hδ k a z hr b f U hb hcoeff hf hU
  let J := E.twoHolePhysicalSmoothMask c R (2 * δ)
  let Ju := E.twoHoleDepthSmoothMask c R δ 2
  let W := E.twoHoleWeightW1Mul η c R Z ζ o .one
  let T (x : Phys) := E.twoHoleGaugedAngularTail hN c R ζ k (x,z.2)
  let B (d : ℕ) (x : Phys) := E.g1GaugedBand hN c R ζ d (x,z.2)
  let V (x : Phys) : K := Ju (W (spectatorMul' S n (b x) (T x))) +
    ∑ d ∈ Finset.range k, Ju (W (spectatorMul' S n (g1CartesianRemainder b (k-d) x) (B d x)))
  have hJ : Ju = J := by
    change E.twoHolePhysicalSmoothMask c R ((8 * δ) / (2 : ℝ) ^ 2) = J
    rw [show 8 * δ / (2 : ℝ)^2 = 2 * δ by ring]
  have hW : W = ContinuousLinearMap.id ℂ K := by
    change E.twoHoleWeightMul η c R Z ζ o 0 0 = _
    unfold twoHoleWeightMul
    simp only [Real.rpow_zero, mul_one, spectatorMul'_const, Complex.ofReal_one, one_smul]
  have hpaid : ∀ᵐ θ : sphere (0 : Phys) 1 ∂sphMeasure,
      V (‖z.1‖ • (θ : Phys)) = U (‖z.1‖ • (θ : Phys), z.2) := by
    filter_upwards [hb] with θ hθ
    let x := ‖z.1‖ • (θ : Phys)
    have hbrem (d : ℕ) (hd : d ∈ Finset.range k) : BddSymbol (g1CartesianRemainder b (k-d) x) :=
      (@g1_cartesian_multiplier_split S n b (k-d) x hθ
        (fun j hj v => hcoeff j (by have := Finset.mem_range.mp hd; omega) v)).1
    change V x = U (x,z.2)
    simp only [V, hJ, hW, ContinuousLinearMap.id_apply, U, g1RungTwoPaidSplit, T, B, b]
    congr 1
    · exact E.g1_rungTwo_paid_factor_holds η hη c R Z ζ o δ hδ (b x) hθ (T x)
    · exact Finset.sum_congr rfl (fun d hd =>
        E.g1_rungTwo_paid_factor_holds η hη c R Z ζ o δ hδ
          (g1CartesianRemainder b (k-d) x) (hbrem d hd) (B d x))
  have hV : Integrable (fun θ : sphere (0 : Phys) 1 => Yk ⟨k,a⟩ θ • V (‖z.1‖ • (θ : Phys)))
      sphMeasure := hU.congr (hpaid.mono (fun θ hθ => congrArg (fun v : K => Yk ⟨k,a⟩ θ • v) hθ.symm))
  have hC : angCoeff ⟨k,a⟩ (fun x => J (f (x,z.2))) ‖z.1‖ =
      angCoeff ⟨k,a⟩ (fun x => U (x,z.2)) ‖z.1‖ := by
    calc
      _ = angCoeff ⟨k,a⟩ V ‖z.1‖ := by
        have hcancel := g1_physical_cartesian_cancellation E hN g η c R Z ζ o δ .one 2
          ⟨k,a⟩ z.2 hr hb hcoeff hV
        change angCoeff ⟨k,a⟩ (fun x => Ju (W (f (x,z.2)))) ‖z.1‖ =
          angCoeff ⟨k,a⟩ V ‖z.1‖ at hcancel
        rw [hJ, hW] at hcancel
        exact hcancel
      _ = _ := integral_congr_ae (hpaid.mono fun θ hθ => congrArg (fun v : K => Yk ⟨k,a⟩ θ • v) hθ)
  change J (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a z) = _
  calc
    _ = J (g1CutoffLift k a (twoHoleKappa Z k) (fun _ => 1) (fun _ => 1) f z) := by
      congr 1
      simp only [twoHoleLiftedSource, g1CutoffLift, f, one_mul, mul_one, ← smul_smul, neg_smul]
      exact (neg_smul _ _).symm
    _ = g1CutoffLift k a (twoHoleKappa Z k) (fun _ => 1) (fun _ => 1) (fun p => J (f p)) z :=
      (g1CutoffLift_spectator k a (twoHoleKappa Z k) (fun _ => 1) (fun _ => 1) J f z hf).symm
    _ = _ := by simp only [g1CutoffLift, hC]

end ThermalCrystals.Ground.GroundCell

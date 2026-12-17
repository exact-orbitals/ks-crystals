import ThermalCrystals.Ground.NormingPatchAmplitude
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Uniform smooth-gate data for the actual count and the two-patch field amplitude -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

/-- The cutoff is built in the two variables (S,M), where M is the square root of
one plus the integrated field energies on both observation patches. -/
def normingPhysicalPair {n : ℕ} (s m : Rep n) : Fin 2 → Rep n := ![s,m]

def normingPairDerivatives {n : ℕ} {S : Lattice} {s m : Rep n}
    (D : FirstDerivatives S s) (F : FirstDerivatives S m) :
    ∀ k, FirstDerivatives S (normingPhysicalPair s m k) :=
  Fin.cases D (Fin.cases F (fun i : Fin 0 => i.elim0))

private theorem pair_gradient_sum {n : ℕ} {S : Lattice} {s m : Rep n}
    (D : FirstDerivatives S s) (F : FirstDerivatives S m) (q : SectorConfig n) :
    (∑ p : Fin n × Fin 3, ∑ k, ((normingPairDerivatives D F k).d p.1 p.2 q)^2) =
      (∑ i, ∑ j, (D.d i j q)^2) + ∑ i, ∑ j, (F.d i j q)^2 := by
  simp only [Fin.sum_univ_two,Fintype.sum_prod_type]
  change (∑ i, ∑ j, ((D.d i j q)^2 + (F.d i j q)^2)) = _
  simp only [Finset.sum_add_distrib]

private theorem patch_volume {O : Set Phys} {x : Phys} {r : ℝ} (incl : O ⊆ closedBall x r) :
    (volume O).toReal ≤ (volume (closedBall (0:Phys) r)).toReal := by
  have h := ENNReal.toReal_mono ((isCompact_closedBall x r).measure_lt_top (μ:=volume)).ne (measure_mono incl)
  simpa only [EuclideanSpace.volume_closedBall] using h

/-- The slot derivatives descend through every periodic seam and satisfy one
joint square-gradient estimate. Its constant precedes all cells and spectator
numbers, and both patches may have arbitrary compact shape within their radii. -/
theorem norming_physical_pair_cost (Λ : Lattice) (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile)
    (r₁ r₂ : ℝ) : ∃ B ≥ (0:ℝ), ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ (hl : 1≤l) {H : Cell → ℝ}
      (hH : IsPeriodicGreen (Λ.supercell l hl) H) (c R : Phys) {O V : Set Phys}
      (hO : IsCompact O) (hV : IsCompact V), O ⊆ closedBall c r₁ → V ⊆ closedBall R r₂ →
      ∀ {I J : Phys → Phys} (hI : ContDiffOn ℝ 1 I O) (hJ : ContDiffOn ℝ 1 J V) {n : ℕ} (q : SectorConfig n),
      let S := Λ.supercell l hl
      let s := first (countSmooth S l (greenProjection S c) (greenProjection S R) n)
      let m := first (patchAmplitude_smooth hH η hI hJ hO hV (n:=n))
      (∑ p : Fin n × Fin 3, ∑ k, ((normingPairDerivatives s m k).d p.1 p.2 q)^2) ≤
        B*twoHoleCountMajorant l (greenProjection S c) (greenProjection S R) (fun i => (q i).1) := by
  obtain ⟨C,hC,l₀,budget⟩ := twoHole_physical_field_gradients Λ η hη r₁ r₂
  let A := 3*(2*(3*Real.pi*‖toCoordCLM Λ‖)^2)
  let W := (volume (closedBall (0:Phys) r₁)).toReal + (volume (closedBall (0:Phys) r₂)).toReal
  refine ⟨A+6*W*C,by dsimp [A,W]; positivity,l₀,?_⟩
  intro l hl₀ hl H hH c R O V hO hV Oc VR I J hI hJ n q S D F
  choose x hx using fun i => (greenProjection_openQuotient S).surjective (q i).1
  let count := twoHoleCountMajorant l (greenProjection S c) (greenProjection S R) (fun i => (q i).1)
  have hn : 0 ≤ count := zero_le_one.trans (one_le_twoHoleCountMajorant ..)
  have bounds := (budget l hl₀ hl hH c R hO hV Oc VR hI hJ x).2.2.2
  have countEq : twoHoleCountMajorant l (greenProjection S c) (greenProjection S R) (fun i => greenProjection S (x i)) = count :=
    congrArg (twoHoleCountMajorant l (greenProjection S c) (greenProjection S R)) (funext hx)
  rw [countEq] at bounds
  have area : (volume O).toReal + (volume V).toReal ≤ W := add_le_add (patch_volume Oc) (patch_volume VR)
  have scaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left area (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg hC hn)
  have fm := first_sq_le (patchAmplitude_smooth hH η hI hJ hO hV) q x hx
  simp only [patchAmplitude_lift] at fm
  have one := count_first_sq_le Λ l hl (greenProjection S c) (greenProjection S R) q
  rw [pair_gradient_sum]
  change (∑ i, ∑ j, (D.d i j q)^2) + ∑ i, ∑ j, (F.d i j q)^2 ≤ (A+6*W*C)*count
  have dm : (∑ i, ∑ j, (F.d i j q)^2) ≤ 3*(2*W*(C*count)) :=
    fm.trans (mul_le_mul_of_nonneg_left (bounds.trans scaled) (by norm_num))
  calc _ ≤ A*count + 3*(2*W*(C*count)) := add_le_add one dm
       _ = _ := by ring

end ThermalCrystals.Ground

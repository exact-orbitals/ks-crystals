import ThermalCrystals.Ground.FirstLiftAngularTest
import ThermalCrystals.Ground.FirstLiftMixedProjection
import ThermalCrystals.Ground.GenericAngularCuspGauge
import ThermalCrystals.Ground.TheoremJBSourceColumn

/-! # Receiver derivatives of the normalized lift in its Cartesian chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open AxisBootstrap ColumnEngine
open private firstLift_dyadic_le from ThermalCrystals.Ground.FirstLiftMixedInverse
open private g1_openDyadic_cover from ThermalCrystals.Ground.G1RungTwoDyadicWeakGlue

private theorem firstLift_radius_cover {R : ℝ} (hR : 0 < R) {a : ℝ} (ha : 0 < a) (ar : a < R) :
    ∃ m, a ∈ Ioo (dyadicShellRadius R m/2) (2*dyadicShellRadius R m) := by
  let x : Phys := a • EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  have hx : ‖x‖ = a := by
    simp [x,norm_smul,Real.norm_of_nonneg ha.le,EuclideanSpace.single,PiLp.norm_single]
  have mem : x ∈ ball (0 : Phys) R \ {0} :=
    ⟨mem_ball_zero_iff.mpr (hx.trans_lt ar),norm_pos_iff.mp (ha.trans_eq hx.symm)⟩
  obtain ⟨m,hm⟩ := mem_iUnion.mp (g1_openDyadic_cover hR mem)
  exact ⟨m,by rw [← hx]; exact hm⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The extra local mass here is just for the predecessor. For the
second derivative it is the first receiver shell estimate itself. -/
theorem FirstLiftMixedSource.normalized_receiver
    {r s ε A : ℝ} {i : Fin 3} {u f g : Phys × Phys → H}
    (src : FirstLiftMixedSource r s ε A i u f g) (hr : 0 < r)
    (hu : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      MemLp u 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)))
    (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ) :
    let U (h : Phys × Phys → H) (X : PartialWaveSpace d) (y : Phys) :=
      cuspGauge κ X • degreeLift d a h (X,y)
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)).restrict (ball 0 (r/2)),
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 s →
      (∫ y, fderiv ℝ φ y (EuclideanSpace.single i 1) • U u X y) =
        -∫ y, φ y • U f X y := by
  intro U
  let T := dyadicShellRadius (r/2)
  let P (p : ℝ) := ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 s →
    (∫ y, fderiv ℝ φ y (EuclideanSpace.single i 1) • angCoeff ⟨d,a⟩ (fun x => u (x,y)) p) =
      -∫ y, φ y • angCoeff ⟨d,a⟩ (fun x => f (x,y)) p
  have shell (m : ℕ) : ∀ᵐ p ∂(volume : Measure ℝ), p ∈ Ioo (T m/2) (2*T m) → P p := by
    have ht : 0 < T m := dyadicShellRadius_pos (half_pos hr) m
    have htr : T m ≤ r/2 := firstLift_dyadic_le (half_pos hr) m
    apply (ae_restrict_iff' measurableSet_Ioo).mp
    exact (src.angular_receiver ht htr (hu (T m) ht htr)).mono fun _ h => h ⟨d,a⟩
  have good : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Ioi 0), p < r/2 → P p := by
    filter_upwards [ae_restrict_of_ae (ae_all_iff.2 shell),ae_restrict_mem measurableSet_Ioi]
      with p h hp hpr
    obtain ⟨m,hm⟩ := firstLift_radius_cover (half_pos hr) hp hpr
    exact h m hm
  filter_upwards [ae_restrict_of_ae (ae_norm_of_ae (volume : Measure (PartialWaveSpace d))
    (P := fun p => p < r/2 → P p) good),ae_restrict_mem measurableSet_ball] with X hX hx
  intro φ hd hc hs
  let b := cuspGauge κ X * ‖X‖⁻¹^d
  have shift (D : Phys → ℝ) (v : Phys × Phys → H) :
      (∫ y, D y • U v X y) = b • (∫ y, D y • angCoeff ⟨d,a⟩ (fun x => v (x,y)) ‖X‖) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [U,degreeLift,b]
    rw [smul_smul (cuspGauge κ X),smul_comm (D y)]
  rw [shift _ u,shift _ f,hX (mem_ball_zero_iff.mp hx) φ hd hc hs,smul_neg]

end ThermalCrystals.Ground
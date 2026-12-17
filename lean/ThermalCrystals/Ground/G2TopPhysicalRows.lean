import ThermalCrystals.Ground.G2TopRadialRows
import ThermalCrystals.Ground.G1FirstLiftModeReadout
import ThermalCrystals.Ground.TheoremJBSourceColumn
import ThermalCrystals.Ground.GenericMultiplierGroundTagPoles

/-! # The common depth-two T2 witness for the once-gated top source -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "K" => ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)

/-- At the depth used by the first lift, retain the full kinetic row
family for the Taylor remainder as well as the critical modes. -/
theorem g2_top_T2_split {hN : 2 ≤ M.q * l ^ 3} {c R : Phys} {Z ζ : ℝ} {m₀ j₀ : ℕ}
    {q_max ε δ r s r_obs : ℝ} {η : NeutralSmear} {ρ C_shift C : ℝ}
    (h2B : TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ C_shift C l hl E hN)
    (hC : 0 ≤ C) (hqmax : 1 ≤ q_max) (k : ℕ) (hk : k ≤ m₀) :
    let A (d : ℕ) (z : Phys × Phys) : K := if d < k then E.g1GaugedBand hN c R ζ d z
      else E.twoHoleGaugedAngularTail hN c R ζ k z
    let W := E.twoHoleWeightMul η c R Z ζ (r_obs + ρ) 1 0
    let J := E.twoHolePhysicalSmoothMask c R (2 * δ)
    Nonempty (∀ d : Fin (k+1), G1RungTwoRawRows (fun z => J (W (A d z))) j₀ d r s ε C) := by
  classical
  intro A W J
  have hmask : E.twoHoleDepthSmoothMask c R δ 2 = J := by
    change E.twoHolePhysicalSmoothMask c R ((8 * δ) / (2 : ℝ) ^ 2) =
      E.twoHolePhysicalSmoothMask c R (2 * δ)
    rw [show 8 * δ / (2 : ℝ) ^ 2 = 2 * δ by ring]
  suffices hrows : ∀ d : Fin (k+1),
      Nonempty (G1RungTwoRawRows (fun z => J (W (A d z))) j₀ d r s ε C) from
    ⟨fun d => Classical.choice (hrows d)⟩
  intro d
  by_cases hd : d.val < k
  · have hband := @g1_physical_T2_band_holds Λ M c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ
      C_shift C l hl E hN h2B hC hqmax d.val (hd.le.trans hk) 1 (by decide) TwoHoleWeightW1.one
    rcases hband with ⟨u, hb, hy, hM, hD⟩
    refine ⟨{ row := u, base := ?_, receiver := hy, mass := hM, conormal := hD }⟩
    filter_upwards [hb] with z hz hx hyz
    simpa only [A, hd, if_true, TwoHoleWeightW1.exponents, add_zero, hmask] using hz hx hyz
  · have hdk : d.val = k := by
      have hd' : d.val < k + 1 := d.isLt
      omega
    rcases h2B with ⟨g, Q, rows, hSphere⟩
    have htail := rows k (hk.trans (Nat.le_succ m₀)) 2 (by decide) 1 0
      (by norm_num) (by norm_num) le_rfl (zero_le_one.trans hqmax)
    rcases htail with ⟨u, q, hb, hEval, hD, hy, hT1, hM⟩
    refine ⟨{ row := u, base := ?_, receiver := hy, mass := ?_, conormal := ?_ }⟩
    · filter_upwards [hb] with z hz hx hyz
      simpa only [A, hd, if_false, hmask] using hz hx hyz
    · intro σ w hσ hw t ht htr _ B
      obtain ⟨hu,hq,hbound⟩ := hM σ w hσ hw t ht htr
      refine ⟨hu, ?_⟩
      have hi := hu.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      have hiq := (hq.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul (t ^ 2)
      have hscale : 0 ≤ t ^ (-(3 : ℝ)) := Real.rpow_nonneg ht.le _
      have hle := mul_le_mul_of_nonneg_left
        (integral_mono hi (hi.add hiq) fun z =>
          le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hscale
      rw [hdk]
      refine (hle.trans hbound).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)
    · intro σ w V hσ hw t ht htr
      have hsub : g1RungTwoAnnulus t ⊆ ball (0 : Phys) r \ {0} := by
        rintro x ⟨hlo,hhi⟩
        refine ⟨mem_ball_zero_iff.mpr (hhi.trans_le (by linarith)), ?_⟩
        intro hz
        have hx0 : x = 0 := hz
        rw [hx0, norm_zero] at hlo
        linarith
      filter_upwards [hD w hw σ V hσ] with y hyz
      intro φ hφ hφc hs
      exact hyz φ hφ hφc (hs.trans hsub)

/-- The zero row of the same log tower reproduces the physical gauged
mode at almost every positive radius, with any fixed spectator map. -/
private theorem g2_top_T2_base (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ : ℝ)
    (d : ℕ) (β : Fin (2*d+1)) (T : K →L[ℂ] K) (u : ℕ → Phys × Phys → K)
    {r s : ℝ} (hb : ∀ᵐ z ∂(volume : Measure (Phys × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
      u 0 z = T (E.g1GaugedBand hN c R ζ d z)) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), t < r →
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
      g1LogLiftTower d β (twoHoleKappa Z d) (fun _ => 1) (-1)
        (fun i x => u i (x,y)) 0 (Real.log t) =
      T (Real.exp (twoHoleKappa Z d * t + ζ * ‖y‖) • E.twoHoleHarmonicCoeff hN c R d β t y) := by
  let κ := twoHoleKappa Z d
  have hθ : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      ∀ᵐ θ : sphere (0 : Phys) 1 ∂sphMeasure,
        ‖z.1‖ • (θ : Phys) ∈ ball (0 : Phys) r → z.2 ∈ ball 0 s →
          u 0 (‖z.1‖ • (θ : Phys),z.2) =
          T (E.g1GaugedBand hN c R ζ d (‖z.1‖ • (θ : Phys),z.2)) :=
    Measure.ae_ae_of_ae_prod ((AxisBootstrap.quasiMeasurePreserving_sphereMap (d := d)).ae hb)
  rw [Measure.volume_eq_prod] at hθ
  apply g2_top_ae_radius d
  have hpos : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), 0 < ‖X‖ :=
    ae_norm_of_ae _ (P := fun t => 0 < t) (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [Measure.ae_ae_of_ae_prod hθ, hpos] with X hX hp hXr
  filter_upwards [ae_restrict_of_ae hX, ae_restrict_mem measurableSet_ball] with y hy hys
  have hcoeff : angCoeff ⟨d,β⟩ (fun x => u 0 (x,y)) ‖X‖ =
      angCoeff ⟨d,β⟩ (fun x => T (E.g1GaugedBand hN c R ζ d (x,y))) ‖X‖ := by
    unfold angCoeff
    refine integral_congr_ae (hy.mono fun θ h => ?_)
    have hx : ‖X‖ • (θ : Phys) ∈ ball (0 : Phys) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hp.le, norm_eq_of_mem_sphere θ, mul_one]
      exact hXr
    exact congrArg (Yk ⟨d,β⟩ θ • ·) (h hx hys)
  have he := E.g1_gaugedBand_degreeLift_eq_mode hN c R Z ζ d β T (X,y) hp
  refine (g1LogLiftTower_zero d β κ (fun _ => 1) (fun _ => -1) u (X,y) hp).trans ?_
  change (-((1:ℝ) * Real.exp (κ * ‖X‖)) * (-1)) •
    (‖X‖⁻¹ ^ d • angCoeff ⟨d,β⟩ (fun x => u 0 (x,y)) ‖X‖) = _
  rw [one_mul, mul_neg_one, neg_neg, hcoeff]
  exact he

end GroundCell

end ThermalCrystals.Ground

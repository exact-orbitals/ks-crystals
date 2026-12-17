import ThermalCrystals.Ground.TheoremJTestedEquationStatements
import ThermalCrystals.Ground.TheoremJTestedEqAdmissible
import ThermalCrystals.Ground.TheoremJTestedEqBounds
import ThermalCrystals.Ground.TheoremJTestedEqPointwiseAe
import ThermalCrystals.Ground.TheoremJTestedEqBSource
import ThermalCrystals.Ground.TheoremJTestedEqRadial
import ThermalCrystals.Ground.TheoremJTestedEqTagLaplacian
import ThermalCrystals.Ground.TheoremJTestedEqFormTests
import ThermalCrystals.Ground.TheoremJTestedEqLift
import ThermalCrystals.Ground.TheoremJTestsGlue
import ThermalCrystals.Ground.TheoremJInstanceForm

/-!
# (I-eq) The tested equation

This module proves `testedEquation_instance_of_mask_width`: the tested equation together with
the integrability of its source on the chart ball.

For a test `Θ` fixed by the `8δ` mask `J₀`, the tested scalar `U = ⟪Θ, F⟫` of the chart column
solves a weak Poisson equation on the physical chart ball `Chart 0`, and its source is,
almost everywhere, `(Z/|x| + ζ/|y|) U − q_{(0,y)}[Θ, J₀ F] − ⟪Θ, B F⟫`. The degree lift
carries this equation to the degree-`d` chart. On the chart ball the lift of each source
term is the corresponding term of the statement: the Coulomb factor is radial in `x`, the frozen
form commutes with the angular coefficient through the norming carrier, and the cut
multiplier term is the tested `B` source. The constants are `C_E = 0` and `C = 0`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

namespace AxisBootstrap

variable {d : ℕ} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The degree lift commutes almost everywhere on the joint ball with a continuous linear map. -/
theorem ae_degreeLift_clm [CompleteSpace H] (T : H →L[ℂ] H') (a : Fin (2 * d + 1)) {ρ : ℝ}
    {V : Phys × Phys → H} (hV : IntegrableOn V (ball (0 : Chart 0) ρ)) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : Chart d) ρ)),
      T (degreeLift d a V z) = degreeLift d a (fun p => T (V p)) z := by
  filter_upwards [ae_angCoeff_clm (d := d) T ⟨d, a⟩ hV] with z hz
  simp only [degreeLift, T.map_smul_of_tower, hz]

/-- The degree lift is subtractive almost everywhere on the joint ball. -/
theorem degreeLift_sub_ae (a : Fin (2 * d + 1)) {ρ : ℝ} {V V' : Phys × Phys → H}
    (hV : IntegrableOn V (ball (0 : Chart 0) ρ)) (hV' : IntegrableOn V' (ball (0 : Chart 0) ρ)) :
    degreeLift d a (fun p => V p - V' p) =ᵐ[volume.restrict (ball (0 : Chart d) ρ)]
      fun z => degreeLift d a V z - degreeLift d a V' z := by
  filter_upwards [ae_angCoeff_sub (d := d) ⟨d, a⟩ hV hV'] with z hz
  simp only [degreeLift, hz, smul_sub]

/-- The degree lift of the Coulomb factor times a scalar: the factor is radial in the first tag. -/
theorem degreeLift_coulomb_mul (a : Fin (2 * d + 1)) (Z ζ : ℝ) (U : Phys × Phys → ℂ)
    (z : Chart d) :
    degreeLift d a (fun p => (((Z / ‖p.1‖ + ζ / ‖p.2‖ : ℝ)) : ℂ) * U p) z =
      (((Z / ‖z.1‖ + ζ / ‖z.2‖ : ℝ)) : ℂ) * degreeLift d a U z := by
  have h := angCoeff_radial_mul ⟨d, a⟩ (fun r : ℝ => (((Z / r + ζ / ‖z.2‖ : ℝ)) : ℂ))
    (fun x => U (x, z.2)) (norm_nonneg z.1)
  show (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, a⟩
      (fun x => (fun r : ℝ => (((Z / r + ζ / ‖z.2‖ : ℝ)) : ℂ)) ‖x‖ * U (x, z.2)) ‖z.1‖ = _
  rw [h]
  exact (mul_smul_comm _ _ _).symm

end AxisBootstrap

open AxisBootstrap

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- The spectator width `σ` and the increment cutoff `δ` play distinct
roles in the tested equation. The frozen form reads the `σ`-masked
column, while the first-tag source still uses the original cutoff `δ`.
Only the inequality `δ/l ≤ σ` is needed for the test support. -/
theorem testedEquation_instance_of_mask_width (hN : 2 ≤ M.q * l ^ 3)
    {hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys)
    {δ σ ρ C Bd Bs Zs ζs : ℝ} (_hδ : 0 < δ) (hδJ : 0 < σ)
    (hδB : δ / (l : ℝ) ≤ σ) (hρ : 0 < ρ)
    (hZ : twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c) = Zs)
    (hζ : twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R) = ζs)
    (hρinj : ρ ≤ greenInjectivityRadius (Λ.supercell l hl))
    (hcR : cellPoint (Λ.supercell l hl) R - cellPoint (Λ.supercell l hl) c ≠ 0)
    (Q : E.NormingExteriorForm hN' g (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) σ C)
    (cut : FieldTagCutoffs (Λ.supercell l hl))
    (hχ : EqOn cut.χ 1 (closedBall c ρ)) (hη : EqOn cut.η 1 (closedBall R ρ))
    (hcont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN g c R δ z.1 z.2)
      (ball 0 ρ))
    (hInc : ∀ z ∈ closedBall (0 : Phys × Phys) ρ,
      ∀ q ∈ twoHoleExteriorSet (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) (δ / (l : ℝ)),
        |E.twoHolePotentialIncrement hN' g (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) z q| ≤ Bd)
    (hsel : ∀ y ∈ closedBall (0 : Phys) ρ,
      |twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) 0 y| ≤ Bs)
    (d : ℕ) (a : Fin (2 * d + 1)) {Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    (hfix : twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2)
      (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) σ Θ = Θ)
    (hD : ∃ δ' : ℝ, 0 < δ' ∧ TwoHoleFormDomain (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) δ' Θ) :
    let S := Λ.supercell l hl
    let u : Chart d → ℂ := E.twoHoleTestedScalar hN c R d a Θ
    WeakPoissonOn (ball (0 : Chart d) ρ) u
      (physicalSource Zs ζs u (fun z =>
          ((0 : ℝ) : ℂ) * u z -
            E.twoHoleRegularFormPair hN' g (cellPoint S c) (cellPoint S R) Zs ζs 0 z.2 Θ
              (twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R)
                σ (E.twoHoleHarmonicCoeff hN c R d a ‖z.1‖ z.2)) -
            E.twoHoleTestedBSource hN g c R δ d a Θ z) 0) ∧
    IntegrableOn (fun z : Chart d =>
      -E.twoHoleRegularFormPair hN' g (cellPoint S c) (cellPoint S R) Zs ζs 0 z.2 Θ
        (twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R)
          σ (E.twoHoleHarmonicCoeff hN c R d a ‖z.1‖ z.2)) -
      E.twoHoleTestedBSource hN g c R δ d a Θ z) (ball 0 ρ) := by
  intro S u
  subst hZ hζ
  have hΘ := TwoHoleFormDomain.of_smoothMask_fixed hδJ le_rfl hfix hD
  have hsupp := mem_twoHoleSupport_of_smoothMask_fixed hδJ hδB hfix
  obtain ⟨θ, rfl⟩ := (Q.mem_domain_iff _).mp hΘ
  -- bounds of the increments
  have hBd0 : 0 ≤ max Bd 0 := le_max_right _ _
  have hzero (y : Phys) (hy : ‖y‖ ≤ ρ) : ((0 : Phys), y) ∈ closedBall (0 : Phys × Phys) ρ := by
    simp only [mem_closedBall_zero_iff, Prod.norm_def, norm_zero]
    exact max_le hρ.le hy
  have hBsup : ∀ z ∈ ball (0 : Phys × Phys) ρ,
      ∀ q ∈ twoHoleExteriorSet (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R) (δ / (l : ℝ)),
        |E.twoHoleFirstTagIncrement hN g c R z.1 z.2 q| ≤ 2 * max Bd 0 := by
    intro z hz q hq
    have hz' : z ∈ closedBall (0 : Phys × Phys) ρ := ball_subset_closedBall hz
    rw [E.twoHoleFirstTagIncrement_eq hN g c R z.1 z.2 q]
    have h1 := abs_le.mp (hInc (z.1, z.2) hz' q hq)
    have h2 := abs_le.mp (hInc (0, z.2) (hzero z.2
      ((norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz'))) q hq)
    rw [abs_le]
    constructor <;> linarith [le_max_left Bd 0]
  have huR : ∀ y ∈ ball (0 : Phys) ρ, ∀ᵐ p ∂columnMeasure' S (M.q * l ^ 3 - 2),
      Q.evaluation θ p ≠ 0 →
        |twoHoleOneTagIncrement M l hl g (cellPoint S R) y p.2.2.2| ≤ max Bd 0 + Bs := by
    intro y hy
    filter_upwards [hsupp] with p hp hne
    rw [E.twoHoleOneTagIncrement_eq_increment hN' g (cellPoint S c) (cellPoint S R) y p.2.2.2]
    have h1 := abs_le.mp (hInc _ (hzero y (mem_ball_zero_iff.mp hy).le) _
      (mem_twoHoleExteriorSet_of_mem_twoHoleSupport (hp hne)))
    have h2 := abs_le.mp (hsel y (ball_subset_closedBall hy))
    rw [abs_le]
    constructor <;> linarith [le_max_left Bd 0]
  have hselB : ∀ y ∈ ball (0 : Phys) ρ,
      |twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) 0 y| ≤ Bs :=
    fun y hy => hsel y (ball_subset_closedBall hy)
  -- the carrier section of the masked column
  obtain ⟨W, hW⟩ := E.exists_carrierSection_of_cutoffs hN c R hδJ Q cut
    (hχ.mono ball_subset_closedBall) (hη.mono ball_subset_closedBall)
  have hJF : ∀ᵐ z ∂(volume : Measure (Phys × Phys)), z ∈ ball (0 : Phys × Phys) ρ →
      TwoHoleFormDomain (cellPoint S c) (cellPoint S R) σ
        (twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R) σ
          (E.twoHoleChartColumn hN c R z)) := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hW] with z hz hmem
    exact (Q.mem_domain_iff _).mpr ⟨W z, hz hmem⟩
  -- the tested identity and the weak tag Laplacian on the physical chart
  have hae := E.tested_tagKinetic_ae hN g c R hδJ hδB hρinj hΘ hfix hJF hBsup huR
  obtain ⟨hUi, hKi, hWP⟩ :=
    E.twoHole_tested_tagLaplacian_of_cutoffs hN cut hχ hη (Q.evaluation θ)
  let F := E.twoHoleChartColumn hN c R
  let U : Phys × Phys → ℂ := fun z => ⟪Q.evaluation θ, F z⟫_ℂ
  let P : Phys × Phys → ℂ := fun z =>
    E.twoHoleRegularFormPair hN' g (cellPoint S c) (cellPoint S R)
      (twoHoleSiteCharge M l hl (cellPoint S c)) (twoHoleSiteCharge M l hl (cellPoint S R)) 0 z.2
      (Q.evaluation θ)
      (twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R) σ
        (F z))
  let Bv : Phys × Phys → ColumnSpace' S (M.q * l ^ 3 - 2) := fun z =>
    E.twoHoleBMultiplier hN g c R δ z.1 z.2 (F z)
  let Bt : Phys × Phys → ℂ := fun z => ⟪Q.evaluation θ, Bv z⟫_ℂ
  let A : Phys × Phys → ℂ := fun z =>
    (((twoHoleSiteCharge M l hl (cellPoint S c) / ‖z.1‖ +
      twoHoleSiteCharge M l hl (cellPoint S R) / ‖z.2‖ : ℝ)) : ℂ) * U z
  let G : Phys × Phys → ℂ := fun z => A z - P z - Bt z
  have hKG : (fun z : Phys × Phys => ⟪Q.evaluation θ,
      E.twoTagKinFirst hN (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2) +
        E.twoTagKinSecond hN (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2)⟫_ℂ)
      =ᵐ[volume.restrict (ball (0 : Chart 0) ρ)] G := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr hae] with z hz
    exact hz
  have hWP0 : WeakPoissonOn (ball (0 : Chart 0) ρ) U G :=
    (WeakPoissonOn.congr_ae (EventuallyEq.refl _ _) hKG).mp hWP
  have hGi : IntegrableOn G (ball (0 : Chart 0) ρ) := hKi.congr_fun_ae hKG
  have hL := weakPoissonOn_degreeLift hUi hGi hWP0 d a
  -- integrability of the pieces on the physical chart ball
  have : IsFiniteMeasure (volume.restrict (ball (0 : Phys × Phys) ρ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hFi : IntegrableOn F (ball (0 : Phys × Phys) ρ) := by
    have h := ((E.memLp_chartColumn_cutoff hN c R cut).restrict
      (ball (0 : Phys × Phys) ρ)).integrable one_le_two
    refine IntegrableOn.congr_fun h (fun z hz => ?_) measurableSet_ball
    have hz1 : z.1 + c ∈ closedBall c ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact ((norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)).le
    have hz2 : z.2 + R ∈ closedBall R ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)).le
    simp only [hχ hz1, hη hz2, Pi.one_apply, mul_one, one_smul]
    rfl
  have hWi : IntegrableOn (fun z => W z) (ball (0 : Phys × Phys) ρ) :=
    ((Lp.memLp W).restrict (ball (0 : Phys × Phys) ρ)).integrable one_le_two
  have hP : IntegrableOn P (ball (0 : Phys × Phys) ρ) :=
    (E.testedPair_chart_integrableOn_of_uniform hN c R hcR hδJ Q θ hρinj W hW huR hselB).1
  have hBv : IntegrableOn Bv (ball (0 : Phys × Phys) ρ) :=
    E.integrableOn_twoHoleBMultiplier_column hN g c R δ hcont
      (fun z hz => E.norm_twoHoleBMultiplier_le hN g c R δ z.1 z.2 (by positivity)
        (hBsup z hz)) hFi
  have hBt : IntegrableOn Bt (ball (0 : Phys × Phys) ρ) :=
    (innerSL ℂ (Q.evaluation θ)).integrable_comp hBv
  have hA : IntegrableOn A (ball (0 : Phys × Phys) ρ) := by
    refine IntegrableOn.congr_fun ((hGi.add hP).add hBt) (fun z _ => ?_) measurableSet_ball
    show A z - P z - Bt z + P z + Bt z = A z
    ring
  have hAP : IntegrableOn (fun z => A z - P z) (ball (0 : Phys × Phys) ρ) := hA.sub hP
  -- the lifted data on the degree-`d` chart ball
  have hu : degreeLift d a U =ᵐ[volume.restrict (ball (0 : Chart d) ρ)] u := by
    filter_upwards [ae_degreeLift_clm (innerSL ℂ (Q.evaluation θ)) a hFi] with z hz
    exact hz.symm
  have e1 : degreeLift d a G =ᵐ[volume.restrict (ball (0 : Chart d) ρ)]
      fun z => degreeLift d a (fun p => A p - P p) z - degreeLift d a Bt z :=
    degreeLift_sub_ae a hAP hBt
  have e2 := degreeLift_sub_ae (d := d) a hA hP
  have e3 : ∀ᵐ z ∂(volume.restrict (ball (0 : Chart d) ρ)), degreeLift d a P z =
      E.twoHoleRegularFormPair hN' g (cellPoint S c) (cellPoint S R)
        (twoHoleSiteCharge M l hl (cellPoint S c)) (twoHoleSiteCharge M l hl (cellPoint S R)) 0
        z.2 (Q.evaluation θ)
        (twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R) σ
          (E.twoHoleHarmonicCoeff hN c R d a ‖z.1‖ z.2)) := by
    filter_upwards [AxisBootstrap.ae_integrable_sphereSlice (d := d) hFi,
      AxisBootstrap.ae_integrable_sphereSlice (d := d) hWi,
      AxisBootstrap.ae_sphereSlice_congr (d := d) (V := fun p => Q.evaluation (W p))
        (V' := fun p => twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R)
          σ (F p)) hW,
      ae_restrict_mem measurableSet_ball] with z h1 h2 h3 hz
    exact (E.testedPair_harmonicCoeff hN c R hcR hδJ Q θ (fun p => W p) d a ‖z.1‖ z.2 h1 h2 h3
      (huR z.2 (mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz))))).symm
  have e4 : ∀ᵐ z ∂(volume.restrict (ball (0 : Chart d) ρ)),
      E.twoHoleTestedBSource hN g c R δ d a (Q.evaluation θ) z = degreeLift d a Bt z := by
    filter_upwards [ae_degreeLift_clm (innerSL ℂ (Q.evaluation θ)) a hBv] with z hz
    exact hz
  refine ⟨(WeakPoissonOn.congr_ae hu ?_).mp hL, ?_⟩
  · filter_upwards [e1, e2, e3, e4, hu] with z h1 h2 h3 h4 h5
    rw [h1, h2, degreeLift_coulomb_mul, h5, h3, ← h4]
    simp only [physicalSource, pole, Pi.zero_apply, add_zero, Complex.ofReal_zero, zero_mul,
      zero_sub, Complex.real_smul]
    push_cast
    ring
  · refine ((integrableOn_degreeLift' (d := d) hP a).neg.sub
      (integrableOn_degreeLift' (d := d) hBt a)).congr_fun_ae ?_
    filter_upwards [e3, e4] with z p b
    exact congrArg₂ (fun x y : ℂ => -x - y) p b.symm

/-- **The tested equation for one volume.** Fix a hole scale `δ > 0`, a chart radius `ρ` inside
the injectivity ball, a norming realization `Q` of the exterior form at scale `8δ/l`, tag cutoffs
equal to one on the closed balls of radius `ρ`, a continuous cut multiplier `B`, a bound of the
regular increment on the exterior at scale `δ/l` and a bound of the selected pair increment.
Then for every test fixed by the `8δ/l` mask, in the form domain at some scale, the tested scalar
solves the tested equation on the degree-`d` chart ball of radius `ρ`, with `C_E = 0`. -/
theorem testedEquation_instance (hN : 2 ≤ M.q * l ^ 3)
    {hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys)
    {δ ρ C Bd Bs Zs ζs : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hZ : twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c) = Zs)
    (hζ : twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R) = ζs)
    (hρinj : ρ ≤ greenInjectivityRadius (Λ.supercell l hl))
    (hcR : cellPoint (Λ.supercell l hl) R - cellPoint (Λ.supercell l hl) c ≠ 0)
    (Q : E.NormingExteriorForm hN' g (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) (8 * δ / (l : ℝ)) C)
    (cut : FieldTagCutoffs (Λ.supercell l hl))
    (hχ : EqOn cut.χ 1 (closedBall c ρ)) (hη : EqOn cut.η 1 (closedBall R ρ))
    (hcont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN g c R δ z.1 z.2)
      (ball 0 ρ))
    (hInc : ∀ z ∈ closedBall (0 : Phys × Phys) ρ,
      ∀ q ∈ twoHoleExteriorSet (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) (δ / (l : ℝ)),
        |E.twoHolePotentialIncrement hN' g (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) z q| ≤ Bd)
    (hsel : ∀ y ∈ closedBall (0 : Phys) ρ,
      |twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) 0 y| ≤ Bs)
    (d : ℕ) (a : Fin (2 * d + 1)) {Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    (hfix : twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2)
      (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) (8 * δ / (l : ℝ)) Θ = Θ)
    (hD : ∃ δ' : ℝ, 0 < δ' ∧ TwoHoleFormDomain (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) δ' Θ) :
    let S := Λ.supercell l hl
    let u : Chart d → ℂ := E.twoHoleTestedScalar hN c R d a Θ
    WeakPoissonOn (ball (0 : Chart d) ρ) u
      (physicalSource Zs ζs u (fun z =>
          ((0 : ℝ) : ℂ) * u z -
            E.twoHoleRegularFormPair hN' g (cellPoint S c) (cellPoint S R) Zs ζs 0 z.2 Θ
              (twoHoleSmoothMask S (M.q * l ^ 3 - 2) (cellPoint S c) (cellPoint S R)
                (8 * δ / (l : ℝ)) (E.twoHoleHarmonicCoeff hN c R d a ‖z.1‖ z.2)) -
            E.twoHoleTestedBSource hN g c R δ d a Θ z) 0) :=
  (E.testedEquation_instance_of_mask_width hN g c R hδ (by positivity)
    (div_le_div_of_nonneg_right (by linarith) (by positivity)) hρ hZ hζ hρinj hcR
    Q cut hχ hη hcont hInc hsel d a hfix hD).1

end GroundCell

end ThermalCrystals.Ground

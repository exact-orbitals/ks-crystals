import ThermalCrystals.OrientedWardIncrement
import ThermalCrystals.GibbsShortRangeGreenTransfer
import ThermalCrystals.GreenLocalRepresentative
import ThermalCrystals.NewtonPoint

/-! # The smeared far field: one oscillation estimate for both relocation costs

The doubly smeared potential of a signed charge list,
`Ψ_X(θ) = Σ_c q_c K_η(θ - p_c)` with `K_η = symmetricSmearPair S G η`, is the
outer smear of the singly smeared potential `Φ_X = smearedPotential S G η X`:
in any physical chart,

`∫ η(t - y) Φ_X(p + t) dt = Ψ_X(p + y)`.

Hence the difference `Ψ_X(p+y) - Ψ_X(p+z)` is the `dipole` of the chart of
`Φ_X`, and the library's `WardShell.dipole_square` bounds its square by the
local electrostatic field energy `fieldEnergy O` of `Φ_X` on any compact
collar `O` of the two points (`doubleSmear_oscillation_sq`). This is the
shared far-field input of both relocation costs:

* the collar far-field cost (`CollarFarFieldCost`), whose remote potential is
  `Ψ` of the remote charges up to an additive constant;
* the smeared relocation profile (`SmearedRelocationProfile`), whose
  relocation difference is exactly a difference of `Ψ` of the spectators.

Single sources are controlled pointwise by `uniform_restoredSelf_drop`
(`doubleSmear_pair_drop`). -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.PhysicalBoundary

open private singletonKernel from ThermalCrystals.OrientedWardIncrement

/-- Doubly smeared potential of a signed charge list. -/
def doubleSmearPotential (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (X : List (ℝ × Cell))
    (θ : Cell) : ℝ :=
  (X.map fun c => c.1 * symmetricSmearPair S G η (θ - c.2)).sum

/-- The singly smeared potential of a charge list read in the physical chart
with reduced center `p`. -/
def smearChart (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (X : List (ℝ × Cell))
    (p : Fin 3 → ℝ) (v : Phys) : ℝ :=
  smearedPotential S G η X (toCell (p + toCoord S v))

theorem fullSmearChart_eq_smearChart {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (x : SectorConfig (M.q*l^3)) (p : Fin 3 → ℝ) :
    fullSmearChart B η x p = smearChart (Λ.supercell l hl) B.green η (chargeList M hl x) p := rfl

theorem chart_toCell_sub (S : Lattice) (p : Fin 3 → ℝ) (u v : Phys) :
    toCell (p + toCoord S u) - toCell (p + toCoord S v) = toCell (toCoord S (u - v)) := by
  have e : toCoord S (u - v) = toCoord S u - toCoord S v := Matrix.mulVec_sub _ _ _
  rw [e]
  change toCell ((p + toCoord S u) - (p + toCoord S v)) = toCell (toCoord S u - toCoord S v)
  congr 1
  abel

theorem smearChart_contDiff (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) : ContDiff ℝ ∞ (smearChart S G η X p) := by
  let Q := smearedPotential S G η X
  have hs : ContDiff ℝ ∞ (Q ∘ toCell) := smearedPotential_contDiff S hG η X
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  exact hs.comp (contDiff_const.add T.contDiff)

/-- One source: the outer smear of the singly smeared unit potential is the
doubly smeared pair kernel. -/
theorem singleton_probe_chart (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (p : Fin 3 → ℝ) (c : Cell) (y : Phys) :
    (∫ t, η.profile (t - y) * smearedPotential S G η [(1,0)] (toCell (p + toCoord S t) - c)) =
      symmetricSmearPair S G η (toCell (p + toCoord S y) - c) := by
  let v := WardShell.inputPoint S (toCell p) c
  have hv : toCell (p + toCoord S v) = c := chart_inputPoint S p c
  have h1 (t : Phys) : toCell (p + toCoord S t) - c = toCell (toCoord S (t - v)) := by
    rw [← hv, chart_toCell_sub]
  simp_rw [h1]
  have h := singleton_chart_probe S hG η v y
  change (∫ t, η.profile (t - y) * smearedPotential S G η [(1,0)] (toCell (toCoord S (t - v)))) = _ at h
  rw [h, ← symmetricSmearPair_at_physical S hG η]

theorem smearedPotential_nil (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear) :
    smearedPotential S G η [] = 0 := by
  funext θ
  rw [smearedPotential_sources S hG]
  simp

theorem smearedPotential_cons (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (c : ℝ × Cell) (X : List (ℝ × Cell)) (θ : Cell) :
    smearedPotential S G η (c :: X) θ =
      c.1 * smearedPotential S G η [(1,0)] (θ - c.2) + smearedPotential S G η X θ := by
  rw [smearedPotential_sources S hG, smearedPotential_sources S hG η X]
  simp

/-- **Chart probe identity.** The outer smear of the chart of `Φ_X` is `Ψ_X`. -/
theorem probe_smearChart (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) (y : Phys) :
    (∫ t, η.profile (t - y) * smearChart S G η X p t) =
      doubleSmearPotential S G η X (toCell (p + toCoord S y)) := by
  have hred : Continuous (fun t : Phys => toCell (p + toCoord S t)) := by
    have hT : Continuous (fun t : Phys => p + toCoord S t) :=
      continuous_const.add ((Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)
    exact (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).continuous.comp hT
  have hint (F : Cell → ℝ) (hF : Continuous F) :
      Integrable (fun t => η.profile (t - y) * F (toCell (p + toCoord S t))) volume :=
    (hF.comp hred).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (η.smooth.continuous.comp (continuous_id.sub continuous_const))
      (η.compact.comp_homeomorph (Homeomorph.subRight y))
  induction X with
  | nil =>
    simp [smearChart, smearedPotential_nil S hG, doubleSmearPotential]
  | cons c X ih =>
    have hc : Continuous (smearedPotential S G η [(1,0)]) :=
      continuous_of_isSmoothCell (smearedPotential_contDiff S hG η _)
    have hX : Continuous (smearedPotential S G η X) :=
      continuous_of_isSmoothCell (smearedPotential_contDiff S hG η _)
    unfold smearChart at ih ⊢
    simp_rw [smearedPotential_cons S hG η c X, mul_add]
    have h1 := (hint (fun θ => smearedPotential S G η [(1,0)] (θ - c.2))
      (hc.comp (continuous_id.sub continuous_const))).const_mul c.1
    rw [integral_add (h1.congr (ae_of_all _ fun t => by ring)) (hint _ hX), ih]
    have e : (∫ t, η.profile (t - y) * (c.1 * smearedPotential S G η [(1,0)] (toCell (p + toCoord S t) - c.2))) =
        c.1 * ∫ t, η.profile (t - y) * smearedPotential S G η [(1,0)] (toCell (p + toCoord S t) - c.2) := by
      rw [← integral_const_mul]
      congr 1; funext t; ring
    rw [e, singleton_probe_chart S hG η p c.2 y]
    simp [doubleSmearPotential]

/-- The dipole of the chart of `Φ_X` is the difference of `Ψ_X`. -/
theorem dipole_smearChart (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) (y z : Phys) :
    WardShell.dipole η.profile (smearChart S G η X p) y z =
      doubleSmearPotential S G η X (toCell (p + toCoord S y)) -
        doubleSmearPotential S G η X (toCell (p + toCoord S z)) := by
  have hφ := (smearChart_contDiff S hG η X p).continuous
  have integ (q : Phys) : Integrable (fun t => η.profile (t - q) * smearChart S G η X p t) volume :=
    hφ.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (η.smooth.continuous.comp (continuous_id.sub continuous_const))
      (η.compact.comp_homeomorph (Homeomorph.subRight q))
  rw [← probe_smearChart S hG η X p y, ← probe_smearChart S hG η X p z, ← integral_sub (integ y) (integ z)]
  unfold WardShell.dipole
  congr 1; funext t; ring

/-- **Shared far-field oscillation bound.** The doubly smeared potential of
any charge list oscillates between two points of a chart ball of radius `4h`
by at most `8h·‖η‖₂·√(fieldEnergy O Φ_X)`, on any compact collar `O`. -/
theorem doubleSmear_oscillation_sq (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) {O : Set Phys} (hO : IsCompact O)
    {h : ℝ} (hh : 0 < h) {y z : Phys} (hy : y ∈ closedBall (0:Phys) (4*h))
    (hz : z ∈ closedBall (0:Phys) (4*h))
    (collar : ∀ v ∈ closedBall (0:Phys) (4*h), ∀ t ∈ tsupport η.profile, v - t ∈ O) :
    (doubleSmearPotential S G η X (toCell (p + toCoord S y)) -
        doubleSmearPotential S G η X (toCell (p + toCoord S z)))^2 ≤
      64*h^2*WardShell.smearMass η.profile*WardShell.fieldEnergy O (smearChart S G η X p) := by
  have hφ := smearChart_contDiff S hG η X p
  have hg : Continuous (gradient (smearChart S G η X p)) :=
    (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  have he : MemLp (gradient (smearChart S G η X p)) 2 (volume.restrict O) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
      ((hg.norm.pow 2).continuousOn.integrableOn_compact hO)
  have c0 : WardShell.center h (0 : WardShell.Index) = 0 := by
    ext d; simp [WardShell.center]
  rw [← dipole_smearChart S hG η X p y z]
  exact WardShell.dipole_square η.smooth η.compact η.even η.mass hφ he hh (c := 0)
    (by rwa [c0]) (by rwa [c0]) (by rwa [c0])

/-! ## Single sources and the bare Green function far from the pole -/

theorem symmetricSmearPair_neg (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (d : Cell) :
    symmetricSmearPair S G η (-d) = symmetricSmearPair S G η d := by
  unfold symmetricSmearPair
  rw [neg_neg, add_comm]

theorem greenProjection_eq (S : Lattice) (v : Phys) : greenProjection S v = toCell (toCoord S v) := rfl

/-- **Single-source drop.** Uniformly in the supercell, the doubly smeared pair
kernel changes by at most `A(‖v‖² + ‖w‖²)` between two chart points. -/
theorem doubleSmear_pair_drop (Λ : Lattice) (η : NeutralSmear) :
    ∃ A ≥ (0:ℝ), ∀ l (hl : 1 ≤ l) (G : Cell → ℝ), IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ v w : Phys, |symmetricSmearPair (Λ.supercell l hl) G η (greenProjection (Λ.supercell l hl) v) -
        symmetricSmearPair (Λ.supercell l hl) G η (greenProjection (Λ.supercell l hl) w)| ≤
          A * (‖v‖^2 + ‖w‖^2) := by
  obtain ⟨A, hA, drop⟩ := uniform_restoredSelf_drop Λ η
  refine ⟨A, hA, fun l hl G hG v w => ?_⟩
  rw [greenProjection_eq, greenProjection_eq, symmetricSmearPair_at_physical _ hG,
    symmetricSmearPair_at_physical _ hG]
  have h1 := drop l hl G hG v
  have h2 := drop l hl G hG w
  calc _ = |(restoredSelf (Λ.supercell l hl) G η 0 - restoredSelf (Λ.supercell l hl) G η w) -
        (restoredSelf (Λ.supercell l hl) G η 0 - restoredSelf (Λ.supercell l hl) G η v)| := by
        congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

open private greenTileRep shortKernel_support from ThermalCrystals.GreenSmearing

theorem greenProjection_greenTileRep (S : Lattice) (j : Fin 3 → ℤ) (θ : Cell) :
    greenProjection S (greenTileRep S j θ) = θ := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
  change toCell (toCoord S (fromCoord S (e θ).val)) = θ
  rw [toCoord_fromCoord]
  exact (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm.trans (e.symm_apply_apply θ)

/-- The periodized short Newton defect vanishes away from the image of the
ball of radius `2r`. -/
theorem greenPeriodize_shortKernel_far (S : Lattice) (hN : NewtonEnclosedMassLaw) {r : ℝ}
    {η : NeutralSmear} (hη : GreenSmear r η.profile) {θ : Cell}
    (hθ : θ ∉ greenProjection S '' closedBall 0 (2*r)) :
    greenPeriodize S (shortKernel η.profile) θ = 0 := by
  unfold greenPeriodize
  have h0 (j : Fin 3 → ℤ) : shortKernel η.profile (greenTileRep S j θ) = 0 := by
    by_contra hne
    exact hθ ⟨_, shortKernel_support hN hη hne, greenProjection_greenTileRep S j θ⟩
  simp [h0]

/-- **The bare Green function far from the pole.** Almost everywhere off the
image of the ball of radius `2r`, the Green function is the doubly smeared
kernel minus the zero-mode constant `m = shortKernelMass/vol`. -/
theorem green_far_ae (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (hN : NewtonEnclosedMassLaw) {r : ℝ} {η : NeutralSmear} (hη : GreenSmear r η.profile) :
    ∀ᵐ d ∂μcell, d ∉ greenProjection S '' closedBall 0 (2*r) →
      G d = symmetricSmearPair S G η d - shortKernelMass η.profile / S.vol := by
  filter_upwards [green_smear_split hN euclidean_newton_poisson hη hG] with d h2 hd
  rw [h2, greenPeriodize_shortKernel_far S hN hη hd,
    ← symmetricSmearPair_eq_greenPhysicalConvolution S hG η hη]
  ring

end ThermalCrystals.PhysicalBoundary

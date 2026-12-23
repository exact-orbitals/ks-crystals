module

public import ThermalCrystals.OrientedWardIncrement
public import ThermalCrystals.GibbsShortRangeGreenTransfer
public import ThermalCrystals.GreenLocalRepresentative
public import ThermalCrystals.NewtonPoint

/-! The oscillation of a smeared Coulomb potential. For a list `X` of charges `q_c` at `p_c`, let
`Φ_X` be the smeared potential and `Ψ_X(θ) = Σ_c q_c K_η(θ - p_c)` the doubly smeared one, where
`K_η` is the pair kernel. Then `Ψ_X` is the convolution of `Φ_X` with `η`, and the difference of
`Ψ_X` at two points is bounded by the square root of the field energy of `Φ_X` near them. A single
source is treated separately, with a bound uniform in the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Interacting

/-- Doubly smeared potential of a signed charge list. -/
def doubleSmearPotential (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (X : List (ℝ × Cell))
    (θ : Cell) : ℝ :=
  (X.map fun c => c.1 * symmetricSmearPair S G η (θ - c.2)).sum

/-- The smeared potential of a list of charges in Cartesian coordinates about the point `p`. -/
def smearChart (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (X : List (ℝ × Cell))
    (p : Fin 3 → ℝ) (v : Phys) : ℝ :=
  smearedPotential S G η X (toCell (p + toCoord S v))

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

/-- For one unit charge, smearing the smeared potential once more gives the pair kernel. -/
theorem singleton_probe_chart (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (p : Fin 3 → ℝ) (c : Cell) (y : Phys) :
    (∫ t, η.profile (t - y) * smearedPotential S G η [(1,0)] (toCell (p + toCoord S t) - c)) =
      symmetricSmearPair S G η (toCell (p + toCoord S y) - c) := by
  let v := CubePartition.inputPoint S (toCell p) c
  have hv : toCell (p + toCoord S v) = c := chart_inputPoint S p c
  have h1 (t : Phys) : toCell (p + toCoord S t) - c = toCell (toCoord S (t - v)) := by
    rw [← hv, chart_toCell_sub]
  simp_rw [h1]
  have h := singleton_chart_probe S hG η v y
  change (∫ t, η.profile (t - y) * smearedPotential S G η [(1,0)] (toCell (toCoord S (t - v)))) = _ at h
  rw [h, ← symmetricSmearPair_at S hG η]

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

/-- Smearing `Φ_X` once more gives `Ψ_X`. -/
theorem cubicLattice_smearChart (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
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

/-- The difference of `Ψ_X` at two points is the integral of `Φ_X` against the difference of two
translates of `η`. -/
theorem dipole_smearChart (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) (y z : Phys) :
    CubePartition.dipole η.profile (smearChart S G η X p) y z =
      doubleSmearPotential S G η X (toCell (p + toCoord S y)) -
        doubleSmearPotential S G η X (toCell (p + toCoord S z)) := by
  have hφ := (smearChart_contDiff S hG η X p).continuous
  have integ (q : Phys) : Integrable (fun t => η.profile (t - q) * smearChart S G η X p t) volume :=
    hφ.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (η.smooth.continuous.comp (continuous_id.sub continuous_const))
      (η.compact.comp_homeomorph (Homeomorph.subRight q))
  rw [← cubicLattice_smearChart S hG η X p y, ← cubicLattice_smearChart S hG η X p z, ← integral_sub (integ y) (integ z)]
  unfold CubePartition.dipole
  congr 1; funext t; ring

/-- Let `y` and `z` lie in a ball of radius `4h`, and let `O` be a compact set that contains this
ball enlarged by the support of `η`. Then `|Ψ_X(y) - Ψ_X(z)| ≤ 8 h ‖η‖₂ (field energy of Φ_X in
O)^(1/2)`. -/
theorem doubleSmear_oscillation_sq (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) {O : Set Phys} (hO : IsCompact O)
    {h : ℝ} (hh : 0 < h) {y z : Phys} (hy : y ∈ closedBall (0:Phys) (4*h))
    (hz : z ∈ closedBall (0:Phys) (4*h))
    (collar : ∀ v ∈ closedBall (0:Phys) (4*h), ∀ t ∈ tsupport η.profile, v - t ∈ O) :
    (doubleSmearPotential S G η X (toCell (p + toCoord S y)) -
        doubleSmearPotential S G η X (toCell (p + toCoord S z)))^2 ≤
      64*h^2*CubePartition.smearMass η.profile*CubePartition.fieldEnergy O (smearChart S G η X p) := by
  have hφ := smearChart_contDiff S hG η X p
  have hg : Continuous (gradient (smearChart S G η X p)) :=
    (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  have he : MemLp (gradient (smearChart S G η X p)) 2 (volume.restrict O) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
      ((hg.norm.pow 2).continuousOn.integrableOn_compact hO)
  have c0 : CubePartition.center h (0 : FourierMode) = 0 := by
    ext d; simp [CubePartition.center]
  rw [← dipole_smearChart S hG η X p y z]
  exact CubePartition.dipole_square η.smooth η.compact η.even hφ he hh (c := 0)
    (by rwa [c0]) (by rwa [c0]) (by rwa [c0])

/-! ## Single sources and the bare Green function far from the pole -/

theorem symmetricSmearPair_neg (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (d : Cell) :
    symmetricSmearPair S G η (-d) = symmetricSmearPair S G η d := by
  unfold symmetricSmearPair
  rw [neg_neg, add_comm]

/-- Uniformly in the supercell, the pair kernel changes by at most `A (|v|² + |w|²)` between `v`
and `w`. -/
theorem doubleSmear_pair_drop (Λ : Lattice) (η : NeutralSmear) :
    ∃ A ≥ (0:ℝ), ∀ l (hl : 1 ≤ l) (G : Cell → ℝ), IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ v w : Phys, |symmetricSmearPair (Λ.supercell l hl) G η (greenProjection (Λ.supercell l hl) v) -
        symmetricSmearPair (Λ.supercell l hl) G η (greenProjection (Λ.supercell l hl) w)| ≤
          A * (‖v‖^2 + ‖w‖^2) := by
  obtain ⟨A, hA, drop⟩ := uniform_restoredSelf_drop Λ η
  refine ⟨A, hA, fun l hl G hG v w => ?_⟩
  rw [greenProjection_eq, greenProjection_eq, symmetricSmearPair_at _ hG,
    symmetricSmearPair_at _ hG]
  have h1 := drop l hl G hG v
  have h2 := drop l hl G hG w
  calc _ = |(selfInteraction (Λ.supercell l hl) G η 0 - selfInteraction (Λ.supercell l hl) G η w) -
        (selfInteraction (Λ.supercell l hl) G η 0 - selfInteraction (Λ.supercell l hl) G η v)| := by
        congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

theorem greenProjection_greenTileRep (S : Lattice) (j : Fin 3 → ℤ) (θ : Cell) :
    greenProjection S (greenTileRep S j θ) = θ := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
  change toCell (toCoord S (fromCoord S (e θ).val)) = θ
  rw [toCoord_fromCoord]
  exact (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm.trans (e.symm_apply_apply θ)

/-- The periodized difference between the Newton kernel and its smeared form vanishes outside the
ball of radius `2r`. -/
theorem greenPeriodize_shortKernel_far (S : Lattice) {r : ℝ}
    {η : NeutralSmear} (hη : GreenSmear r η.profile) {θ : Cell}
    (hθ : θ ∉ greenProjection S '' closedBall 0 (2*r)) :
    greenPeriodize S (shortKernel η.profile) θ = 0 := by
  unfold greenPeriodize
  have h0 (j : Fin 3 → ℤ) : shortKernel η.profile (greenTileRep S j θ) = 0 := by
    by_contra hne
    exact hθ ⟨_, pointShort_support (greenDoubleSmear_data hη) hne, greenProjection_greenTileRep S j θ⟩
  simp [h0]

/-- Outside the ball of radius `2r`, the periodic Green function is the pair kernel minus a
constant. -/
theorem green_far_ae (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    {r : ℝ} {η : NeutralSmear} (hη : GreenSmear r η.profile) :
    ∀ᵐ d ∂μcell, d ∉ greenProjection S '' closedBall 0 (2*r) →
      G d = symmetricSmearPair S G η d - shortKernelMass η.profile / S.vol := by
  filter_upwards [green_smear_split hη hG] with d h2 hd
  rw [h2, greenPeriodize_shortKernel_far S hη hd,
    ← symmetricSmearPair_eq_greenConvolution S hG η hη]
  ring

end ThermalCrystals.Interacting

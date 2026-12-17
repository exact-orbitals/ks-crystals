import ThermalCrystals.GibbsShortRangeStability
import ThermalCrystals.GreenSmearing

/-! Physical kernel identification for the smeared Green kernel of `GreenSmearing`. -/
noncomputable section
open MeasureTheory
open scoped Convolution ENNReal
namespace ThermalCrystals.PhysicalBoundary

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-- Exact pointwise identification with the physical convolution of `GreenSmearing`. -/
theorem symmetricSmearPair_eq_greenPhysicalConvolution (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) (q : Cell) :
    symmetricSmearPair S G η q =
      greenPhysicalConvolution S G (greenPeriodize S (greenDoubleSmear η.profile)) q := by
  let ρ := greenDoubleSmear η.profile
  let g := fun θ : Cell => G (q-θ)
  have hg : Integrable g μcell := hG.1.comp_sub_left q
  have hl := locallyIntegrable_lift_of_cell S (hg.smul_measure ENNReal.ofReal_ne_top)
  have hρ := greenDoubleSmear_data hη
  have hc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Phys) (2*a)) (hρ.support_ball.trans Metric.ball_subset_closedBall)
  have he := greenPeriodize_pairing S (g := g) hc
    (hl.integrable_smul_left_of_hasCompactSupport hρ.smooth.continuous hc)
  rw [symmetricSmearPair_eq_physical_pair S hG]
  change (∫ y, ρ y • S.lift g y) = _
  rw [← he]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_comm _ _

/-- Choose the positive part at the exceptional torus pole of the periodized
short defect. The physical Hamiltonian samples the same a.e. kernel. -/
def positiveShort (S : Lattice) (η : NeutralSmear) (θ : Cell) : ℝ :=
  max (greenPeriodize S (shortKernel η.profile) θ) 0

theorem positiveShort_measurable (S : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) : Measurable (positiveShort S η) := by
  let ρ := greenDoubleSmear η.profile
  have hρ : Measurable ρ := (greenDoubleSmear_data hη).smooth.continuous.measurable
  have hb : Measurable greenBareCoulomb := measurable_norm.inv
  have hi : StronglyMeasurable (fun p : Phys × Phys => greenBareCoulomb p.2 * ρ (p.1-p.2)) :=
    ((hb.comp measurable_snd).mul (hρ.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  have hw : Measurable (shortKernel η.profile) := hb.sub (hi.integral_prod_right' (ν := volume)).measurable
  apply Measurable.max _ measurable_const
  apply Measurable.tsum
  intro j
  exact hw.comp ((continuous_fromCoord S).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))).measurable))

/-- The actual one-body multiplier used by the frozen-tag transfer is
nonnegative everywhere and Borel measurable, including the pole. -/
theorem shortNuclearPotential_data {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) :
    let S := Λ.supercell l hl
    let W := shortNuclearPotential M hl (positiveShort S η)
    Measurable W ∧ ∀ θ, 0 ≤ W θ := by
  classical
  let _ := M.fintypeSite
  intro S W
  constructor
  · exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun b _ =>
      measurable_const.mul ((positiveShort_measurable S η hη).comp (measurable_id.sub measurable_const))
  · intro θ
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (M.charge_pos b).le (le_max_right _ _)

theorem positiveShort_eq_ae (S : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) (hN : NewtonEnclosedMassLaw) :
    positiveShort S η =ᵐ[μcell] greenPeriodize S (shortKernel η.profile) := by
  have null : μcell ({0} : Set Cell) = 0 := by
    by_contra hn
    exact (measure_ne_top μcell Set.univ) (Set.infinite_univ.meas_eq_top ⟨μcell ({0} : Set Cell),hn,fun x _ =>
      le_of_eq (by simp)⟩)
  filter_upwards [compl_mem_ae_iff.mpr null] with θ hθ
  apply max_eq_left
  apply tsum_nonneg
  intro j
  let e := UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
  let r := fromCoord S (e θ).val
  have hr : toCell (toCoord S r) = θ := by
    rw [show toCoord S r = (e θ).val from toCoord_fromCoord S _]
    exact (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm.trans (e.symm_apply_apply θ)
  refine (shortKernel_bounds hN hη (x := r) ?_).1
  intro h
  apply hθ
  rw [← hr, h]
  change toCell (S.A⁻¹.mulVec 0) = 0
  rw [Matrix.mulVec_zero]
  rfl

/-- A uniform absolute self bound and the normalized short-kernel sampling
for the same physical field kernel and one nonnegative representative. -/
theorem short_kernel_uniform_data (Λ : Lattice) (η : NeutralSmear) {δ a d : ℝ}
    (hη : GreenSmear a η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8*δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (haδ : 2*a ≤ δ) (had : 4*a < d) (hN : NewtonEnclosedMassLaw)
    (hP : NewtonPotentialPoisson) (hLocal : GreenOffPoleLocalLaw) :
    ∃ b ≥ (0:ℝ), ∀ l (hl : 1 ≤ l) (G : Cell → ℝ),
      let S := Λ.supercell l hl
      let K := symmetricSmearPair S G η
      let w := positiveShort S η
      let m := shortKernelMass η.profile / S.vol
      IsPeriodicGreen S G → K 0 ≤ b ∧ (∀ θ, 0 ≤ w θ) ∧ 0 ≤ m ∧
        G =ᵐ[μcell] fun θ => K θ + w θ - m := by
  obtain ⟨b,hb,hself⟩ := green_self_bounded hLocal Λ hη hδ hsep haδ had
  refine ⟨b,hb,?_⟩
  intro l hl G S K w m hG
  refine ⟨?_, fun _ => le_max_right _ _, ?_, ?_⟩
  · exact (le_abs_self _).trans (by simpa only [K, symmetricSmearPair_eq_greenPhysicalConvolution S hG η hη] using hself l hl G hG)
  · apply div_nonneg _ (abs_nonneg _)
    apply integral_nonneg_of_ae
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Phys)) (0 : Phys))] with x hx
    exact (shortKernel_bounds hN hη hx).1
  · filter_upwards [green_smear_split hN hP hη hG, positiveShort_eq_ae S η hη hN] with θ hx hy
    simpa only [K, w, symmetricSmearPair_eq_greenPhysicalConvolution S hG η hη, hy] using hx

/-- Uniform level stability with the short kernel and the self constant
supplied by the retained Green estimates. The only remaining estimate on
wavefunctions is one localized tag of a finite Fourier cutoff. -/
theorem short_stability_of_green_and_tag_hardy {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {G₁ : Cell → ℝ} (h₁ : IsPeriodicGreen Λ G₁)
    {δ a d : ℝ} (hη : GreenSmear a η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8*δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (haδ : 2*a ≤ δ) (had : 4*a < d) (hN : NewtonEnclosedMassLaw)
    (hP : NewtonPotentialPoisson) (hLocal : GreenOffPoleLocalLaw) (D : ℝ) :
    ∃ A : ℝ, ∀ l (hl : 1 ≤ l) β (B : GibbsCell M β l hl) c j,
      let S := Λ.supercell l hl
      let N := M.q*l^3
      let w := positiveShort S η
      let W := shortNuclearPotential M hl w
      (∀ k (i : Fin N), let v := sectorTruncate S k (B.ψ j)
        let g := fun x : SectorConfig N => W (x i).1 * ‖v x‖^2
        Integrable g (fermionConfigMeasure S N) ∧
          (∫ x, g x ∂fermionConfigMeasure S N) ≤
            (∑ t, ‖sectorGradient S v i t‖^2)/4 + D*‖v‖^2) →
      c + (1/2:ℝ)*B.levelKineticEnergy j + B.levelDirichletEnergy η j - A*(l:ℝ)^3 ≤
        B.levels.energy j + c := by
  obtain ⟨b,_,hdata⟩ := short_kernel_uniform_data Λ η hη hδ hsep haδ had hN hP hLocal
  refine ⟨primitiveClampedEnergy M G₁ η + M.q*(b/2+D), ?_⟩
  intro l hl β B c j S N w W htag
  obtain ⟨hb,hw,hm,hs⟩ := hdata l hl B.green B.green_eq
  exact B.level_stability_of_tag_cutoffs η h₁ w _ b D c hm j hb hw hs htag

end ThermalCrystals.PhysicalBoundary

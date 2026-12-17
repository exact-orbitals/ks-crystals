import ThermalCrystals.SharedWardShortPairRows
import ThermalCrystals.SharedWardPeriodicProfile
import ThermalCrystals.SharedWardRelativeMultiplier
import ThermalCrystals.SharedWardGibbsStress
import ThermalCrystals.PhysicalSmearChoice
import ThermalCrystals.SharedCountCalibratedPoleCore
import ThermalCrystals.SharedCountClassicalInputs
import ThermalCrystals.GibbsShortRangeGreenTransfer
import ThermalCrystals.Ground.TagForce
import ThermalCrystals.Ground.SmearDipoleKernel

/-!
# The singular product rule of the tag force (first half)

First file of (MB). For every level `u` of the ground eigensystem, the tagged
slot `t` and every Fourier mode `k` of the tag position, the weak Ward integrand of the full
conducting-Ewald Coulomb energy is minus the expectation of the tag force:

`∫ U(x) e_k(x_t) (i q_a |u|² + 2 Re ū ∂_a u) = -∫ (∂_a U)(x) e_k(x_t) |u|²`,

where `∂_a U` is the tag force `GroundCell.tagForce` read on the configuration. This is the
product rule `∂_a (U |u|²) = (∂_a U) |u|² + U ∂_a |u|²` tested against `e_k`, for the singular
Coulomb multiplier.

Route. The canonical representative `Ĝ = E.greenRep` splits off the pole as a smooth periodic
part plus the periodized short Newton defect (`GroundCell.green_smear` with a double smear).
The smooth part has a global Cartesian jet (`SharedWard.periodicProfile`); the short part is
handled by the cutoff limit `short_column_pairing_limit`. Pair terms use the library's
`short_pair_term` and `pair_profile_ward`; nuclear (one-body) terms use their one-body twins
proved here, with the one-body Hardy input from the continuous one-body marginal of an `H²`
state. Summing over all terms of `coulomb` and reading the tagged slot gives the tag force
(`GroundCell.tagForce_eq`).
-/

noncomputable section

open MeasureTheory Set Complex Filter Topology Metric
open scoped ComplexConjugate ENNReal ContDiff

namespace ThermalCrystals.Ground

open SharedWard PhysicalBoundary

open private relative_frequency_energy from ThermalCrystals.SharedWardRelativeDensity
open private shortKernel_smeared_smooth from ThermalCrystals.GreenSmearing
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

local notation "Mode" => Fin 3 → ℤ

/-! ## One-body profiles -/

section OneBody

variable {N : ℕ}

/-- The sign of a one-body coordinate under a move of slot `t`. -/
private def bodySign (i t : Fin N) : ℝ := if t = i then 1 else 0

/-- A cell profile read at one electron position relative to a fixed cell point. -/
private def bodyProfile (i : Fin N) (y : Cell) (f : C(Cell,ℝ)) : C(SectorConfig N,ℝ) :=
  ⟨fun q => f ((q i).1 - y), f.continuous.comp (by fun_prop)⟩

private theorem body_shift (S : Lattice) (i t : Fin N) (y : Cell) (a : Fin 3) (r : ℝ)
    (x : SectorConfig N) :
    (sectorDisplace S (sectorAxis t a r) x i).1 - y =
      toCell (toCoord S ((bodySign i t * r) • EuclideanSpace.single a 1)) + ((x i).1 - y) := by
  have z : toCell (toCoord S (0:Phys)) = 0 := by
    change toCell (S.A⁻¹.mulVec 0) = 0; rw [Matrix.mulVec_zero]; rfl
  simp only [sectorDisplace, sectorAxis]
  by_cases ti : t = i
  · subst t
    simp only [bodySign, ite_true, one_mul, Pi.single_eq_same]
    abel
  · simp only [bodySign, ti, ite_false, zero_mul, zero_smul, Pi.single_eq_of_ne (Ne.symm ti), z,
      zero_add]

private theorem body_along (S : Lattice) (i t : Fin N) (y : Cell) (a : Fin 3)
    (f g : C(Cell,ℝ)) (der : ∀ (x : Cell) (s : ℝ), HasDerivAt (fun r => f
      (toCell (toCoord S (r • EuclideanSpace.single a 1)) + x))
      (g (toCell (toCoord S (s • EuclideanSpace.single a 1)) + x)) s) :
    WardPilot.Along S t a (bodyProfile i y f) (bodySign i t • bodyProfile i y g) := by
  intro x s
  let pos r := (sectorDisplace S (sectorAxis t a r) x i).1 - y
  change HasDerivAt (fun r => f (pos r)) (bodySign i t * g (pos s)) s
  dsimp only [pos]
  simp_rw [body_shift S i t y a]
  have h := (der ((x i).1 - y) (bodySign i t * s)).comp s
    ((hasDerivAt_id s).const_mul (bodySign i t))
  convert (by simpa only [one_mul, mul_one, Function.comp_def, id_eq] using h) using 1; ring

/-- The exact jet of a one-body profile: only the slot `i` moves it. -/
private def bodyProfileDerivatives (S : Lattice) (i : Fin N) (y : Cell)
    (P : WardPilot.Profile S) : GateKinetic.Derivatives S (bodyProfile i y P.val) where
  d t a := bodySign i t • bodyProfile i y (P.d a)
  dd t a := bodySign i t • (bodySign i t • bodyProfile i y (P.dd a))
  first t a := body_along S i t y a _ _ (P.deriv a)
  second t a x s := (body_along S i t y a _ _ (P.deriv₂ a) x s).const_mul _

/-- The regular one-body Ward identity on an `H²` vector. -/
private theorem body_profile_ward (S : Lattice) (i t : Fin N) (y : Cell) (a : Fin 3)
    (k : Fin 3 → ℤ) (P : WardPilot.Profile S) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    let D := WardPilot.first S u t a
    let x := fun q : SectorConfig N => (q i).1 - y
    (∫ q, (P.val (x q):ℂ) * tagMode t k q *
      (I * (S.momentum 0 k a : ℂ) * (conj (u q)*u q) + conj (D q)*u q + conj (u q)*D q)
      ∂fermionConfigMeasure S N) =
    -(∫ q, ((bodySign i t * P.d a (x q):ℝ):ℂ)*tagMode t k q*(conj (u q)*u q)
      ∂fermionConfigMeasure S N) :=
  scalar_force_ibp S t a k u hu (bodyProfileDerivatives S i y P)

end OneBody

/-! ## One-body Hardy input from the continuous one-body marginal -/

section OneBodyHardy

variable {N : ℕ}

private theorem body_qmp (S : Lattice) (i : Fin N) (y : Cell) :
    QuasiMeasurePreserving (fun q : SectorConfig N => (q i).1 - y)
      (fermionConfigMeasure S N) μcell := by
  cases N with
  | zero => exact i.elim0
  | succ n => exact exterior_centered_tag S i (fun _ => y) measurable_const

/-- The one-body marginal of an `H²` state has a density with square-summable weighted
Fourier coefficients (one-body twin of `relative_square_fourier`). -/
private theorem body_square_fourier (S : Lattice) (i : Fin N) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) :
    ∃ d : Cell → ℝ, Integrable d μcell ∧
      Summable (fun k => (primitiveWeight k*‖coeff (fun x => (d x:ℂ)) k‖)^2) ∧
      Measure.map (fun q : SectorConfig N => (q i).1 - 0)
      ((fermionConfigMeasure S N).withDensity fun q => ENNReal.ofReal (‖u q‖^2)) =
      μcell.withDensity (fun x => ENNReal.ofReal (d x)) := by
  let μ := fermionConfigMeasure S N
  let V q := ENNReal.ofReal (‖u q‖^2)
  let δ (q : SectorConfig N) := (q i).1 - 0
  let ν := Measure.map δ (μ.withDensity V)
  have md : Measurable δ := by dsimp only [δ]; fun_prop
  have sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  let : IsFiniteMeasure (μ.withDensity V) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable sq.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mpr sq)
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have qm : QuasiMeasurePreserving δ μ μcell := body_qmp S i 0
  have ac : ν ≪ μcell := (qm.mono_left (withDensity_absolutelyContinuous μ V)).absolutelyContinuous
  let d (x : Cell) := (ν.rnDeriv μcell x).toReal
  have idn : Integrable d μcell := integrableOn_univ.mp
    (Measure.integrableOn_toReal_rnDeriv (μ:=ν) (ν:=μcell) (measure_ne_top _ _))
  let J := SectorSpin N × SectorFreq N
  let a (p : J) := sectorCoeff S u p.1 p.2
  let b (p : J) := p.2 i
  let e (k : Mode) : J ≃ J := (Equiv.refl (SectorSpin N)).prodCongr (Equiv.addRight (Pi.single i k))
  have shift k p : b (e k p) = b p + k := by
    change ((p.2 + Pi.single i k : SectorFreq N) i) = p.2 i + k
    simp
  let c (k : Mode) := coeff (fun x => (d x:ℂ)) k
  have raw (k : Mode) : HasSum (fun p : J => conj (a (e k p))*a p) (c (-k)) := by
    let T := tagModeKet S i (-k) u
    have eqn : (∫ x, UnitAddTorus.mFourier k x ∂ν) = inner ℂ T u := by
      rw [show ν = _ from rfl, integral_map md.aemeasurable
          (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀
          ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
      apply integral_congr_ae
      filter_upwards [tagModeKet_ae S i (-k) u] with q h
      simp only [T, h, δ, sub_zero, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
        RCLike.inner_apply, tagMode, UnitAddTorus.mFourier_neg, map_mul, starRingEnd_self_apply,
        Complex.ofReal_pow]
      rw [← Complex.conj_mul' (u q)]
      ring
    have rhs : c (-k) = inner ℂ T u := by
      rw [← eqn, ← integral_rnDeriv_smul ac]
      unfold c coeff
      simp only [neg_neg]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by change _ = (d x:ℂ)*_; ring
    rw [rhs]
    apply (sector_parseval S T u).congr_fun
    intro p
    have hT : sectorCoeff S T p.1 p.2 = sectorCoeff S u p.1 (p.2 + Pi.single i k) := by
      rw [show T = tagModeKet S i (-k) u from rfl, tagModeKet_coeff, neg_neg]
    rw [hT]
    rfl
  have z := (folded_coherence_square b e shift a (fun k => c (-k)) raw
    (relative_frequency_energy S i u hu)).1
  have norm : Summable (fun k => (primitiveWeight k*‖c k‖)^2) := by
    apply ((Equiv.neg Mode).summable_iff.mpr z).congr
    intro k
    simp [primitiveWeight]
  refine ⟨d, idn, norm, (Measure.withDensity_rnDeriv_eq _ _ ac).symm.trans
    (withDensity_congr_ae ?_)⟩
  exact (Measure.rnDeriv_lt_top ν μcell).mono fun x hx => (ENNReal.ofReal_toReal hx.ne).symm

/-- One-body forces in `L¹` of the cell are integrable on every `H²` state. -/
private theorem body_force_integrable (S : Lattice) (i : Fin N) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) {f : Cell → ℝ} (mf : Measurable f) (hf : Integrable f μcell) :
    Integrable (fun q => ‖u q‖^2 * f ((q i).1 - 0)) (fermionConfigMeasure S N) := by
  let V q := (‖u q‖^2).toNNReal
  let δ (q : SectorConfig N) := (q i).1 - 0
  have mv : Measurable V := ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).real_toNNReal
  have md : Measurable δ := by dsimp [δ]; fun_prop
  obtain ⟨d0, hi, hs, rep0⟩ := body_square_fourier S i u hu
  obtain ⟨_, _, synth⟩ := PhysicalBoundary.folded_density_synthesis S
  obtain ⟨D, _, ae, _, _, _, _⟩ := synth hi hs le_rfl
  have rep := rep0.trans (withDensity_congr_ae (ae.mono fun _ h => congrArg ENNReal.ofReal h))
  have d : Measurable (fun x => (D x).toNNReal) := D.continuous.measurable.real_toNNReal
  have bounded : Integrable (fun x => ((D x).toNNReal:ℝ) • f x) μcell := by
    let g : C(Cell,ℝ) := ⟨fun x => ((D x).toNNReal:ℝ), by fun_prop⟩
    exact hf.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ fun x => g.norm_coe_le_norm x)
  have target := (integrable_withDensity_iff_integrable_coe_smul d).2 bounded
  change Integrable f (μcell.withDensity (fun x => ENNReal.ofReal (D x))) at target
  rw [← rep] at target
  have pull := (integrable_map_measure mf.aestronglyMeasurable md.aemeasurable).mp target
  have out := (integrable_withDensity_iff_integrable_coe_smul mv).1 pull
  simpa only [V, δ, Function.comp_apply, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul] using out

/-- **One-body Hardy input.** A one-body potential in `L²` of the cell, about any cell point,
multiplies every `H²` state into `L²`. -/
private theorem body_potential_column (S : Lattice) (i : Fin N) (y : Cell)
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) {f : Cell → ℝ} (mf : Measurable f)
    (hf : MemLp f 2 μcell) :
    MemLp (fun q => f ((q i).1 - y) * ‖u q‖) 2 (fermionConfigMeasure S N) := by
  let δ (q : SectorConfig N) := (q i).1 - y
  have md : Measurable δ := by dsimp only [δ]; fun_prop
  apply (memLp_two_iff_integrable_sq ((mf.comp md).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable u).norm)).mpr
  have hg : Integrable (fun x => f (x - y) ^ 2) μcell := hf.integrable_sq.comp_sub_right y
  have hi := body_force_integrable S i u hu ((mf.pow_const 2).comp (measurable_id.sub_const y)) hg
  apply hi.congr
  exact ae_of_all _ fun q => by simp only [Pi.mul_apply, Function.comp_apply, δ, sub_zero, id]; ring

end OneBodyHardy

/-! ## The one-body short Ward term -/

section ShortBody

variable {N : ℕ}

private theorem ae_ne_zero_of_qmp {S : Lattice} {δ : SectorConfig N → Cell}
    (qm : QuasiMeasurePreserving δ (fermionConfigMeasure S N) μcell) :
    ∀ᵐ q ∂fermionConfigMeasure S N, δ q ≠ 0 := by
  have off : ∀ᵐ x ∂μcell, x ≠ (0:Cell) := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using MeasurableEigen.cell_singleton 0
  exact qm.ae off

private theorem chart_ne_zero (S : Lattice) (b : Fin 3 → ℝ) {θ : Cell} (hθ : θ ≠ 0) :
    hardyChartPosition S b θ ≠ 0 := by
  intro zero
  have h := (chart_relative_inverse S b).2 θ
  rw [zero] at h
  apply hθ
  rw [← h]
  change toCell (S.A⁻¹.mulVec 0) = 0
  rw [Matrix.mulVec_zero]
  rfl

private theorem pair_qmp (S : Lattice) (p c : Fin N) (ne : c ≠ p) :
    QuasiMeasurePreserving (fun q : SectorConfig N => (q p).1 - (q c).1)
      (fermionConfigMeasure S N) μcell := by
  cases N with
  | zero => exact p.elim0
  | succ n =>
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ne
    exact exterior_centered_tag S p (fun q => (q a).1) (measurable_fst.comp (measurable_pi_apply a))

/-- The weak first variation of the periodized short defect about a fixed cell point
(one-body twin of `periodic_short_pair_ward`). -/
private theorem body_short_ward (S : Lattice) (b : Fin 3 → ℝ) {R : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear R η) (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b)
    (i t : Fin N) (y : Cell) (e : Fin 3) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) :
    let δ (q : SectorConfig N) := (q i).1 - y
    let D := WardPilot.first S u t e
    let V := periodizedSmear S (shortKernel η)
    let P := periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1))
    (∫ q, (V (δ q):ℂ)*tagMode t k q*(I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+conj (D q)*u q+
        conj (u q)*D q) ∂fermionConfigMeasure S N) = -(bodySign i t:ℂ)*
      (∫ q, (P (δ q):ℂ)*tagMode t k q*(conj (u q)*u q) ∂fermionConfigMeasure S N) := by
  intro δ D V P
  have hN : NewtonEnclosedMassLaw := newtonEnclosedMassLaw
  let μ := fermionConfigMeasure S N
  let p := hardyChartPosition S b
  let z q := p (δ q)
  let v := EuclideanSpace.single e (1:ℝ)
  let A q := tagMode t k q*(I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q)
  let B q := tagMode t k q*(conj (u q)*u q)
  have mp := (measurePreserving_hardyChartPosition S b).measurable
  have mδ : Measurable δ := by dsimp only [δ]; fun_prop
  have qm : QuasiMeasurePreserving δ μ μcell := body_qmp S i y
  have nz : ∀ᵐ q ∂μ, z q ≠ 0 := (ae_ne_zero_of_qmp qm).mono fun q hq => chart_ne_zero S b hq
  have domain := body_potential_column S i y u hu mp.norm.inv (chart_inverse_distance S b)
  have lim := short_column_pairing_limit S μ hη hN (mp.comp mδ) nz t k e v u D (Lp.memLp u)
    (Lp.memLp D) domain
  have supp := short_tsupport hN hη
  have val (f : Phys → ℝ) (s : tsupport f ⊆ closedBall (0:Phys) (2*R)) (x) :
      periodizedSmear S f x = f (p x) := periodized_chart_value S b (s.trans inside) x
  have df (f : Phys → ℝ) (s : tsupport f ⊆ closedBall (0:Phys) (2*R)) :=
    val (fun y => fderiv ℝ f y v) ((tsupport_fderiv_apply_subset (f:=f) ℝ v).trans s)
  have left := lim.1
  have right := lim.2.const_mul (-(bodySign i t:ℂ))
  have same : (fun r : ℝ => ∫ q, (shortCutoff η r (z q):ℂ)*A q ∂μ) =ᶠ[𝓝[>] 0]
      fun r => -(bodySign i t:ℂ)*(∫ q, (fderiv ℝ (shortCutoff η r) (z q) v:ℂ)*B q ∂μ) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    let f := shortCutoff η r
    have s : tsupport f ⊆ closedBall (0:Phys) (2*R) := tsupport_mul_subset_right.trans supp
    let G := PhysicalBoundary.compactPhysicalProfile S (shortCutoff_smooth hη hr)
      (isCompact_closedBall (0:Phys) (2*R) |>.of_isClosed_subset (isClosed_tsupport _) s)
    have h := body_profile_ward S i t y e k G u hu
    change (∫ q, (periodizedSmear S f (δ q):ℂ)*tagMode t k q*_ ∂μ) =
      -(∫ q, ((bodySign i t * periodizedSmear S (fun y => fderiv ℝ f y v) (δ q):ℝ):ℂ)*
        tagMode t k q*(conj (u q)*u q) ∂μ) at h
    simp only [val f s, df f s, Complex.ofReal_mul, mul_assoc] at h
    rw [integral_const_mul] at h
    simpa only [A, B, z, f, mul_assoc, neg_mul] using h
  have eqn := tendsto_nhds_unique (left.congr' same) right
  simp only [Function.comp_apply] at eqn
  simpa only [V, P, val _ supp, df _ supp, A, B, z, v, mul_assoc] using eqn

/-- The Ward integrand of the periodized short defect about a fixed cell point is integrable. -/
private theorem body_short_integrable_V (S : Lattice) (b : Fin 3 → ℝ) {R : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear R η) (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b)
    (i t : Fin N) (y : Cell) (e : Fin 3) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) :
    Integrable (fun q => (periodizedSmear S (shortKernel η) ((q i).1 - y):ℂ)*tagMode t k q*
      (I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+conj (WardPilot.first S u t e q)*u q+
        conj (u q)*WardPilot.first S u t e q)) (fermionConfigMeasure S N) := by
  have hN : NewtonEnclosedMassLaw := newtonEnclosedMassLaw
  let D := WardPilot.first S u t e
  let μ := fermionConfigMeasure S N
  let δ (q : SectorConfig N) := (q i).1 - y
  let z q := hardyChartPosition S b (δ q)
  let X q := I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q
  have mp := (measurePreserving_hardyChartPosition S b).measurable
  have mδ : Measurable δ := by dsimp only [δ]; fun_prop
  have mz : Measurable z := mp.comp mδ
  have nz : ∀ᵐ q ∂μ, z q ≠ 0 :=
    (ae_ne_zero_of_qmp (body_qmp S i y)).mono fun q hq => chart_ne_zero S b hq
  have val (q) : periodizedSmear S (shortKernel η) (δ q) = shortKernel η (z q) :=
    (short_chart_values S b hN hη inside (δ q) (EuclideanSpace.single e 1)).1
  have vm := body_potential_column S i y u hu mp.norm.inv (chart_inverse_distance S b)
  change MemLp (fun q => ‖z q‖⁻¹*‖u q‖) 2 μ at vm
  have um := Lp.memLp u
  have dm := Lp.memLp D
  have tm : AEStronglyMeasurable (tagMode (N:=N) t k) μ :=
    (tagMode_continuous _ _).aestronglyMeasurable
  have u0 := um.aestronglyMeasurable
  have d0 := dm.aestronglyMeasurable
  have mX : AEStronglyMeasurable X μ :=
    ((aestronglyMeasurable_const.mul (u0.star.mul u0)).add (d0.star.mul u0)).add (u0.star.mul d0)
  have mK : Measurable fun q => shortKernel η (z q) := (shortKernel_measurable hη).comp mz
  let cc := ‖I*(S.momentum 0 k e:ℂ)‖
  have int := ((vm.integrable_mul um.norm).const_mul cc).add
    ((vm.integrable_mul dm.norm).const_mul 2)
  have meas : AEStronglyMeasurable
      (fun q => (shortKernel η (z q):ℂ)*tagMode t k q*X q) μ :=
    ((Complex.continuous_ofReal.measurable.comp mK).aestronglyMeasurable.mul tm).mul mX
  have key : Integrable (fun q => (shortKernel η (z q):ℂ)*tagMode t k q*X q) μ := by
    refine int.mono' meas ?_
    filter_upwards [nz] with q hq
    have hb := shortKernel_bounds hN hη hq
    have hK : ‖(shortKernel η (z q):ℂ)‖ ≤ ‖z q‖⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    have b₁ := norm_add_le (I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)) (conj (D q)*u q)
    have b₂ := norm_add_le (I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q) + conj (D q)*u q)
      (conj (u q)*D q)
    have hX : ‖X q‖ ≤ cc*(‖u q‖*‖u q‖)+‖D q‖*‖u q‖+‖u q‖*‖D q‖ := by
      simpa only [X, norm_mul, norm_conj, cc] using b₂.trans (add_le_add b₁ le_rfl)
    have hm : ‖tagMode t k q‖ = 1 := by rw [tagMode, norm_mFourier_apply]
    rw [norm_mul, norm_mul, hm, mul_one]
    have hr : cc * (‖z q‖⁻¹ * ‖u q‖ * ‖u q‖) + 2 * (‖z q‖⁻¹ * ‖u q‖ * ‖D q‖) =
        ‖z q‖⁻¹*(cc*(‖u q‖*‖u q‖)+‖D q‖*‖u q‖+‖u q‖*‖D q‖) := by ring
    refine le_trans ?_ (le_of_eq hr.symm)
    exact mul_le_mul hK hX (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
  exact key.congr (ae_of_all _ fun q => by beta_reduce; rw [← val q])

/-- The force integrand of the periodized short defect about a fixed cell point is
integrable. -/
private theorem body_short_integrable_P (S : Lattice) (b : Fin 3 → ℝ) {R : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear R η) (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b)
    (i t : Fin N) (y : Cell) (e : Fin 3) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) :
    Integrable (fun q => (periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z
      (EuclideanSpace.single e 1)) ((q i).1 - y):ℂ)*tagMode t k q*(conj (u q)*u q))
      (fermionConfigMeasure S N) := by
  have hN : NewtonEnclosedMassLaw := newtonEnclosedMassLaw
  let μ := fermionConfigMeasure S N
  let δ (q : SectorConfig N) := (q i).1 - y
  let z q := hardyChartPosition S b (δ q)
  have mp := (measurePreserving_hardyChartPosition S b).measurable
  have mδ : Measurable δ := by dsimp only [δ]; fun_prop
  have mz : Measurable z := mp.comp mδ
  have nz : ∀ᵐ q ∂μ, z q ≠ 0 :=
    (ae_ne_zero_of_qmp (body_qmp S i y)).mono fun q hq => chart_ne_zero S b hq
  have val (q) : periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z
      (EuclideanSpace.single e 1)) (δ q) =
      fderiv ℝ (shortKernel η) (z q) (EuclideanSpace.single e 1) :=
    (short_chart_values S b hN hη inside (δ q) (EuclideanSpace.single e 1)).2
  have vm := body_potential_column S i y u hu mp.norm.inv (chart_inverse_distance S b)
  change MemLp (fun q => ‖z q‖⁻¹*‖u q‖) 2 μ at vm
  have u0 := (Lp.memLp u).aestronglyMeasurable
  have tm : AEStronglyMeasurable (tagMode (N:=N) t k) μ :=
    (tagMode_continuous _ _).aestronglyMeasurable
  have mF : Measurable fun q => fderiv ℝ (shortKernel η) (z q) (EuclideanSpace.single e 1) :=
    (measurable_fderiv_apply_const ℝ (shortKernel η) _).comp mz
  have meas : AEStronglyMeasurable (fun q => (fderiv ℝ (shortKernel η) (z q)
      (EuclideanSpace.single e 1):ℂ)*tagMode t k q*(conj (u q)*u q)) μ :=
    ((Complex.continuous_ofReal.measurable.comp mF).aestronglyMeasurable.mul tm).mul
      (u0.star.mul u0)
  have key : Integrable (fun q => (fderiv ℝ (shortKernel η) (z q)
      (EuclideanSpace.single e 1):ℂ)*tagMode t k q*(conj (u q)*u q)) μ := by
    refine vm.integrable_sq.mono' meas ?_
    filter_upwards [nz] with q hq
    have g : ‖fderiv ℝ (shortKernel η) (z q)‖ ≤ 1/‖z q‖^2 := by
      simpa only [gradient, LinearIsometryEquiv.norm_map] using short_gradient_le hN hη hq
    have hP : ‖(fderiv ℝ (shortKernel η) (z q) (EuclideanSpace.single e 1):ℂ)‖ ≤
        (‖z q‖^2)⁻¹ := by
      rw [Complex.norm_real]
      calc _ ≤ ‖fderiv ℝ (shortKernel η) (z q)‖ * ‖(EuclideanSpace.single e (1:ℝ) : Phys)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1/‖z q‖^2 * 1 := by
            gcongr
            simp
        _ = _ := by rw [mul_one, one_div]
    have hm : ‖tagMode t k q‖ = 1 := by rw [tagMode, norm_mFourier_apply]
    rw [norm_mul, norm_mul, hm, mul_one, norm_mul, norm_conj]
    calc _ ≤ (‖z q‖^2)⁻¹*(‖u q‖*‖u q‖) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = (‖z q‖⁻¹*‖u q‖)^2 := by rw [mul_pow, inv_pow]; ring
  exact key.congr (ae_of_all _ fun q => by beta_reduce; rw [← val q])

/-- **One-body short Ward term** (one-body twin of `short_pair_term`): integrability of both
sides and the weak first variation of the periodized short defect about a fixed cell point. -/
private theorem body_short_term (S : Lattice) (b : Fin 3 → ℝ) {R : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear R η) (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b)
    (i t : Fin N) (y : Cell) (e : Fin 3) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) :
    let δ (q : SectorConfig N) := (q i).1 - y
    let D := WardPilot.first S u t e
    let G := greenPeriodize S (shortKernel η)
    let P := periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1))
    Integrable (fun q => (G (δ q):ℂ)*tagMode t k q*(I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+
        conj (D q)*u q+conj (u q)*D q)) (fermionConfigMeasure S N) ∧
    Integrable (fun q => (P (δ q):ℂ)*tagMode t k q*(conj (u q)*u q)) (fermionConfigMeasure S N) ∧
    (∫ q, (G (δ q):ℂ)*tagMode t k q*(I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)+
        conj (D q)*u q+conj (u q)*D q) ∂fermionConfigMeasure S N) = -(bodySign i t:ℂ)*
      (∫ q, (P (δ q):ℂ)*tagMode t k q*(conj (u q)*u q) ∂fermionConfigMeasure S N) := by
  intro δ D G P
  have hN : NewtonEnclosedMassLaw := newtonEnclosedMassLaw
  have gv : (fun q => G (δ q)) =ᵐ[fermionConfigMeasure S N]
      fun q => periodizedSmear S (shortKernel η) (δ q) :=
    (body_qmp S i y).ae_eq_comp (short_periodizations_ae S b hN hη inside)
  have iV := body_short_integrable_V S b hη inside i t y e k u hu
  refine ⟨iV.congr (gv.mono fun q hq => by simp only [δ, D] at hq ⊢; rw [hq]),
    body_short_integrable_P S b hη inside i t y e k u hu, ?_⟩
  have w := body_short_ward S b hη inside i t y e k u hu
  rw [← w]
  exact integral_congr_ae (gv.mono fun q hq => by simp only [hq]; rfl)

end ShortBody

/-! ## Combining the regular and the short part of one term -/

section Combine

variable {N : ℕ}

/-- One Coulomb term `G(δ)` that splits off the pole into a continuous part `W` with a weak
derivative identity and a short part `K` with its own: the Ward identity of `G(δ)` with the
derivative `Gd = Wd + Kd`, and the integrability of both sides. -/
private theorem term_combine {S : Lattice} {Gr Gd W Wd K Kd : Cell → ℝ}
    (hsplit : ∀ θ, θ ≠ 0 → Gr θ = W θ + K θ) (hdsplit : ∀ θ, θ ≠ 0 → Gd θ = Wd θ + Kd θ)
    (hWc : Continuous W) (hWdc : Continuous Wd)
    {δ : SectorConfig N → Cell} (mδ : Measurable δ)
    (hδ : ∀ᵐ q ∂fermionConfigMeasure S N, δ q ≠ 0)
    (σ : ℝ) (t : Fin N) (e : Fin 3) (k : Fin 3 → ℤ) (u : SpaceSpinL2 S N)
    (hW : (∫ q, (W (δ q):ℂ) * tagMode t k q * (I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) +
        conj (WardPilot.first S u t e q)*u q + conj (u q)*WardPilot.first S u t e q)
        ∂fermionConfigMeasure S N) =
      -(∫ q, ((σ * Wd (δ q):ℝ):ℂ) * tagMode t k q * (conj (u q)*u q) ∂fermionConfigMeasure S N))
    (hK : Integrable (fun q => (K (δ q):ℂ) * tagMode t k q *
        (I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) +
        conj (WardPilot.first S u t e q)*u q + conj (u q)*WardPilot.first S u t e q))
        (fermionConfigMeasure S N) ∧
      Integrable (fun q => (Kd (δ q):ℂ) * tagMode t k q * (conj (u q)*u q))
        (fermionConfigMeasure S N) ∧
      (∫ q, (K (δ q):ℂ) * tagMode t k q * (I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) +
        conj (WardPilot.first S u t e q)*u q + conj (u q)*WardPilot.first S u t e q)
        ∂fermionConfigMeasure S N) =
        -(σ:ℂ) * ∫ q, (Kd (δ q):ℂ) * tagMode t k q * (conj (u q)*u q) ∂fermionConfigMeasure S N) :
    Integrable (fun q => (Gr (δ q):ℂ) * tagMode t k q *
        (I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) +
        conj (WardPilot.first S u t e q)*u q + conj (u q)*WardPilot.first S u t e q))
        (fermionConfigMeasure S N) ∧
      Integrable (fun q => (Gd (δ q):ℂ) * tagMode t k q * (conj (u q)*u q))
        (fermionConfigMeasure S N) ∧
      (∫ q, (Gr (δ q):ℂ) * tagMode t k q * (I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) +
        conj (WardPilot.first S u t e q)*u q + conj (u q)*WardPilot.first S u t e q)
        ∂fermionConfigMeasure S N) =
        -(σ:ℂ) * ∫ q, (Gd (δ q):ℂ) * tagMode t k q * (conj (u q)*u q) ∂fermionConfigMeasure S N := by
  obtain ⟨iK, iKd, eK⟩ := hK
  let μ := fermionConfigMeasure S N
  let D := WardPilot.first S u t e
  let X : SectorConfig N → ℂ := fun q => I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) +
    conj (D q)*u q + conj (u q)*D q
  let Bu : SectorConfig N → ℂ := fun q => conj (u q)*u q
  have um := Lp.memLp u
  have dm := Lp.memLp D
  have iB : Integrable Bu μ := um.star.integrable_mul um
  have iX : Integrable X μ :=
    ((iB.const_mul (I * (S.momentum 0 k e : ℂ))).add (dm.star.integrable_mul um)).add
      (um.star.integrable_mul dm)
  have tmc := tagMode_continuous (N := N) t k
  let Wm : C(Cell,ℝ) := ⟨W, hWc⟩
  let Wdm : C(Cell,ℝ) := ⟨Wd, hWdc⟩
  have bnd (f : C(Cell,ℝ)) (q : SectorConfig N) : ‖(f (δ q):ℂ) * tagMode t k q‖ ≤ ‖f‖ := by
    rw [norm_mul, Complex.norm_real, tagMode, norm_mFourier_apply, mul_one]
    exact f.norm_coe_le_norm _
  have meas (f : C(Cell,ℝ)) : AEStronglyMeasurable (fun q => (f (δ q):ℂ) * tagMode t k q) μ :=
    ((Complex.continuous_ofReal.comp f.continuous).measurable.comp mδ).aestronglyMeasurable.mul
      tmc.aestronglyMeasurable
  have iW : Integrable (fun q => (W (δ q):ℂ) * tagMode t k q * X q) μ :=
    iX.bdd_mul (meas Wm) (ae_of_all _ (bnd Wm))
  have iWd : Integrable (fun q => (Wd (δ q):ℂ) * tagMode t k q * Bu q) μ :=
    iB.bdd_mul (meas Wdm) (ae_of_all _ (bnd Wdm))
  have aeG : (fun q => (Gr (δ q):ℂ) * tagMode t k q * X q) =ᵐ[μ]
      fun q => (W (δ q):ℂ) * tagMode t k q * X q + (K (δ q):ℂ) * tagMode t k q * X q := by
    filter_upwards [hδ] with q hq
    rw [hsplit _ hq]
    push_cast
    ring
  have aeD : (fun q => (Gd (δ q):ℂ) * tagMode t k q * Bu q) =ᵐ[μ]
      fun q => (Wd (δ q):ℂ) * tagMode t k q * Bu q + (Kd (δ q):ℂ) * tagMode t k q * Bu q := by
    filter_upwards [hδ] with q hq
    rw [hdsplit _ hq]
    push_cast
    ring
  have iKX : Integrable (fun q => (K (δ q):ℂ) * tagMode t k q * X q) μ := iK
  have iKdB : Integrable (fun q => (Kd (δ q):ℂ) * tagMode t k q * Bu q) μ := iKd
  have hσ : ∫ q, ((σ * Wd (δ q):ℝ):ℂ) * tagMode t k q * Bu q ∂μ =
      (σ:ℂ) * ∫ q, (Wd (δ q):ℂ) * tagMode t k q * Bu q ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    push_cast
    ring
  have hW' : ∫ q, (W (δ q):ℂ) * tagMode t k q * X q ∂μ =
      -((σ:ℂ) * ∫ q, (Wd (δ q):ℂ) * tagMode t k q * Bu q ∂μ) := by
    rw [← hσ]
    exact hW
  have eK' : ∫ q, (K (δ q):ℂ) * tagMode t k q * X q ∂μ =
      -(σ:ℂ) * ∫ q, (Kd (δ q):ℂ) * tagMode t k q * Bu q ∂μ := eK
  have final : ∫ q, (Gr (δ q):ℂ) * tagMode t k q * X q ∂μ =
      -(σ:ℂ) * ∫ q, (Gd (δ q):ℂ) * tagMode t k q * Bu q ∂μ := by
    rw [integral_congr_ae aeG, integral_congr_ae aeD, integral_add iW iKX,
      integral_add iWd iKdB, hW', eK']
    ring
  exact ⟨(iW.add iKX).congr aeG.symm, (iWd.add iKdB).congr aeD.symm, final⟩

end Combine

/-! ## The Green split of the canonical representative -/

section Split

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The derivative of the canonical representative in the tag displacement, direction `e`. -/
private def repGrad (E : GroundCell M l hl) (e : Fin 3) (θ : Cell) : ℝ :=
  fderiv ℝ (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0
    (EuclideanSpace.single e 1)

/-- The regular part of the split of `E.greenRep` with the double smear of `η`. -/
private def regPart (E : GroundCell M l hl) (η : NeutralSmear) (θ : Cell) : ℝ :=
  smearPotential (Λ.supercell l hl) E.cell.green (greenDoubleSmear η.profile) θ -
    pointShortMass (greenDoubleSmear η.profile) / (Λ.supercell l hl).vol

private theorem regPart_smooth (E : GroundCell M l hl) {R : ℝ} {η : NeutralSmear}
    (hη : GreenSmear R η.profile) : IsSmoothCell (regPart E η) := by
  have h : smearPotential (Λ.supercell l hl) E.cell.green (greenDoubleSmear η.profile) =
      symmetricSmearPair (Λ.supercell l hl) E.cell.green η :=
    funext fun q => (symmetricSmearPair_eq_greenPhysicalConvolution _ E.cell.green_eq η hη q).symm
  have hs := smooth_double_pair (Λ.supercell l hl) E.cell.green_eq η hη
  unfold regPart
  rw [h]
  exact hs.sub contDiff_const

/-- Off the pole, `E.greenRep` is the regular part plus the periodized short defect. -/
private theorem greenRep_split (E : GroundCell M l hl) {R : ℝ} {η : NeutralSmear}
    (hη : GreenSmear R η.profile) {θ : Cell} (hθ : θ ≠ 0) :
    E.greenRep θ = regPart E η θ +
      greenPeriodize (Λ.supercell l hl) (shortKernel η.profile) θ := by
  have h := E.green_smear (greenDoubleSmear_data hη) hθ
  rw [← ThermalCrystals.Ground.pointShort_eq_smearKernel, ← shortKernel_eq_pointShort] at h
  unfold regPart
  linarith

/-- Off the pole, the derivative of `E.greenRep` in the tag displacement is the derivative of the
regular part plus the periodized derivative of the short defect. -/
private theorem repGrad_split (E : GroundCell M l hl) {R : ℝ} {η : NeutralSmear}
    (hη : GreenSmear R η.profile) (e : Fin 3) {θ : Cell} (hθ : θ ≠ 0) :
    repGrad E e θ = (periodicProfile (Λ.supercell l hl) (regPart_smooth E hη)).d e θ +
      periodizedSmear (Λ.supercell l hl)
        (fun z => fderiv ℝ (shortKernel η.profile) z (EuclideanSpace.single e 1)) θ := by
  set S := Λ.supercell l hl
  set v : Phys := EuclideanSpace.single e 1
  set K := shortKernel η.profile
  set P := periodicProfile S (regPart_smooth E hη)
  have hN : NewtonEnclosedMassLaw := newtonEnclosedMassLaw
  let ℓ : ℝ → Cell := fun r => θ + greenProjection S (r • v)
  have hline : HasDerivAt (fun r : ℝ => r • v) v 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  have h0 : (0:Phys) = (fun r : ℝ => r • v) 0 := (zero_smul ℝ v).symm
  have h1 : HasDerivAt (fun r => E.greenRep (ℓ r)) (repGrad E e θ) 0 :=
    (E.greenRep_translate_differentiableAt hθ).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hline h0
  have hz : toCell (toCoord S ((0:ℝ) • v)) = 0 := by
    rw [zero_smul]; change toCell (S.A⁻¹.mulVec 0) = 0; rw [Matrix.mulVec_zero]; rfl
  have h2 : HasDerivAt (fun r => regPart E η (ℓ r)) (P.d e θ) 0 := by
    have h := P.deriv e θ 0
    rw [hz, zero_add] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    show regPart E η (θ + greenProjection S (r • v)) =
      regPart E η (toCell (toCoord S (r • v)) + θ)
    rw [add_comm]
    rfl
  have hK0 : ∀ w : Phys, 2 * R ≤ ‖w‖ → K w = 0 := fun w hw => shortKernel_zero_outside hN hη hw
  have hKd : ∀ w : Phys, w ≠ 0 → DifferentiableAt ℝ K w := by
    intro w hw
    have hs := shortKernel_smeared_smooth hη
    have hn : DifferentiableAt ℝ (fun x : Phys => ‖x‖⁻¹) w :=
      ((contDiffAt_norm ℝ hw (n := 1)).differentiableAt one_ne_zero).inv (norm_ne_zero_iff.mpr hw)
    exact hn.sub (hs.differentiable (by simp) w)
  have h3 : HasDerivAt (fun r => greenPeriodize S K (ℓ r))
      (greenPeriodize S (fun w => fderiv ℝ K w v) θ) 0 := by
    have h := (greenPeriodize_translate_differentiable S hK0 hKd hθ).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
      hline h0
    rwa [greenPeriodize_translate_fderiv S hK0 hKd hθ v] at h
  have hℓ0 : ℓ 0 = θ := by
    show θ + toCell (toCoord S ((0:ℝ) • v)) = θ
    rw [hz, add_zero]
  have hne : ∀ᶠ r in 𝓝 (0:ℝ), ℓ r ≠ 0 := by
    have hc : Continuous ℓ := continuous_const.add
      ((greenProjection_openQuotient S).continuous.comp (continuous_id.smul continuous_const))
    exact hc.continuousAt.eventually_ne (by rwa [hℓ0])
  have h4 : HasDerivAt (fun r => E.greenRep (ℓ r))
      (P.d e θ + greenPeriodize S (fun w => fderiv ℝ K w v) θ) 0 :=
    (h2.add h3).congr_of_eventuallyEq (hne.mono fun r hr => greenRep_split E hη hr)
  rw [h1.unique h4, greenPeriodize_eq_periodizedSmear]

end Split

/-! ## The terms of the Coulomb energy -/

section Terms

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- A smear whose short defect lives in a chart of the supercell. -/
private theorem smear_chart (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) :
    ∃ R : ℝ, ∃ η : NeutralSmear, GreenSmear R η.profile ∧ ∃ b : Fin 3 → ℝ,
      closedBall (0:Phys) (2*R) ⊆ hardyChartRegion (Λ.supercell l hl) b := by
  obtain ⟨ρ₀, hρ₀, hb⟩ := supercell_chart_radius Λ
  obtain ⟨η, hη⟩ := small_green_smear (show 0 < ρ₀/4 by positivity)
  obtain ⟨b, hb'⟩ := hb l hl 0
  exact ⟨ρ₀/4, η, hη, b, (closedBall_subset_ball (by linarith)).trans hb'⟩

/-- The conducting-Ewald Coulomb energy, written out. -/
private theorem coulomb_eq (G : Cell → ℝ) (x : SectorConfig (M.q * l ^ 3)) :
    letI := M.fintypeSite
    coulomb M l hl G x = (∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1)) -
      ∑ i, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * G ((x i).1 - nucleusCell M l hl j s) :=
  rfl

/-- One electron pair term of the Coulomb energy on a level. -/
private theorem pair_term (E : GroundCell M l hl) {R : ℝ} {η : NeutralSmear}
    (hη : GreenSmear R η.profile) {b : Fin 3 → ℝ}
    (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (p c t : Fin (M.q * l ^ 3)) (ne : c ≠ p) (e : Fin 3) (k : Fin 3 → ℤ) (n : ℕ) :
    let S := Λ.supercell l hl
    let u := E.cell.ψ n
    let D := WardPilot.first S u t e
    Integrable (fun q => (E.greenRep ((q p).1 - (q c).1):ℂ) * tagMode t k q *
        (I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) + conj (D q)*u q + conj (u q)*D q))
        (fermionConfigMeasure S _) ∧
      Integrable (fun q => (repGrad E e ((q p).1 - (q c).1):ℂ) * tagMode t k q *
        (conj (u q)*u q)) (fermionConfigMeasure S _) ∧
      (∫ q, (E.greenRep ((q p).1 - (q c).1):ℂ) * tagMode t k q *
        (I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) + conj (D q)*u q + conj (u q)*D q)
        ∂fermionConfigMeasure S _) =
        -(pairSign p c t:ℂ) * ∫ q, (repGrad E e ((q p).1 - (q c).1):ℂ) * tagMode t k q *
          (conj (u q)*u q) ∂fermionConfigMeasure S _ := by
  intro S u D
  have hu := E.cell.graph n
  let P := periodicProfile S (regPart_smooth E hη)
  exact term_combine (W := ⇑P.val) (Wd := ⇑(P.d e)) (fun θ hθ => greenRep_split E hη hθ)
    (fun θ hθ => repGrad_split E hη e hθ) P.val.continuous (P.d e).continuous (by fun_prop)
    (ae_ne_zero_of_qmp (pair_qmp S p c ne)) _ t e k u (pair_profile_ward S p c t ne e k P u hu)
    (short_pair_term S b newtonEnclosedMassLaw hη inside p c t ne e k u hu)

/-- One electron–nucleus term of the Coulomb energy on a level. -/
private theorem body_term (E : GroundCell M l hl) {R : ℝ} {η : NeutralSmear}
    (hη : GreenSmear R η.profile) {b : Fin 3 → ℝ}
    (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (i t : Fin (M.q * l ^ 3)) (y : Cell) (e : Fin 3) (k : Fin 3 → ℤ) (n : ℕ) :
    let S := Λ.supercell l hl
    let u := E.cell.ψ n
    let D := WardPilot.first S u t e
    Integrable (fun q => (E.greenRep ((q i).1 - y):ℂ) * tagMode t k q *
        (I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) + conj (D q)*u q + conj (u q)*D q))
        (fermionConfigMeasure S _) ∧
      Integrable (fun q => (repGrad E e ((q i).1 - y):ℂ) * tagMode t k q *
        (conj (u q)*u q)) (fermionConfigMeasure S _) ∧
      (∫ q, (E.greenRep ((q i).1 - y):ℂ) * tagMode t k q *
        (I * (S.momentum 0 k e : ℂ) * (conj (u q)*u q) + conj (D q)*u q + conj (u q)*D q)
        ∂fermionConfigMeasure S _) =
        -(bodySign i t:ℂ) * ∫ q, (repGrad E e ((q i).1 - y):ℂ) * tagMode t k q *
          (conj (u q)*u q) ∂fermionConfigMeasure S _ := by
  intro S u D
  have hu := E.cell.graph n
  let P := periodicProfile S (regPart_smooth E hη)
  exact term_combine (W := ⇑P.val) (Wd := ⇑(P.d e)) (fun θ hθ => greenRep_split E hη hθ)
    (fun θ hθ => repGrad_split E hη e hθ) P.val.continuous (P.d e).continuous (by fun_prop)
    (ae_ne_zero_of_qmp (body_qmp S i y)) _ t e k u (body_profile_ward S i t y e k P u hu)
    (body_short_term S b hη inside i t y e k u hu)

end Terms

/-! ## Reading the tag force -/

section Signs

/-- Only the pairs ending at the tag move with it, with the sign of the second endpoint. -/
private theorem pair_sum_tag {N n : ℕ} (hN : N = n + 1) (t : Fin N) (ht : t = tagSlot hN)
    (X : Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j ∈ Finset.Iio i, pairSign i j t * X i j =
      -∑ k : Fin n, X (Fin.cast hN.symm k.succ) t := by
  subst hN ht
  simp only [tagSlot, Fin.cast_eq_self]
  rw [Fin.sum_univ_succ]
  have h0 : Finset.Iio (0 : Fin (n+1)) = ∅ := by
    ext j
    simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
    exact Fin.zero_le j
  rw [h0, Finset.sum_empty, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (0 : Fin (n+1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
  simp only [pairSign, hk, ite_false]
  rw [Finset.sum_eq_single (0 : Fin (n+1))]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_Iio.mpr (Fin.succ_pos k)) h

/-- Only the tag moves its own one-body terms. -/
private theorem body_sum_tag {N : ℕ} (t : Fin N) (Y : Fin N → ℝ) :
    ∑ i : Fin N, bodySign i t * Y i = Y t := by
  simp [bodySign]

end Signs

/-! ## Coincidences -/

section Coincidence

variable {Λ : Lattice}

/-- Off a null set of configurations, no spectator and no nucleus sits at the tag. -/
private theorem ae_off_coincidence (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    ∀ᵐ c ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3),
      (∀ j : Fin (spectators M l), (c (Fin.cast (particles_succ M hl).symm j.succ)).1 ≠
        (c (tagSlot (particles_succ M hl))).1) ∧
      ∀ J s, nucleusCell M l hl J s ≠ (c (tagSlot (particles_succ M hl))).1 := by
  let _ := M.fintypeSite
  set S := Λ.supercell l hl
  set hN := particles_succ M hl
  set t := tagSlot hN
  have h1 : ∀ᵐ c ∂fermionConfigMeasure S (M.q * l ^ 3), ∀ j : Fin (spectators M l),
      (c (Fin.cast hN.symm j.succ)).1 - (c t).1 ≠ 0 := by
    rw [ae_all_iff]; intro j
    have hne : t ≠ Fin.cast hN.symm j.succ := fun h =>
      Fin.succ_ne_zero j ((Fin.cast_injective hN.symm) h).symm
    exact ae_ne_zero_of_qmp (pair_qmp S _ t hne)
  have h2 : ∀ᵐ c ∂fermionConfigMeasure S (M.q * l ^ 3), ∀ J s,
      (c t).1 - nucleusCell M l hl J s ≠ 0 := by
    rw [ae_all_iff]; intro J; rw [ae_all_iff]; intro s
    exact ae_ne_zero_of_qmp (body_qmp S t _)
  filter_upwards [h1, h2] with c a b
  exact ⟨fun j => sub_ne_zero.mp (a j), fun J s => (sub_ne_zero.mp (b J s)).symm⟩

end Coincidence

/-! ## The singular product rule on one level -/

section Level

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The singular product rule on one level.** On every level `u = ψₙ` of the ground
eigensystem, at the tagged slot `t` and every mode `k`, the weak Ward integrand of the full
conducting-Ewald Coulomb energy (with the actual Green function of the eigensystem) is minus the
expectation of the tag force `F(c) = ∂ₑU` read on the configuration, which is integrable
against `e_k(x_t) |u|²`. -/
theorem GroundCell.momentumBalance_level_product (E : GroundCell M l hl) (n : ℕ) (e : Fin 3)
    (k : Fin 3 → ℤ) :
    let S := Λ.supercell l hl
    let hN := particles_succ M hl
    let t := tagSlot hN
    let u := E.cell.ψ n
    let D := WardPilot.first S u t e
    let F := fun c : SectorConfig (M.q * l ^ 3) =>
      E.tagForce (c t).1 (fun j => c (Fin.cast hN.symm j.succ)) (EuclideanSpace.single e 1)
    Integrable (fun c => (F c : ℂ) * tagMode t k c * (conj (u c) * u c))
        (fermionConfigMeasure S (M.q * l ^ 3)) ∧
      (∫ c, (coulomb M l hl E.cell.green c : ℂ) * tagMode t k c *
          (I * (S.momentum 0 k e : ℂ) * (conj (u c) * u c) + conj (D c) * u c + conj (u c) * D c)
          ∂fermionConfigMeasure S (M.q * l ^ 3)) =
        -∫ c, (F c : ℂ) * tagMode t k c * (conj (u c) * u c)
          ∂fermionConfigMeasure S (M.q * l ^ 3) := by
  intro S hN t u D F
  let _ := M.fintypeSite
  obtain ⟨R, η, hη, b, inside⟩ := smear_chart Λ l hl
  set μ := fermionConfigMeasure S (M.q * l ^ 3) with hμ
  let X : SectorConfig (M.q * l ^ 3) → ℂ := fun c =>
    I * (S.momentum 0 k e : ℂ) * (conj (u c) * u c) + conj (D c) * u c + conj (u c) * D c
  let Bu : SectorConfig (M.q * l ^ 3) → ℂ := fun c => conj (u c) * u c
  let gp : Fin (M.q * l ^ 3) → Fin (M.q * l ^ 3) → SectorConfig (M.q * l ^ 3) → ℂ :=
    fun i j c => (E.greenRep ((c i).1 - (c j).1) : ℂ) * tagMode t k c * X c
  let gn : Fin (M.q * l ^ 3) → (Fin 3 → Fin l) → M.Site → SectorConfig (M.q * l ^ 3) → ℂ :=
    fun i J s c => (M.charge s : ℂ) *
      ((E.greenRep ((c i).1 - nucleusCell M l hl J s) : ℂ) * tagMode t k c * X c)
  let fp : Fin (M.q * l ^ 3) → Fin (M.q * l ^ 3) → SectorConfig (M.q * l ^ 3) → ℂ :=
    fun i j c => (pairSign i j t : ℂ) *
      ((repGrad E e ((c i).1 - (c j).1) : ℂ) * tagMode t k c * Bu c)
  let fn : Fin (M.q * l ^ 3) → (Fin 3 → Fin l) → M.Site → SectorConfig (M.q * l ^ 3) → ℂ :=
    fun i J s c => (M.charge s : ℂ) * ((bodySign i t : ℂ) *
      ((repGrad E e ((c i).1 - nucleusCell M l hl J s) : ℂ) * tagMode t k c * Bu c))
  have PT (i j : Fin (M.q * l ^ 3)) (hj : j ∈ Finset.Iio i) :=
    pair_term E hη inside i j t (Finset.mem_Iio.mp hj).ne e k n
  have NT (i : Fin (M.q * l ^ 3)) (J : Fin 3 → Fin l) (s : M.Site) :=
    body_term E hη inside i t (nucleusCell M l hl J s) e k n
  -- the Green function of the eigensystem is its canonical representative on every term
  have hrep : ∀ᵐ c ∂μ, coulomb M l hl E.cell.green c = coulomb M l hl E.greenRep c := by
    have hp : ∀ᵐ c ∂μ, ∀ i j : Fin (M.q * l ^ 3), j < i →
        E.cell.green ((c i).1 - (c j).1) = E.greenRep ((c i).1 - (c j).1) := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      by_cases hji : j < i
      · filter_upwards [(pair_qmp S i j hji.ne).ae_eq_comp E.greenRep_ae_eq] with c hc
        exact fun _ => hc.symm
      · exact Eventually.of_forall fun c h => absurd h hji
    have hn : ∀ᵐ c ∂μ, ∀ (i : Fin (M.q * l ^ 3)) (J : Fin 3 → Fin l) (s : M.Site),
        E.cell.green ((c i).1 - nucleusCell M l hl J s) =
          E.greenRep ((c i).1 - nucleusCell M l hl J s) := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro J; rw [ae_all_iff]; intro s
      filter_upwards [(body_qmp S i (nucleusCell M l hl J s)).ae_eq_comp E.greenRep_ae_eq]
        with c hc
      exact hc.symm
    filter_upwards [hp, hn] with c hc hc'
    rw [coulomb_eq, coulomb_eq]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        hc i j (Finset.mem_Iio.mp hj)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ =>
        Finset.sum_congr rfl fun s _ => by rw [hc' i J s]
  -- expansion of the Ward side
  have hexp : ∀ᵐ c ∂μ, (coulomb M l hl E.cell.green c : ℂ) * tagMode t k c * X c =
      (∑ i, ∑ j ∈ Finset.Iio i, gp i j c) - ∑ i, ∑ J, ∑ s, gn i J s c := by
    filter_upwards [hrep] with c hc
    rw [hc, coulomb_eq]
    simp only [gp, gn]
    push_cast
    simp only [Finset.sum_mul, sub_mul, mul_assoc]
  have igp (i : Fin (M.q * l ^ 3)) (j : Fin (M.q * l ^ 3)) (hj : j ∈ Finset.Iio i) :
      Integrable (gp i j) μ := (PT i j hj).1
  have ign (i J s) : Integrable (gn i J s) μ := (NT i J s).1.const_mul _
  have ifp (i : Fin (M.q * l ^ 3)) (j : Fin (M.q * l ^ 3)) (hj : j ∈ Finset.Iio i) :
      Integrable (fp i j) μ := (PT i j hj).2.1.const_mul _
  have ifn (i J s) : Integrable (fn i J s) μ := ((NT i J s).2.1.const_mul _).const_mul _
  have ip : Integrable (fun c => ∑ i, ∑ j ∈ Finset.Iio i, gp i j c) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => igp i j hj
  have inn : Integrable (fun c => ∑ i, ∑ J, ∑ s, gn i J s c) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun J _ =>
      integrable_finsetSum _ fun s _ => ign i J s
  have ipf : Integrable (fun c => ∑ i, ∑ j ∈ Finset.Iio i, fp i j c) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => ifp i j hj
  have inf : Integrable (fun c => ∑ i, ∑ J, ∑ s, fn i J s c) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun J _ =>
      integrable_finsetSum _ fun s _ => ifn i J s
  -- the force as a derivative sum, off coincidences
  have hforce : ∀ᵐ c ∂μ, (F c : ℂ) * tagMode t k c * Bu c =
      (∑ i, ∑ j ∈ Finset.Iio i, fp i j c) - ∑ i, ∑ J, ∑ s, fn i J s c := by
    filter_upwards [ae_off_coincidence M l hl] with c hc
    have hq : ∀ j : Fin (spectators M l),
        ((fun j => c (Fin.cast hN.symm j.succ)) j).1 ≠ (c t).1 := hc.1
    have hnu : ∀ J s, nucleusCell M l hl J s ≠ (c t).1 := hc.2
    have hF : F c = -(∑ j : Fin (spectators M l),
        repGrad E e ((c (Fin.cast hN.symm j.succ)).1 - (c t).1)) -
        ∑ J : Fin 3 → Fin l, ∑ s : M.Site,
          M.charge s * repGrad E e ((c t).1 - nucleusCell M l hl J s) := by
      simp only [F]
      rw [E.tagForce_eq hq hnu]
      simp only [sub_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        smul_eq_mul]
      rfl
    have hpair := pair_sum_tag hN t rfl (fun i j => repGrad E e ((c i).1 - (c j).1))
    have hbody := body_sum_tag t (fun i => ∑ J : Fin 3 → Fin l, ∑ s : M.Site,
      M.charge s * repGrad E e ((c i).1 - nucleusCell M l hl J s))
    have hΦ : F c = (∑ i, ∑ j ∈ Finset.Iio i, pairSign i j t * repGrad E e ((c i).1 - (c j).1)) -
        ∑ i, ∑ J : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
          (bodySign i t * repGrad E e ((c i).1 - nucleusCell M l hl J s)) := by
      rw [hF, hpair, ← hbody]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hΦ]
    simp only [fp, fn, Bu]
    push_cast
    simp only [Finset.sum_mul, sub_mul, mul_assoc]
  have iF : Integrable (fun c => (F c : ℂ) * tagMode t k c * Bu c) μ :=
    (ipf.sub inf).congr (hforce.mono fun c hc => hc.symm)
  refine ⟨iF, ?_⟩
  have lhs : ∫ c, (coulomb M l hl E.cell.green c : ℂ) * tagMode t k c * X c ∂μ =
      (∑ i, ∑ j ∈ Finset.Iio i, -((pairSign i j t : ℂ) *
        ∫ c, (repGrad E e ((c i).1 - (c j).1) : ℂ) * tagMode t k c * Bu c ∂μ)) -
      ∑ i, ∑ J, ∑ s, (M.charge s : ℂ) * (-((bodySign i t : ℂ) *
        ∫ c, (repGrad E e ((c i).1 - nucleusCell M l hl J s) : ℂ) * tagMode t k c * Bu c ∂μ)) := by
    rw [integral_congr_ae hexp, integral_sub ip inn, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j hj => igp i j hj, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun J _ => integrable_finsetSum _ fun s _ => ign i J s]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j hj => igp i j hj]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(PT i j hj).2.2, neg_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun J _ => integrable_finsetSum _ fun s _ => ign i J s]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [integral_finsetSum _ fun s _ => ign i J s]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul, (NT i J s).2.2, neg_mul]
  have rhs : ∫ c, (F c : ℂ) * tagMode t k c * Bu c ∂μ =
      (∑ i, ∑ j ∈ Finset.Iio i, (pairSign i j t : ℂ) *
        ∫ c, (repGrad E e ((c i).1 - (c j).1) : ℂ) * tagMode t k c * Bu c ∂μ) -
      ∑ i, ∑ J, ∑ s, (M.charge s : ℂ) * ((bodySign i t : ℂ) *
        ∫ c, (repGrad E e ((c i).1 - nucleusCell M l hl J s) : ℂ) * tagMode t k c * Bu c ∂μ) := by
    rw [integral_congr_ae hforce, integral_sub ipf inf, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j hj => ifp i j hj, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun J _ => integrable_finsetSum _ fun s _ => ifn i J s]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j hj => ifp i j hj]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun J _ => integrable_finsetSum _ fun s _ => ifn i J s]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [integral_finsetSum _ fun s _ => ifn i J s]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul, integral_const_mul]
  change ∫ c, (coulomb M l hl E.cell.green c : ℂ) * tagMode t k c * X c ∂μ =
    -∫ c, (F c : ℂ) * tagMode t k c * Bu c ∂μ
  rw [lhs, rhs]
  simp only [Finset.sum_neg_distrib, mul_neg]
  ring

end Level

end ThermalCrystals.Ground

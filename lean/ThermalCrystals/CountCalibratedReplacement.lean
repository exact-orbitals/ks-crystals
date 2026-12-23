module

public import ThermalCrystals.CountRestrictedTransfer
public import ThermalCrystals.CountCalibratedTrial
public import ThermalCrystals.CountReplacementEnergy

/-! # The trial of a calibrated window

The constants and smeared charges of the trial construction are collected in `CalibratedData`. A
`CalibratedWindow` is one ball and one count, with the cutoff `f = g · 1[n(B_t) ≥ 2]`, the trial
operator summed over the sets of inside labels, its trace on the antisymmetric sector, and the
gain in the electron repulsion from the electrons in the inner ball. Its trial has the normalized
spectrum of the trial operator. Every inside electron is replaced by a smeared charge centred at
its lifted position, with a radius that shrinks near the sphere.

For this trial the profile in the inner ball, the kinetic energy of the new inside orbitals and
the change of the classical Coulomb energy are estimated. The uniform exponential moment of the
local count then follows from the energy, Hardy, self-energy and entropy estimates. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Finset Filter
open scoped ENNReal

namespace ThermalCrystals.Interacting
open RadialCountCutoff Crowding

variable {Λ : Lattice}

/-! ### The dilated smeared charge -/

/-- The square of the orbital of radius `a` centred at `y`, recentred at the origin. -/
def bumpDensity (u : Phys → ℝ) (a : ℝ) (y : Phys) (q : Phys) : ℝ := (bumpRoot u a y (q + y))^2

theorem bumpDensity_eq {u : Phys → ℝ} {a : ℝ} (ha : 0 < a) (y q : Phys) :
    bumpDensity u a y q = (a^3)⁻¹ * (u (a⁻¹ • q))^2 := by
  simp only [bumpDensity, bumpRoot, add_sub_cancel_right, mul_pow]
  rw [Real.sq_sqrt (by positivity)]

/-- The dilated square of a normalized radial function is a smeared charge of radius `a`. -/
theorem bumpDensity_smear {u : Phys → ℝ} (hsm : GreenSmear 1 (fun x => u x ^ 2)) {a : ℝ} (ha : 0 < a)
    (y : Phys) : GreenSmear a (bumpDensity u a y) := by
  rw [show bumpDensity u a y = dilatedProfile (fun x => u x ^ 2) a from funext (bumpDensity_eq ha y)]
  simpa only [mul_one] using hsm.dilate ha

/-! ### Constants and windows -/

/-- The functions and constants of the trial construction, which depend only on the primitive
lattice. -/
structure CalibratedData (W : ℝ) where
  u : Phys → ℝ
  U : ℝ
  C : ℝ
  ζ : ∀ r : ℝ, 0 < r → NeutralSmear
  hu : UnitBump u
  ub : ∀ x, |u x| ≤ U
  hsm : GreenSmear 1 (fun x => u x ^ 2)
  hζ : ∀ r hr, GreenSmear (W*r) (ζ r hr).profile
  hW : 8 ≤ W

/-- The width of the strip on which the cutoff falls to zero. -/
abbrev CountWindow.ℓ {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W) : ℝ :=
  D.r/(32*(1+D.A*D.K)*(1+∫ s, collarProfile s))

/-- The bound of the Gibbs probability of a high count in the outer ball and a low count in the
inner ball. -/
abbrev CountWindow.lowInnerCountBound {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W) : ℝ :=
  Real.exp (-(1/2:ℝ)*D.K^(1+1/4:ℝ))

/-- A window of the trial construction: the cutoff with its derivatives, the lift to `ℝ³`, the
trial states of the charts, their operator summed over the sets of inside labels with trace equal
to the postselected mass, the common profile of the smeared charges in the inner ball, and the
gain in the electron repulsion there. -/
structure CalibratedWindow {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ) where
  D : CountWindow M β W
  L : Cell → Phys
  mL : Measurable L
  left : ∀ q ∈ closedBall D.z (2*((2*W+2)*D.r+3*D.r)), L (greenProjection D.S q) = q
  banks : CountChartTrials D.B L D.z D.t W D.r D.ℓ d.C
  val : ∀ x, D.cutoff x = if 2 ≤ electronCount (torusBall D.S D.z D.t) x then D.productCutoff x else 0
  /-- Continuous first and diagonal second derivatives of the cutoff. -/
  J : SmoothMultiplier.Derivatives D.S D.cutoff
  /-- The cutoff is symmetric under permutations of the electrons. -/
  sym : ∀ x (σ : Equiv.Perm (Fin D.N)), D.cutoff (x ∘ σ) = D.cutoff x
  /-- Where the cutoff is not zero, every list of electrons inside the ball has fewer than `2AK`
  members and at most `r/ℓ`, and its radii are admissible. -/
  lists : ∀ x, D.cutoff x ≠ 0 → ∀ {n : ℕ} (ι : Fin n ↪ Fin D.N),
    (∀ i, (x (ι i)).1 ∈ torusBall D.S D.z D.t) →
    (n:ℝ) < 2*(D.A*D.K) ∧ (n:ℝ) ≤ D.r/D.ℓ ∧
      (fun i => x (ι i)) ∈ directInsideLists D.S L D.z D.t W D.r D.ℓ n
  hp : (D.B.truncatedLaw D.cutoff) univ ≠ 0
  trace : D.B.SectorOperatorTrace
    (∑' I : CrowdedLabels (M.q*D.l^3) 2, (((windowMultiplicity (placementChart I))⁻¹:ℝ):ℂ) •
      (banks (placementChart I) d.hu d.ub).operator D.cutoff D.cutoff_le)
    ((D.B.truncatedLaw D.cutoff) univ).toReal
  shape : ∀ y, ‖y - D.z‖ ≤ 2*D.r → ∀ q,
    (bumpRoot d.u (clippedRadius D.z D.t W D.r y) y q)^2 = (d.ζ D.r D.hr).profile (q - y)
  coreNonneg : ∀ᵐ x ∂D.ν, 0 ≤ innerPairGain D.S D.B.green (d.ζ D.r D.hr) (D.core x) x
  coreGain : ENNReal.ofReal ((D.K^2/(256*D.r))*(D.p - D.lowInnerCountBound)) ≤
    ∫⁻ x, ENNReal.ofReal ((D.cutoff x)^2 * innerPairGain D.S D.B.green (d.ζ D.r D.hr) (D.core x) x) ∂D.ν

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)

/-- The trial operator of the window. -/
def op := ∑' I : CrowdedLabels (M.q*w.D.l^3) 2, (((windowMultiplicity (placementChart I))⁻¹:ℝ):ℂ) •
  (w.banks (placementChart I) d.hu d.ub).operator w.D.cutoff w.D.cutoff_le

theorem mass_pos : 0 < ((w.D.B.truncatedLaw w.D.cutoff) univ).toReal :=
  ENNReal.toReal_pos w.hp ((w.D.B.truncatedLaw_le w.D.cutoff_le univ).trans_lt (measure_lt_top _ _)).ne

theorem p_pos : 0 < w.D.p := by
  have pe : ((w.D.B.truncatedLaw w.D.cutoff) univ).toReal = w.D.p :=
    w.D.B.cutoffMass_eq _ w.D.cutoff.continuous.measurable
  exact pe ▸ w.mass_pos

theorem spectrum_exists : ∃ (ι : Type) (e : HilbertBasis ι ℂ (SpaceSpinL2 w.D.S w.D.N)) (q : ι → ℝ),
    (∀ i, q i ∈ Icc (0:ℝ) 1) ∧ (∑' i, ENNReal.ofReal (q i)) = 1 ∧
    (∀ i, w.op (e i) = ((((w.D.B.truncatedLaw w.D.cutoff) univ).toReal*q i:ℝ):ℂ) • e i) ∧
    ∀ i, 0 < q i → e i ∈ w.D.B.trace.space w.D.S := normalized_chamber_spectrum w.op w.trace.compact w.trace.positive
  (w.D.B.trace.space w.D.S) w.trace.sector w.mass_pos (fun e => w.trace.trace e)

/-- The radius of the smeared charge of electron `i` in the configuration `x`. -/
def clip (x : SectorConfig w.D.N) (i : Fin w.D.N) : ℝ := clippedRadius w.D.z w.D.t W w.D.r (w.L (x i).1)

/-- The bound of the kinetic energy of the new inside orbitals in one coordinate direction. -/
def occupiedBound (j : Fin 3) : ℝ :=
  ((∫ v, (fderiv ℝ d.u v (EuclideanSpace.single j 1))^2)+(Real.pi/2)^2)*
    (5*(max 1 (64*d.U^2)+1)^(2/3:ℝ)*(2:ℝ)^(5/3:ℝ)*(2/w.D.ℓ)^2)

/-- **The trial of the window.** Its spectrum is the normalized spectrum of the trial operator.
Each replaced electron has the smeared charge centred at its lifted position with its radius;
where the radius is not positive, which the cutoff excludes, the unit profile is used. Its kinetic
bound is `½ ∑_j occupiedBound j`. -/
def trial : ReplacementTrial w.D where
  ι := Classical.choose w.spectrum_exists
  e := Classical.choose (Classical.choose_spec w.spectrum_exists)
  q := Classical.choose (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))
  range := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))).1
  mass := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))).2.1
  sector := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))).2.2.2
  profile x i := if 0 < w.clip x i then bumpDensity d.u (w.clip x i) (w.L (x i).1) else fun q => d.u q ^ 2
  radius x i := if 0 < w.clip x i then w.clip x i else 1
  smear x i _ := by
    by_cases h : 0 < w.clip x i
    · simp only [h, ite_true]; exact bumpDensity_smear d.hsm h _
    · simp only [h, ite_false]; exact d.hsm
  bumpKinetic := (1/2) * (∑ j : Fin 3, w.occupiedBound j) * w.D.p

end CalibratedWindow

/-! ### Estimates for the trial -/

/-- Every electron in the inner ball has the same smeared charge profile. -/
theorem calibrated_core_profile {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (x : SectorConfig w.D.N) :
    ∀ i ∈ w.D.core x, w.trial.profile x i = (d.ζ w.D.r w.D.hr).profile := by
  intro i hi
  simp only [CountWindow.core, radialCoreLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨q, hq, hqx⟩ := hi
  have hr := w.D.hr
  have hW : 8 ≤ W := d.hW
  have hq2 : q ∈ closedBall w.D.z (2*((2*W+2)*w.D.r+3*w.D.r)) :=
    closedBall_subset_closedBall (by nlinarith) hq
  have hL : w.L (x i).1 = q := by
    rw [← hqx]; exact w.left q hq2
  have hdist : ‖q - w.D.z‖ ≤ 2*w.D.r := by simpa [dist_eq_norm] using hq
  have hpos : 0 < w.clip x i := by
    simp only [CalibratedWindow.clip, hL, clippedRadius, tagRadius]
    apply lt_min
    · have := w.D.ht2; linarith
    · positivity
  funext q'
  simp only [CalibratedWindow.trial, hpos, ite_true, bumpDensity]
  have := w.shape q hdist (q' + q)
  rw [CalibratedWindow.clip, hL] at *
  simpa [add_sub_cancel_right] using this

/-- **Kinetic energy of the new inside orbitals.** It is at most `Ckin(A) K²/r²`. -/
theorem calibrated_bump_kinetic {W : ℝ} (d : CalibratedData W) :
    ∃ Ckin : ℝ → ℝ, ∀ {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β),
      KineticEstimateAt w.D w.trial (Ckin w.D.A) := by
  let P := ∫ s, collarProfile s
  have hP : 0 ≤ P := integral_nonneg fun s => (collarProfile_range s).1.le
  let c := fun j : Fin 3 => ((∫ v, (fderiv ℝ d.u v (EuclideanSpace.single j 1))^2)+(Real.pi/2)^2)*
    (5*(max 1 (64*d.U^2)+1)^(2/3:ℝ)*(2:ℝ)^(5/3:ℝ))
  have hc : ∀ j, 0 ≤ c j := fun j => by
    have : 0 ≤ ∫ v, (fderiv ℝ d.u v (EuclideanSpace.single j 1))^2 := integral_nonneg fun _ => sq_nonneg _
    positivity
  refine ⟨fun A => (1/2) * (∑ j, c j) * (4096*(1+A)^2*(1+P)^2), ?_⟩
  intro M β w
  unfold KineticEstimateAt
  have hr := w.D.hr
  have hK := w.D.hK
  have hA := w.D.hA
  have p0 : 0 ≤ w.D.p := integral_nonneg fun _ => sq_nonneg _
  have occ : ∀ j, w.occupiedBound j = c j * (2/w.D.ℓ)^2 := fun j => by
    simp only [CalibratedWindow.occupiedBound, c]; ring
  have ell : (2/w.D.ℓ)^2 ≤ 4096*(1+w.D.A)^2*(1+P)^2 * w.D.K^2/w.D.r^2 := by
    have e : (2/w.D.ℓ)^2 = (64*(1+w.D.A*w.D.K)*(1+P))^2/w.D.r^2 := by
      simp only [CountWindow.ℓ]; field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 1 + w.D.A*w.D.K ≤ (1+w.D.A)*w.D.K := by nlinarith
    have h0 : 0 ≤ 1 + w.D.A*w.D.K := by positivity
    have h2 : 64*(1+w.D.A*w.D.K)*(1+P) ≤ 64*((1+w.D.A)*w.D.K)*(1+P) := by gcongr
    have h3 : 0 ≤ 64*(1+w.D.A*w.D.K)*(1+P) := by positivity
    nlinarith
  show (1/2) * (∑ j : Fin 3, w.occupiedBound j) * w.D.p ≤ _
  simp only [occ]
  rw [← Finset.sum_mul]
  have hs : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => hc j
  calc (1/2) * ((∑ j, c j) * (2/w.D.ℓ)^2) * w.D.p
      ≤ (1/2) * ((∑ j, c j) * (4096*(1+w.D.A)^2*(1+P)^2 * w.D.K^2/w.D.r^2)) * w.D.p := by gcongr
    _ = _ := by ring

/-- **Change of the classical Coulomb energy.** Its expectation is at most the loss of nuclear
attraction plus the self energy minus the gain `K² (p - lowInnerCountBound) / (256 r)` in the inner
ball. -/
theorem calibrated_coulomb_gain {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (iC : Integrable w.trial.coulomb w.D.ν)
    (iN : Integrable w.trial.nuclear w.D.ν) (iS : Integrable w.trial.self w.D.ν) :
    (∫ x, w.trial.coulomb x ∂w.D.ν) ≤ (∫ x, w.trial.nuclear x ∂w.D.ν) + (∫ x, w.trial.self x ∂w.D.ν) -
      w.D.K^2/(256*w.D.r)*(w.D.p - w.D.lowInnerCountBound) := by
  let D := w.D
  let tr := w.trial
  let ζ := d.ζ D.r D.hr
  obtain ⟨Ĝ, hĜ⟩ := greenPointSplitRep_exists D.B.green_eq
  have coul := D.B.ae_bumpCoulombChange_le hĜ ζ (d.hζ D.r D.hr)
  let wt := fun x => (D.cutoff x)^2
  let dd := fun x => innerPairGain D.S D.B.green ζ (D.core x) x
  have hw0 (x) : 0 ≤ wt x := sq_nonneg _
  have pointwise : ∀ᵐ x ∂D.ν, wt x * dd x ≤ tr.nuclear x + tr.self x - tr.coulomb x := by
    filter_upwards [coul] with x hx
    have h := hx (D.inside x) (D.core x) (D.core_subset_inside x) (tr.profile x) (tr.radius x)
      (tr.smear x) (calibrated_core_profile w x)
    have := mul_le_mul_of_nonneg_left h (hw0 x)
    simp only [ReplacementTrial.coulomb, ReplacementTrial.nuclear, ReplacementTrial.self]
    change wt x * _ ≤ _
    nlinarith
  let g := fun x => tr.nuclear x + tr.self x - tr.coulomb x
  have ig : Integrable g D.ν := (iN.add iS).sub iC
  have g0 : 0 ≤ᵐ[D.ν] g := by
    filter_upwards [pointwise, w.coreNonneg] with x h1 h2
    exact (mul_nonneg (hw0 x) h2).trans h1
  have eg : (∫ x, g x ∂D.ν) = (∫ x, tr.nuclear x ∂D.ν) + (∫ x, tr.self x ∂D.ν) - ∫ x, tr.coulomb x ∂D.ν := by
    have h := integral_sub (iN.add iS) iC
    have h' := integral_add iN iS
    simp only [Pi.add_apply] at h h'
    simp only [g]; rw [h, h']
  have chain : ENNReal.ofReal ((D.K^2/(256*D.r))*(D.p - D.lowInnerCountBound)) ≤ ENNReal.ofReal (∫ x, g x ∂D.ν) := by
    refine w.coreGain.trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal ig g0]
    exact lintegral_mono_ae (pointwise.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
  have gpos : 0 ≤ ∫ x, g x ∂D.ν := integral_nonneg_of_ae g0
  have real := (ENNReal.ofReal_le_ofReal_iff gpos).mp chain
  rw [eg] at real
  change _ ≤ _ + _ - D.K^2/(256*D.r)*(D.p - D.lowInnerCountBound)
  linarith

/-! ### The four estimates and the moment of the local count -/

section Estimates
variable {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ)

/-- The energy estimate for the trial, with a constant depending on `A` and `r`, in every window.
-/
def CalibratedEnergyBound (CE : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, EnergyBoundAt w.D w.trial (CE w.D.A w.D.r)

/-- The Hardy estimate for the loss of nuclear attraction, in every window. -/
def CalibratedHardyLoss (CH : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, HardyEstimateAt w.D w.trial (CH w.D.A w.D.r)

/-- The estimate of the self energy of the smeared charges, in every window. -/
def CalibratedSelfEnergy (Cs : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, SelfEnergyEstimateAt w.D w.trial (Cs w.D.A w.D.r)

/-- The estimate of the entropy loss of the trial, in every window. -/
def CalibratedEntropyLoss (CS : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, EntropyEstimateAt w.D w.trial (CS w.D.A w.D.r)

end Estimates

/-- **The exponential moment of the local count from the four estimates.** If the energy, Hardy,
self-energy and entropy estimates hold in all windows, then the count of electrons in a small ball
has a uniform exponential moment, for every supercell and centre. -/
theorem count_exp_moment_of_calibrated_estimates (Λ : Lattice) :
    ∃ W ≥ (8:ℝ), ∃ d : CalibratedData W,
      ∀ (M : NeutralMotif Λ) (β : ℝ), 0 < β → ∀ (CE CH Cs CS : ℝ → ℝ → ℝ),
      CalibratedEnergyBound d M β CE → CalibratedHardyLoss d M β CH →
      CalibratedSelfEnergy d M β Cs → CalibratedEntropyLoss d M β CS →
      ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ D ≥ (0:ℝ),
        ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys),
          (∫ x, Real.exp (c * (electronCount (N := M.q*l^3) (torusBall (Λ.supercell l hl) z r) x)^(5/4:ℝ))
            ∂state.configurationLaw) ≤ D := by
  obtain ⟨u, U, W, C, Ak, Dk, hu, ub, hsm, hW, _, hAk, hDk, draft⟩ :=
    Crowding.exists_count_trial Λ
  choose ζ hζ ev using draft
  let d : CalibratedData W := ⟨u, U, C, ζ, hu, ub, hsm, hζ, hW⟩
  obtain ⟨Ckin, blobK⟩ := calibrated_bump_kinetic (Λ := Λ) d
  refine ⟨W, hW, d, ?_⟩
  intro M β hβ CE CH Cs CS readout hardy selfB entropy
  apply count_exp_moment_of_upper (W := W)
    (fun l hl (state : GibbsCell M β l hl) => state.configurationLaw) (by linarith)
  intro A hA
  let C₁ := max 0 (Ckin A)
  obtain ⟨r₀, hr₀, absorb⟩ := upper_transition_of_restricted (W := W) (c₂ := 1/256)
    (by norm_num) hA (le_max_left 0 (Ckin A)) (τ := 1/β) (by positivity) hAk hDk
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr
  have rpos : 0 < r := hr₀.trans_le hr
  let C₂ := max 0 (CE A r) + max 0 (CH A r) + max 0 (Cs A r) + max 0 (CS A r)
  obtain ⟨Cu, hCu, Bu, hBu, cu, hcu, K₁, hK₁, main⟩ := absorb r hr C₂ (by positivity)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (ev r rpos)
  obtain ⟨Bc, hBc, all⟩ := capped_count_of_large (W := W) (A := A)
    (fun l hl (state : GibbsCell M β l hl) => state.configurationLaw)
    (L₀ := L₁) hCu hBu hcu (by
      intro l hl B z K lbig big hK fit
      apply main _ B.configurationLaw z K big
      have hb : 0 < A*K := by positivity
      obtain ⟨t, tI, L, mL, left, shape, banks, f, J, hf, ht, ha, val, sym, retain, dnn, cgain, kin, lists,
        prep⟩ :=
        hL₁ l lbig hl M β B z K (1/4) (A*K) hK hb
      let S := Λ.supercell l hl
      let ν := B.configurationLaw
      have pe : ((B.truncatedLaw f) univ).toReal = ∫ x, (f x)^2 ∂ν := B.cutoffMass_eq f f.continuous.measurable
      refine ⟨f, J, ?_, ?_, ?_⟩
      · rw [← pe]; exact retain
      · rw [← pe]; exact kin
      · have K0 : 0 ≤ K := by linarith
        set p := ∫ x, (f x)^2 ∂ν
        set lk := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))
        set kinS := ∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν
        have lk0 : 0 ≤ lk := (Real.exp_pos _).le
        have kin0 : 0 ≤ kinS := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
          integral_nonneg fun x => sq_nonneg _
        by_cases hp : (B.truncatedLaw f) univ = 0
        · have p0 : p = 0 := by rw [← pe, hp]; rfl
          have lhs : 1/256*K^2*(p - lk)/r - p*(C₁*K^2/r^2 + C₂*K^(3/2:ℝ)) ≤ 0 := by
            rw [p0, zero_mul, sub_zero, zero_sub, mul_neg, neg_div]
            exact neg_nonpos.mpr (by positivity)
          have rhs : 0 ≤ 1/β*Real.negMulLog p + kinS/2 := by
            rw [p0, Real.negMulLog_zero]; positivity
          exact lhs.trans rhs
        · -- the window and its Coulomb gain
          let D : CountWindow M β W := ⟨A, r, l, hl, B, z, K, t, hA, rpos, hK, ha, tI, ht, fit, f, hf⟩
          obtain ⟨trace, _⟩ := (prep hu ub).2 hp
          let w : CalibratedWindow d M β :=
            { D := D, L := L, mL := mL, left := left, banks := banks, val := val, J := J, sym := sym, lists := lists,
              hp := hp, trace := trace,
              shape := fun y hy q => shape y hy q, coreNonneg := dnn,
              coreGain := by
                have h := cgain
                rw [pe] at h
                exact h }
          have readW := readout w
          have hX := calibrated_coulomb_gain w (readW hp).2.2.1 (hardy w).1 (selfB w).1
          have net := netGain_of_window w.D w.trial w.D.lowInnerCountBound (CE A r) (Ckin A) (CH A r) (Cs A r) (CS A r)
            hp readW (blobK w) (hardy w) (selfB w) (entropy w) hX
          have tr := B.netGain_transfer f J hf sym hp net
          have finite : (B.truncatedLaw f) univ ≠ ⊤ :=
            ((B.truncatedLaw_le hf univ).trans_lt (measure_lt_top _ _)).ne
          have pp : p ≠ 0 := by
            intro h0
            have e := pe
            rw [h0, ENNReal.toReal_eq_zero_iff] at e
            exact e.elim hp finite
          dsimp only at tr
          change p * ((1/256*K^2*(p - lk)/r - p*(C₁*K^2/r^2 + C₂*K^(3/2:ℝ)))/p) ≤ _ at tr
          rw [mul_div_cancel₀ _ pp] at tr
          exact tr)
  exact ⟨Cu, hCu, Bc, hBc, cu, hcu, all⟩

end ThermalCrystals.Interacting

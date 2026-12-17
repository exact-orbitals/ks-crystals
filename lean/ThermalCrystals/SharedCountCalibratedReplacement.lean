import ThermalCrystals.SharedCountRestrictedTransfer
import ThermalCrystals.SharedCountCalibratedTrial
import ThermalCrystals.SharedCountReplacementEnergy

/-!
# The replacement comparison instantiated with the calibrated trial

This file plugs the calibrated trial of `physical_calibrated_count_trial`
into the replacement comparison.

* `CalibratedData`: the fixed reference blob `u`, its bounds, the bank
  constant `C` and the core blob profiles `ζ r` of the construction.
* `CalibratedWindow`: one comparison window carrying the restricted gate
  `f = g · 1[n(B_t) ≥ 2]` (as the gate of a `CountWindow`), the lift `L`, the
  chart banks, the placement-summed trial operator with its sector trace, and
  the construction's crowded-core gain. Every window is one the
  construction produces.
* `CalibratedWindow.trial`: the replacement trial of the window: the
  normalized spectrum of the trial operator, the blob profiles
  `|blobRoot u a y|²` at the lifted old positions with the clipped radii, and
  the occupied-row kinetic envelope of the charts as blob kinetic energy.
* Proved for this trial: `calibrated_core_profile`,
  `calibrated_blob_kinetic` (from the
  inverse-width bound on the occupied rows), and the Coulomb comparison with
  the construction's core gain (`calibrated_coulomb_gain`).
* `gibbs_count_exp_moment_of_calibrated_estimates`: the uniform local count
  moment from the four remaining window estimates on this trial: the
  energy readout, Hardy, the self error and the entropy loss. The self error
  is proved in `SharedCountCalibratedSelf`, which also states the moment
  from the other three (`gibbs_count_exp_moment_of_calibrated_three`).
-/

noncomputable section
open MeasureTheory Set Metric Finset Filter
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate BlobBudget

variable {Λ : Lattice}

/-! ### The dilated blob profile -/

/-- The charge profile of the blob of radius `a` centred at `y`, recentred at the origin. -/
def blobProfile (u : Phys → ℝ) (a : ℝ) (y : Phys) (q : Phys) : ℝ := (blobRoot u a y (q + y))^2

theorem blobProfile_eq {u : Phys → ℝ} {a : ℝ} (ha : 0 < a) (y q : Phys) :
    blobProfile u a y q = (a^3)⁻¹ * (u (a⁻¹ • q))^2 := by
  simp only [blobProfile, blobRoot, add_sub_cancel_right, mul_pow]
  rw [Real.sq_sqrt (by positivity)]

/-- The dilated square of a unit radial blob is a smear of radius `a`. -/
theorem blobProfile_smear {u : Phys → ℝ} (hsm : GreenSmear 1 (fun x => u x ^ 2)) {a : ℝ} (ha : 0 < a)
    (y : Phys) : GreenSmear a (blobProfile u a y) := by
  have e : blobProfile u a y = fun q => (a^3)⁻¹ * (u (a⁻¹ • q))^2 := funext (blobProfile_eq ha y)
  rw [e]
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (hsm.smooth.comp (contDiff_const_smul _))
  · intro x x' hxx
    have h := hsm.radial (a⁻¹ • x) (a⁻¹ • x') (by rw [norm_smul, norm_smul, hxx])
    show (a^3)⁻¹ * (u (a⁻¹ • x))^2 = (a^3)⁻¹ * (u (a⁻¹ • x'))^2
    rw [show (u (a⁻¹ • x))^2 = (u (a⁻¹ • x'))^2 from h]
  · intro x; positivity
  · intro x hx
    have hx' : (u (a⁻¹ • x))^2 ≠ 0 := by
      intro h0; apply hx; simp [h0]
    have hb := hsm.support_ball (show a⁻¹ • x ∈ Function.support (fun x => u x ^ 2) from hx')
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)] at hb
    rw [mem_ball_zero_iff]
    have := (inv_mul_lt_iff₀ ha).mp hb
    linarith
  · exact (hsm.integrable.comp_smul (inv_ne_zero ha.ne')).const_mul _
  · have hi := Measure.integral_comp_smul (volume : Measure Phys) (fun x => u x ^ 2) a⁻¹
    have hm : (∫ x, u x ^ 2) = 1 := hsm.mass_one
    rw [integral_const_mul, hi, hm, finrank_euclideanSpace_fin, smul_eq_mul, mul_one, inv_pow, inv_inv,
      abs_of_pos (by positivity : (0:ℝ) < a^3), inv_mul_cancel₀ (by positivity)]

/-! ### The data of the construction and its windows -/

/-- The fixed data of the calibrated construction. -/
structure CalibratedData (W : ℝ) where
  u : Phys → ℝ
  U : ℝ
  C : ℝ
  ζ : ∀ r : ℝ, 0 < r → NeutralSmear
  hu : UnitBlob u
  ub : ∀ x, |u x| ≤ U
  hsm : GreenSmear 1 (fun x => u x ^ 2)
  hζ : ∀ r hr, GreenSmear (W*r) (ζ r hr).profile
  hW : 8 ≤ W

/-- The collar width of a window. -/
abbrev CountWindow.ℓ {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W) : ℝ :=
  D.r/(32*(1+D.A*D.K)*(1+∫ s, collarProfile s))

/-- The low-count leak of a window. -/
abbrev CountWindow.leak {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W) : ℝ :=
  Real.exp (-(1/2:ℝ)*D.K^(1+1/4:ℝ))

/-- One window of the calibrated construction: a `CountWindow` whose gate is
the restricted gate with its derivative data, the lift, the chart banks of the construction, the
placement-summed trial operator in the physical sector with trace equal to
the accepted mass, the blob shape of the core electrons and the crowded-core
gain of the construction. -/
structure CalibratedWindow {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ) where
  D : CountWindow M β W
  L : Cell → Phys
  mL : Measurable L
  left : ∀ q ∈ closedBall D.z (2*((2*W+2)*D.r+3*D.r)), L (greenProjection D.S q) = q
  banks : PhysicalCountChartTrials D.B L D.z D.t W D.r D.ℓ d.C
  val : ∀ x, D.gate x = if 2 ≤ taggedCount (radialCoreBall D.S D.z D.t) x then D.physGate x else 0
  /-- Continuous first and diagonal second physical derivatives of the gate
  (the derivative data of the construction's restricted gate). -/
  J : GateKinetic.Derivatives D.S D.gate
  /-- The gate is symmetric under relabelling the electrons. -/
  sym : ∀ x (σ : Equiv.Perm (Fin D.N)), D.gate (x ∘ σ) = D.gate x
  /-- The accepted-list property of the gate support: every list of electrons
  inside the collar sphere is shorter than twice the cap, at most `r/ℓ` long,
  and its clipped widths are admissible (`directInsideLists`). -/
  lists : ∀ x, D.gate x ≠ 0 → ∀ {n : ℕ} (ι : Fin n ↪ Fin D.N),
    (∀ i, (x (ι i)).1 ∈ radialCoreBall D.S D.z D.t) →
    (n:ℝ) < 2*(D.A*D.K) ∧ (n:ℝ) ≤ D.r/D.ℓ ∧
      (fun i => x (ι i)) ∈ directInsideLists D.S L D.z D.t W D.r D.ℓ n
  hp : (D.B.radialGateLaw D.gate) univ ≠ 0
  trace : D.B.SectorOperatorTrace
    (∑' I : CrowdedPlacement (M.q*D.l^3) 2, (((windowMultiplicity (placementChart I))⁻¹:ℝ):ℂ) •
      (banks (placementChart I) d.hu d.ub).operator D.gate D.gate_le)
    ((D.B.radialGateLaw D.gate) univ).toReal
  shape : ∀ y, ‖y - D.z‖ ≤ 2*D.r → ∀ q,
    (blobRoot d.u (clippedRadius D.z D.t W D.r y) y q)^2 = (d.ζ D.r D.hr).profile (q - y)
  coreNonneg : ∀ᵐ x ∂D.ν, 0 ≤ corePairReadout D.S D.B.green (d.ζ D.r D.hr) (D.core x) x
  coreGain : ENNReal.ofReal ((D.K^2/(256*D.r))*(D.p - D.leak)) ≤
    ∫⁻ x, ENNReal.ofReal ((D.gate x)^2 * corePairReadout D.S D.B.green (d.ζ D.r D.hr) (D.core x) x) ∂D.ν

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)

/-- The trial operator of the window. -/
def op := ∑' I : CrowdedPlacement (M.q*w.D.l^3) 2, (((windowMultiplicity (placementChart I))⁻¹:ℝ):ℂ) •
  (w.banks (placementChart I) d.hu d.ub).operator w.D.gate w.D.gate_le

theorem mass_pos : 0 < ((w.D.B.radialGateLaw w.D.gate) univ).toReal :=
  ENNReal.toReal_pos w.hp ((w.D.B.radialGateLaw_le w.D.gate_le univ).trans_lt (measure_lt_top _ _)).ne

theorem spectrum_exists : ∃ (ι : Type) (e : HilbertBasis ι ℂ (SpaceSpinL2 w.D.S w.D.N)) (q : ι → ℝ),
    (∀ i, q i ∈ Icc (0:ℝ) 1) ∧ (∑' i, ENNReal.ofReal (q i)) = 1 ∧
    (∀ i, w.op (e i) = ((((w.D.B.radialGateLaw w.D.gate) univ).toReal*q i:ℝ):ℂ) • e i) ∧
    ∀ i, 0 < q i → e i ∈ w.D.B.trace.space w.D.S := normalized_chamber_spectrum w.op w.trace.compact w.trace.positive
  (w.D.B.trace.space w.D.S) w.trace.sector w.mass_pos (fun e => w.trace.trace e)

/-- The clipped radius of label `i` at the old configuration `x`. -/
def clip (x : SectorConfig w.D.N) (i : Fin w.D.N) : ℝ := clippedRadius w.D.z w.D.t W w.D.r (w.L (x i).1)

/-- The per-axis occupied-row kinetic bound of the charts
(`integrated_chart_occupied_cost`). -/
def occupiedBound (j : Fin 3) : ℝ :=
  ((∫ v, (fderiv ℝ d.u v (EuclideanSpace.single j 1))^2)+(Real.pi/2)^2)*
    (5*(max 1 (64*d.U^2)+1)^(2/3:ℝ)*(2:ℝ)^(5/3:ℝ)*(2/w.D.ℓ)^2)

/-- **The calibrated replacement trial of the window.** Its spectrum is the
normalized spectrum of the trial operator; each replaced electron carries the
blob profile at its lifted old position with the clipped radius (a fixed
unit smear in the degenerate case of zero radius, which the gate excludes);
its blob kinetic energy is the occupied-row kinetic envelope of the charts,
`½ Σ_j occupiedBound j` per accepted mass. -/
def trial : ReplacementTrial w.D where
  ι := Classical.choose w.spectrum_exists
  e := Classical.choose (Classical.choose_spec w.spectrum_exists)
  q := Classical.choose (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))
  range := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))).1
  mass := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))).2.1
  sector := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))).2.2.2
  profile x i := if 0 < w.clip x i then blobProfile d.u (w.clip x i) (w.L (x i).1) else fun q => d.u q ^ 2
  radius x i := if 0 < w.clip x i then w.clip x i else 1
  smear x i _ := by
    by_cases h : 0 < w.clip x i
    · simp only [h, if_true]; exact blobProfile_smear d.hsm h _
    · simp only [h, if_false]; exact d.hsm
  blobKinetic := (1/2) * (∑ j : Fin 3, w.occupiedBound j) * w.D.p

end CalibratedWindow

/-! ### The proved estimates of the calibrated trial -/

/-- **The core profile of the calibrated trial.** Every electron of the
core ball carries the core blob profile. -/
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
  simp only [CalibratedWindow.trial, hpos, if_true, blobProfile]
  have := w.shape q hdist (q' + q)
  rw [CalibratedWindow.clip, hL] at *
  simpa [add_sub_cancel_right] using this

/-- **The blob kinetic bound of the calibrated trial.** The occupied-row
envelope is at most `Ckin(A) K²/r²` per accepted mass. -/
theorem calibrated_blob_kinetic {W : ℝ} (d : CalibratedData W) :
    ∃ Ckin : ℝ → ℝ, ∀ {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β),
      BlobKineticAt w.D w.trial (Ckin w.D.A) := by
  let P := ∫ s, collarProfile s
  have hP : 0 ≤ P := integral_nonneg fun s => (collarProfile_range s).1.le
  let c := fun j : Fin 3 => ((∫ v, (fderiv ℝ d.u v (EuclideanSpace.single j 1))^2)+(Real.pi/2)^2)*
    (5*(max 1 (64*d.U^2)+1)^(2/3:ℝ)*(2:ℝ)^(5/3:ℝ))
  have hc : ∀ j, 0 ≤ c j := fun j => by
    have : 0 ≤ ∫ v, (fderiv ℝ d.u v (EuclideanSpace.single j 1))^2 := integral_nonneg fun _ => sq_nonneg _
    positivity
  refine ⟨fun A => (1/2) * (∑ j, c j) * (4096*(1+A)^2*(1+P)^2), ?_⟩
  intro M β w
  unfold BlobKineticAt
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

/-- **Coulomb comparison with the construction's core gain.** The integrated
classical Coulomb change of the calibrated trial is at most the near-nuclear
loss plus the self energy minus the crowded-core gain `K²(p - leak)/(256 r)`. -/
theorem calibrated_coulomb_gain {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (iC : Integrable w.trial.coulomb w.D.ν)
    (iN : Integrable w.trial.nuclear w.D.ν) (iS : Integrable w.trial.self w.D.ν) :
    (∫ x, w.trial.coulomb x ∂w.D.ν) ≤ (∫ x, w.trial.nuclear x ∂w.D.ν) + (∫ x, w.trial.self x ∂w.D.ν) -
      w.D.K^2/(256*w.D.r)*(w.D.p - w.D.leak) := by
  let D := w.D
  let tr := w.trial
  let ζ := d.ζ D.r D.hr
  obtain ⟨Ĝ, hĜ⟩ := greenPointSplitRep_exists D.B.green_eq
  have coul := D.B.ae_blobCoulombChange_le newtonEnclosedMassLaw pairEwaldSubadditive hĜ ζ (d.hζ D.r D.hr)
  let wt := fun x => (D.gate x)^2
  let dd := fun x => corePairReadout D.S D.B.green ζ (D.core x) x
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
  have chain : ENNReal.ofReal ((D.K^2/(256*D.r))*(D.p - D.leak)) ≤ ENNReal.ofReal (∫ x, g x ∂D.ν) := by
    refine w.coreGain.trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal ig g0]
    exact lintegral_mono_ae (pointwise.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
  have gpos : 0 ≤ ∫ x, g x ∂D.ν := integral_nonneg_of_ae g0
  have real := (ENNReal.ofReal_le_ofReal_iff gpos).mp chain
  rw [eg] at real
  change _ ≤ _ + _ - D.K^2/(256*D.r)*(D.p - D.leak)
  linarith

/-! ### The remaining estimates and the local count moment -/

section Estimates
variable {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ)

/-- **Readout of the calibrated trial.** `EnergyReadoutAt` at every
calibrated window. `SharedCountCalibratedReadout` proves it from three
statements about the trial. Its kinetic part says that the trial's blob kinetic
energy per accepted mass is at most the occupied-row envelope of the charts.
The remainder constant may depend on the cap ratio and the core radius, like
the other window estimates: the signed pair readout of the prepared
determinants costs `C n / l` per old configuration, with up to `2 A K`
inside electrons. -/
def CalibratedEnergyReadout (CE : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, EnergyReadoutAt w.D w.trial (CE w.D.A w.D.r)

/-- **Hardy for the near-nuclear loss of the calibrated trial (open).** -/
def CalibratedHardyLoss (CH : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, HardyAt w.D w.trial (CH w.D.A w.D.r)

/-- **Self error of the calibrated trial.** Proved for every motif and
temperature as `calibrated_self_energy` in `SharedCountCalibratedSelf`. -/
def CalibratedSelfEnergy (Cs : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, SelfAt w.D w.trial (Cs w.D.A w.D.r)

/-- **Entropy loss of the calibrated trial (open).** -/
def CalibratedEntropyLoss (CS : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, EntropyAt w.D w.trial (CS w.D.A w.D.r)

end Estimates

/-- **Uniform exponential local count moment from the estimates of the
calibrated trial.** For the data of the calibrated construction, the energy
readout, Hardy, self-error and entropy estimates of its trial give the
uniform local count moment of every physical Gibbs state. The core profile,
blob kinetic, Coulomb comparison (Newton, split representative, Ewald
additivity, neutral cancellation) and core gain are proved. -/
theorem gibbs_count_exp_moment_of_calibrated_estimates (Λ : Lattice) :
    ∃ W ≥ (8:ℝ), ∃ d : CalibratedData W,
      ∀ (M : NeutralMotif Λ) (β : ℝ), 0 < β → ∀ (CE CH Cs CS : ℝ → ℝ → ℝ),
      CalibratedEnergyReadout d M β CE → CalibratedHardyLoss d M β CH →
      CalibratedSelfEnergy d M β Cs → CalibratedEntropyLoss d M β CS →
      ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ),
        ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys),
          let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
          (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
          (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
            D / (1 - Real.exp (-c / 2)) := by
  obtain ⟨u, U, W, C, Ak, Dk, hu, ub, hsm, hW, _, hAk, hDk, draft⟩ :=
    BlobBudget.physical_calibrated_count_trial newtonEnclosedMassLaw Λ
  choose ζ hζ ev using draft
  let d : CalibratedData W := ⟨u, U, C, ζ, hu, ub, hsm, hζ, hW⟩
  obtain ⟨Ckin, blobK⟩ := calibrated_blob_kinetic (Λ := Λ) d
  refine ⟨W, hW, d, ?_⟩
  intro M β hβ CE CH Cs CS readout hardy selfB entropy
  apply gibbs_count_exp_moment_of_upper (W := W) (by linarith)
  intro A hA
  let C₁ := max 0 (Ckin A)
  obtain ⟨r₀, hr₀, absorb⟩ := upper_transition_of_restricted (W := W) (c₂ := 1/256) (by linarith)
    (by norm_num) hA (le_max_left 0 (Ckin A)) (τ := 1/β) (by positivity) hAk hDk
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr
  have rpos : 0 < r := hr₀.trans_le hr
  let C₂ := max 0 (CE A r) + max 0 (CH A r) + max 0 (Cs A r) + max 0 (CS A r)
  obtain ⟨Cu, hCu, Bu, hBu, cu, hcu, K₁, hK₁, main⟩ := absorb r hr C₂ (by positivity)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (ev r rpos)
  obtain ⟨Bc, hBc, all⟩ := gibbs_capped_of_large (M := M) (β := β) (W := W) (A := A)
    (L₀ := L₁) rpos hCu hBu hcu (by
      intro l hl B z K lbig big hK fit
      apply main _ B.configurationLaw z K big
      have hb : 0 < A*K := by positivity
      obtain ⟨t, tI, L, mL, left, shape, banks, f, J, hf, ht, ha, val, sym, retain, dnn, cgain, kin, lists,
        prep⟩ :=
        hL₁ l lbig hl M β B z K (1/4) (A*K) hK hb
      let S := Λ.supercell l hl
      let ν := B.configurationLaw
      have pe : ((B.radialGateLaw f) univ).toReal = ∫ x, (f x)^2 ∂ν := B.gateMass_eq f f.continuous.measurable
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
        by_cases hp : (B.radialGateLaw f) univ = 0
        · have p0 : p = 0 := by rw [← pe, hp]; rfl
          have lhs : 1/256*K^2*(p - lk)/r - p*(C₁*K^2/r^2 + C₂*K^(3/2:ℝ)) ≤ 0 := by
            rw [p0, zero_mul, sub_zero, zero_sub, mul_neg, neg_div]
            exact neg_nonpos.mpr (by positivity)
          have rhs : 0 ≤ 1/β*Real.negMulLog p + kinS/2 := by
            rw [p0, Real.negMulLog_zero]; positivity
          exact lhs.trans rhs
        · -- the calibrated window and its net gain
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
          have net := netGain_of_window w.D w.trial w.D.leak (CE A r) (Ckin A) (CH A r) (Cs A r) (CS A r)
            hp readW (blobK w) (hardy w) (selfB w) (entropy w) hX
          have tr := B.netGain_transfer f J hf sym hp net
          have finite : (B.radialGateLaw f) univ ≠ ⊤ :=
            ((B.radialGateLaw_le hf univ).trans_lt (measure_lt_top _ _)).ne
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

end ThermalCrystals.PhysicalBoundary

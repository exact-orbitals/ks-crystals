import ThermalCrystals.PhysicalSpectatorLocalDonor
import ThermalCrystals.PhysicalSpectatorGibbsOverlap
import ThermalCrystals.PhysicalSpectatorLocalDonorCollarMollifier
import ThermalCrystals.PhysicalSpectatorPatchCover

/-! # The spectator readouts from the high-transfer tail of the damped donor

This file assembles the spectator readouts
for the actual finite-cell Gibbs states `GibbsCell M β l hl`, in the full spin
trace and in every fixed spin trace.

* The donor is the uniformly occupied localized spin packet of
  `uniform_localized_donor`.
* The spectator damping is `exp(-ε Σ_i c(x_i)^4)`, with `c` the collar field of
  radius `2R`. Its loss is bounded by the primitive patch overlap, uniformly in
  the supercell size.
* The plateau probe `w` is the collar probe of radius `R`. It pairs to one with
  every spin-row probability mollifier inside the window.
* The exchange error and the low-transfer window are controlled by the
  measured mollifier occupation, which is at most the folded readout.

The only remaining input is the high-transfer tail of the same damped transfer
tested against all local mollifiers, `CollarDampedHighTransferTail`. Its
content is the volume-uniform graph estimate together with
interior elliptic regularity and Gagliardo–Nirenberg.
-/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped InnerProductSpace ENNReal ContDiff
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator ClampedCopies

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

/-! ## A fixed probability mollifier -/

/-- Smooth radial bump `smoothTransition (1 - |x|²)`, supported in the unit ball. -/
def floorRadialProfile (x : Phys) : ℝ := Real.smoothTransition (1 - ‖x‖ ^ 2)

private lemma floorRadialProfile_smooth : ContDiff ℝ ∞ floorRadialProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private lemma floorRadialProfile_support : support floorRadialProfile = ball 0 1 := by
  ext x
  rw [mem_support, floorRadialProfile, Ne, Real.smoothTransition.zero_iff_nonpos, not_le,
    mem_ball, dist_zero_right, sub_pos]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    nlinarith [norm_nonneg x]

private lemma floorRadialProfile_integrable : Integrable floorRadialProfile volume := by
  apply floorRadialProfile_smooth.continuous.integrable_of_hasCompactSupport
  simp only [HasCompactSupport, tsupport, floorRadialProfile_support, closure_ball _ one_ne_zero,
    isCompact_closedBall]

private lemma floorRadialProfile_mass_pos : 0 < (∫ x, floorRadialProfile x) := by
  have hnonneg : 0 ≤ floorRadialProfile := fun x => Real.smoothTransition.nonneg _
  rw [integral_pos_iff_support_of_nonneg hnonneg floorRadialProfile_integrable,
    floorRadialProfile_support]
  exact measure_ball_pos _ _ zero_lt_one

/-- The normalized radial bump. -/
def floorKernel (x : Phys) : ℝ := floorRadialProfile x / (∫ y, floorRadialProfile y)

theorem floorKernel_mollifier : FloorMollifier floorKernel where
  smooth := floorRadialProfile_smooth.div_const _
  radial := by intro u v h; simp only [floorKernel, floorRadialProfile, h]
  nonneg x := div_nonneg (Real.smoothTransition.nonneg _) floorRadialProfile_mass_pos.le
  support_unit := by
    unfold floorKernel
    rw [support_div, support_const floorRadialProfile_mass_pos.ne', inter_univ,
      floorRadialProfile_support]
  integrable := floorRadialProfile_integrable.div_const _
  mass_one := by
    simp only [floorKernel, div_eq_mul_inv, integral_mul_const]
    exact mul_inv_cancel₀ floorRadialProfile_mass_pos.ne'

/-! ## Primitive representatives of readout centres -/

/-- Every readout centre has a primitive representative in the fixed compact
set of centres. The folded readout test depends only on the class of the centre. -/
theorem primitive_readout_representative (Λ : Lattice) (x : Phys) :
    ∃ x' ∈ donorPrimitiveCentres Λ, toCell (toCoord Λ x') = toCell (toCoord Λ x) := by
  let z := toCell (toCoord Λ x)
  let r i : ℝ := AddCircle.equivIco 1 0 (z i)
  refine ⟨fromCoord Λ r, ⟨r, ⟨fun i => (AddCircle.equivIco 1 0 (z i)).2.1, fun i => ?_⟩, rfl⟩, ?_⟩
  · change (AddCircle.equivIco 1 0 (z i)).1 ≤ (1:ℝ)
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (z i)).2.2.le
  · rw [toCoord_fromCoord]
    funext i
    exact AddCircle.coe_equivIco

theorem densityReadoutTest_congr (Λ : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η)
    {x x' : Phys} (e : toCell (toCoord Λ x') = toCell (toCoord Λ x)) {r : ℝ} (hr : 0 < r) :
    densityReadoutTest Λ hη x' hr = densityReadoutTest Λ hη x hr := by
  ext θ
  change periodizedSmear Λ (floorMollifierAt η r) (toCell (toCoord Λ x') - θ) =
    periodizedSmear Λ (floorMollifierAt η r) (toCell (toCoord Λ x) - θ)
  rw [e]

/-! ## The collar damping and its size-uniform loss -/

/-- The squared collar field, the amplitude whose square is the damping exponent. -/
def collarDampingAmplitude (S : Lattice) {R : ℝ} (hR : 0 < R) : C(Cell × Fin 2, ℝ) :=
  ⟨fun t => collarField S hR t.1 ^ 2,
    ((continuous_of_isSmoothCell (collarField_smooth S hR)).comp continuous_fst).pow 2⟩

/-- The expected damping exponent `E Σ_i c(x_i)^4` of the collar field is bounded
uniformly in the supercell, by primitive translation invariance of the actual
Gibbs law and the primitive patch overlap. -/
theorem collar_damping_count {Λ : Lattice} (M : NeutralMotif Λ) {β R : ℝ} (hR : 0 < R) :
    ∃ C ≥ (0:ℝ), ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      4*R < greenInjectivityRadius (Λ.supercell l hl) →
      (∫ q, localWeight (collarDampingAmplitude (Λ.supercell l hl) (mul_pos two_pos hR)) q
        ∂B.configurationLaw) ≤ C := by
  obtain ⟨K,hK,cover⟩ := primitive_patch_overlap M (R := 4*R) (by positivity)
  refine ⟨M.q*K, by positivity, fun l hl B fit => ?_⟩
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let ν := B.configurationLaw
  have h2 : 0 < 2*R := mul_pos two_pos hR
  let c := collarField S h2
  have cc : Continuous c := continuous_of_isSmoothCell (collarField_smooth S h2)
  have spec := collarField_spec S h2 (by linarith : 2*(2*R) < greenInjectivityRadius S)
  let g (i : Fin N) (q : SectorConfig N) : ℝ := c (q i).1 ^ 2
  have gc (i : Fin N) : Continuous (fun q : SectorConfig N => g i q ^ 2) :=
    ((cc.comp (continuous_fst.comp (continuous_apply i))).pow 2).pow 2
  have gint (i : Fin N) (t : Cell) :
      Integrable (fun q : SectorConfig N => g i (translateConfig t q) ^ 2) ν := by
    have hc : Continuous (translateConfig (N:=N) t) := by
      unfold translateConfig; fun_prop
    exact ((gc i).comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have one (i : Fin N) : (∫ q, g i q ^ 2 ∂ν) ≤ K / (l:ℝ)^3 := by
    have same (b : Fin 3 → Fin l) :
        (∫ q, g i (translateConfig (copyPoint l b) q) ^ 2 ∂ν) = ∫ q, g i q ^ 2 ∂ν := by
      have mp := translateConfig_preserving (N:=N) S (copyPoint l b)
      rw [← integral_map mp.measurable.aemeasurable (gc i).aestronglyMeasurable,
        B.configurationLaw_primitive _ (copy_mem l hl b)]
    have point (q : SectorConfig N) :
        (∑ b : Fin 3 → Fin l, g i (translateConfig (copyPoint l b) q) ^ 2) ≤ K := by
      apply cover l hl i (g i)
      · intro q
        obtain ⟨c0,c1⟩ := spec.1 (q i).1
        change (c (q i).1 ^ 2) ^ 2 ≤ 1
        rw [← pow_mul]
        exact pow_le_one₀ c0 c1
      · intro q out
        have zero : c (q i).1 = 0 := by
          apply spec.2.2
          rintro ⟨v,hv,e⟩
          exact out ⟨v, by simpa [show 2*(2*R) = 4*R by ring] using hv, e⟩
        change c (q i).1 ^ 2 = 0
        rw [zero]; norm_num
    have total : (∫ q, ∑ b : Fin 3 → Fin l, g i (translateConfig (copyPoint l b) q) ^ 2 ∂ν) ≤ K := by
      calc _ ≤ ∫ _q, K ∂ν := integral_mono (integrable_finsetSum _ fun b _ => gint i _)
              (integrable_const K) point
        _ = K := by simp
    rw [integral_finsetSum _ (fun b _ => gint i _)] at total
    rw [Finset.sum_congr rfl (fun b _ => same b)] at total
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at total
    have hl3 : 0 < (l:ℝ)^3 := by have : (1:ℝ) ≤ l := by exact_mod_cast hl
                                 positivity
    rw [le_div_iff₀ hl3, mul_comm]
    exact_mod_cast total
  have weight : (fun q => localWeight (collarDampingAmplitude S h2) q) = fun q => ∑ i, g i q ^ 2 := by
    funext q
    rfl
  change (∫ q, localWeight (collarDampingAmplitude S h2) q ∂ν) ≤ _
  rw [weight, integral_finsetSum _ (fun i _ => (gc i).integrable_of_hasCompactSupport (.of_compactSpace _))]
  calc _ ≤ ∑ _i : Fin N, K / (l:ℝ)^3 := Finset.sum_le_sum fun i _ => one i
    _ = M.q*K := by
      have hl3 : (l:ℝ)^3 ≠ 0 := by have : (1:ℝ) ≤ l := by exact_mod_cast hl
                                   positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]
      push_cast
      field_simp

/-! ## The analytic hypothesis and the assembled readout inequality -/

/-- **Analytic hypothesis.** The high-transfer part of the collar-damped neutral
transfer of a localized donor, tested against every spin-row probability
mollifier inside the plateau window, decays like `E^(-1/4)` in the transfer
cutoff `E`, with a constant independent of the supercell size, the Gibbs state
(full or fixed spin trace), the donor in the stated class, the mollifier
centre and the mollifier radius.

Its content is the volume-uniform graph estimate for the actual commutator
`ℒ T f - T(h_K f)`, from the local kinetic, count and smeared-field bounds, with
interior H² regularity of `F = T* P_E T w` and the
three-dimensional Gagliardo–Nirenberg inequality. The donor class is: unit
norm, one spin row, support in the window, and a kinetic graph bound `Kd`.
The constant may depend on `R`, `ε`, `Kd` and the mollifier profile `η`. -/
def CollarDampedHighTransferTail (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (Kd : ℝ) (η : Phys → ℝ) (hη : FloorMollifier η),
    ∃ D : ℝ, ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl)
      (pos : Cell → Phys) (hp : Measurable pos),
      (∀ θ, collarBump (mul_pos two_pos hR) (pos θ) =
        collarField (Λ.supercell l hl) (mul_pos two_pos hR) θ) →
      ∀ (s : Fin 2) (u : Mode (Λ.supercell l hl)) (hu : ‖u‖ = 1), modeSpin s u →
      (∀ᵐ t ∂spaceSpinMeasure (Λ.supercell l hl),
        t.1 ∉ greenProjection (Λ.supercell l hl) '' closedBall 0 R → u t = 0) →
      (∃ g : sectorMemH2 (Λ.supercell l hl) (oneElectron (Λ.supercell l hl) u),
        ‖probeKinOp (Λ.supercell l hl) u g‖ ≤ Kd) →
      ∀ (x : Phys) (r : ℝ) (hr : 0 < r), ‖x‖ + r ≤ R → ∀ E ≥ (1:ℝ),
        ‖inner ℂ
          (B.dampedThermalProbe u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
            (amplitudeMode (Λ.supercell l hl) (spinProbeAmplitude (Λ.supercell l hl) hη x hr s *
              spinProbeAmplitude (Λ.supercell l hl) hη x hr s)))
          (highTransfer B.levels.energy E
            (B.dampedThermalProbe u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
              (collarProbe (Λ.supercell l hl) hR s)))‖ ≤ D * E ^ (-(1/4:ℝ))

/-- **The spectator readouts for the physical Gibbs cells**, from the
high-transfer tail. `NewtonEnclosedMassLaw` enters only through the
size-uniform mean kinetic energy used to select the occupied donor. -/
theorem eventualSpectatorReadouts_of_highTransferTail {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (hN : NewtonEnclosedMassLaw) (tail : CollarDampedHighTransferTail Λ M β) :
    EventualSpectatorReadouts Λ M β := by
  obtain ⟨u0,hu0,ad,had,P,p,Rd,Kd,hp,bank⟩ := uniform_localized_donor M hβ hN
  obtain ⟨R,hR,hRd,centres,_,fits⟩ := exists_physical_collar_radius Λ Rd
  have h2R : 0 < 2*R := mul_pos two_pos hR
  obtain ⟨Cc,hCc,count⟩ := collar_damping_count M (β:=β) hR
  set ε := p/(4*(Cc+1)) with hεdef
  have hε : 0 < ε := by positivity
  set Wn := Real.sqrt (∫ x, (collarBump hR x)^2) with hWn
  have hWn0 : 0 ≤ Wn := Real.sqrt_nonneg _
  obtain ⟨D,hD⟩ := tail R hR ε hε Kd floorKernel floorKernel_mollifier
  let hη := floorKernel_mollifier
  refine ⟨floorKernel, hη, p/2, Wn, Wn+1, |D|, 1, by positivity, hWn0, by positivity,
    abs_nonneg _, one_pos, ?_⟩
  intro x r hr E hE
  obtain ⟨x',hx',hxe⟩ := primitive_readout_representative Λ x
  have loc : ‖x'‖ + r ≤ R := by linarith [centres x' hx', hr.2]
  have large_l : ∀ᶠ l : ℕ in atTop, 2 ≤ l := eventually_ge_atTop 2
  filter_upwards [hD, fits, large_l] with l tailL fitL l2 hl B
  let S := Λ.supercell l hl
  let N := M.q*l^3
  have fit : 4*R < greenInjectivityRadius S := fitL hl
  have large : 2 ≤ N := by
    have hq : 1 ≤ M.q := M.q_pos
    have : 2 ≤ l^3 := le_trans l2 (Nat.le_self_pow (by norm_num) l)
    exact le_trans this (Nat.le_mul_of_pos_left _ hq)
  -- the occupied donor
  obtain ⟨s,z,_,unit,occ,graph,vsupp,vae⟩ := bank l hl B
  set V := donorTranslate (donorSpatialPacket hu0 S had) (greenProjection S z) with hV
  set ud := donorSpinLift S s V with hud
  have unit' : ‖ud‖ = 1 := unit
  have hus : modeSpin s ud := by
    filter_upwards [vae] with q hq
    intro hs
    change ud q = 0
    rw [hq, if_neg hs]
  have hsupp : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ greenProjection S '' closedBall 0 R → ud t = 0 := by
    filter_upwards [vae] with q hq
    intro out
    change ud q = 0
    rw [hq]
    have : V q.1 = 0 := vsupp q.1 (fun h => out (image_mono (closedBall_subset_closedBall hRd) h))
    split_ifs <;> simp [this]
  -- the collar damping
  obtain ⟨pos,hpm,_,_,eval⟩ := physical_collar_lift S (A := 4*R) (by positivity) fit
  let hb := collarBump h2R
  have hh : Measurable (hb : Phys → ℝ) := hb.continuous.measurable
  have profile : ∀ θ, hb (pos θ) = collarField S h2R θ := fun θ =>
    (eval _ (by simpa [show 2*(2*R) = 4*R by ring] using collarBump_support h2R) θ).symm
  let ca := collarDampingAmplitude S h2R
  have shape : ∀ t : Cell × Fin 2, ca t = hb (pos t.1) ^ 2 := fun t => by
    change collarField S h2R t.1 ^ 2 = _
    rw [profile]
  have loss := B.thermal_donor_damping_loss large ca ud unit' hε.le hh hpm shape
  have cnt := count l hl B fit
  -- the mollifier probe and the plateau
  let aX := spinProbeAmplitude S hη x' hr.1 s
  have unitX : ‖amplitudeMode S aX‖ = 1 := spinProbeAmplitude_unit S hη x' hr.1 s
  let w := collarProbe S hR s
  have hws : modeSpin s w := collarProbe_spin S hR s
  obtain ⟨pair,pf0⟩ := collar_mollifier_pair S hR fit hη x' hr.1 loc s
  have pf : ∀ᵐ t ∂spaceSpinMeasure S, hb (pos t.1) ≠ 1 → amplitudeMode S (aX*aX) t = 0 := by
    filter_upwards [pf0] with t ht
    intro hne
    exact ht (by rw [← profile]; exact hne)
  have wnorm : ‖w‖ = Wn := collarProbe_norm S hR (by linarith) s
  -- the three estimates
  have overlap := B.measured_overlap large s ud w unit' hus hws hε.le hh hpm aX unitX pair pf
  have low := B.measured_low_window ud unit' (fun n => sectorDamping S n hε.le hh hpm)
    (fun n => sectorDamping_norm_le S n hε.le hh hpm) aX unitX w E
  have high := tailL hl B pos hpm profile s ud unit' hus hsupp graph x' r hr.1 loc E hE
  have readout := B.spinProbe_readout_le hη x' hr.1 s
  rw [densityReadoutTest_congr Λ hη hxe hr.1] at readout
  -- combine
  let T := B.dampedThermalProbe ud unit' hε.le hh hpm
  let f := amplitudeMode S (aX*aX)
  let qq := ∫ q, ∑ i : Fin N, aX (q i)^2 ∂B.configurationLaw
  let zz := ∫ θ, densityReadoutTest Λ hη x hr.1 θ ∂B.primitiveMeasure
  let donor := ∑' j, canonicalGibbs B.levels j *
    dampedDonorSquare S ud unit' (fun n => sectorDamping S n hε.le hh hpm) (B.fermionKet j)
  have sq : Real.sqrt qq ≤ Real.sqrt zz := Real.sqrt_le_sqrt readout
  have sq0 : 0 ≤ Real.sqrt qq := Real.sqrt_nonneg _
  have donor_lb : p/2 ≤ donor := by
    have hloss : B.donorOccupation ud - 2*ε*Cc ≤ donor :=
      le_trans (by nlinarith [hε.le]) loss
    have : 2*ε*Cc ≤ p/2 := by
      rw [hεdef]
      have hC1 : 0 < Cc + 1 := by linarith
      rw [show 2*(p/(4*(Cc+1)))*Cc = (p/2)*(Cc/(Cc+1)) by field_simp; ring]
      have : Cc/(Cc+1) ≤ 1 := (div_le_one hC1).mpr (by linarith)
      nlinarith [hp.le]
    linarith
  have split : inner ℂ (T f) (T w) =
      inner ℂ (T f) (highTransfer B.levels.energy E (T w)) +
        inner ℂ (T f) (T w - highTransfer B.levels.energy E (T w)) := by
    rw [← inner_add_right]; congr 1; abel
  have high' : ‖inner ℂ (T f) (highTransfer B.levels.energy E (T w))‖ ≤ D * E ^ (-(1/4:ℝ)) := high
  have low' : ‖inner ℂ (T f) (T w - highTransfer B.levels.energy E (T w))‖ ≤
      Real.exp (β*E/2) * Real.sqrt qq * ‖w‖ := low
  have ov' : ‖inner ℂ (T f) (T w) - (donor : ℂ)‖ ≤ (Real.exp (-ε) * ‖w‖) * Real.sqrt qq := overlap
  have dabs : donor ≤ ‖(donor : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  have tri : ‖(donor : ℂ)‖ ≤ ‖inner ℂ (T f) (T w)‖ + ‖inner ℂ (T f) (T w) - (donor : ℂ)‖ := by
    have := norm_sub_le (inner ℂ (T f) (T w)) (inner ℂ (T f) (T w) - (donor : ℂ))
    simpa using this
  have tri2 : ‖inner ℂ (T f) (T w)‖ ≤ D * E ^ (-(1/4:ℝ)) + Real.exp (β*E/2) * Real.sqrt qq * ‖w‖ := by
    rw [split]; exact (norm_add_le _ _).trans (add_le_add high' low')
  have hexp : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE0 : 0 ≤ E ^ (-(1/4:ℝ)) := Real.rpow_nonneg (by linarith) _
  have hDabs : D * E ^ (-(1/4:ℝ)) ≤ |D| * E ^ (-(1/4:ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self D) hE0
  rw [wnorm] at tri2 ov'
  have hB0 : 0 ≤ Real.exp (β*E/2) := (Real.exp_pos _).le
  have e1 : (Real.exp (-ε) * Wn) * Real.sqrt qq ≤ Wn * Real.sqrt zz := by
    calc (Real.exp (-ε) * Wn) * Real.sqrt qq ≤ (1 * Wn) * Real.sqrt qq := by
          apply mul_le_mul_of_nonneg_right _ sq0
          exact mul_le_mul_of_nonneg_right hexp hWn0
      _ ≤ Wn * Real.sqrt zz := by rw [one_mul]; exact mul_le_mul_of_nonneg_left sq hWn0
  have e2 : Real.exp (β*E/2) * Real.sqrt qq * Wn ≤ (Wn+1) * Real.exp (β*E/2) * Real.sqrt zz := by
    have : Real.exp (β*E/2) * Real.sqrt qq * Wn ≤ Real.exp (β*E/2) * Real.sqrt zz * (Wn+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left sq hB0) (by linarith) hWn0
        (mul_nonneg hB0 (Real.sqrt_nonneg _))
    linarith
  have final : p/2 ≤ Wn * Real.sqrt zz + (Wn+1) * Real.exp (β*E/2) * Real.sqrt zz +
      |D| * E ^ (-(1/4:ℝ)) := by
    linarith [donor_lb, dabs, tri, tri2, ov', e1, e2, hDabs]
  have expand : (Wn + (Wn+1) * Real.exp (β*E/2)) * Real.sqrt zz =
      Wn * Real.sqrt zz + (Wn+1) * Real.exp (β*E/2) * Real.sqrt zz := by ring
  show p/2 ≤ (Wn + (Wn+1) * Real.exp (β*E/2)) * Real.sqrt zz + |D| * E ^ (-(1/4:ℝ))
  rw [expand]
  exact final

end ThermalCrystals.PhysicalBoundary

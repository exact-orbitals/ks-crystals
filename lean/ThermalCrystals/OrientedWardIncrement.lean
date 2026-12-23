module

public import ThermalCrystals.PotentialIncrementBound
public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights

/-! The change of the smeared Coulomb energy of one electron, when it moves from its old position
to a new one, equals the difference of the smeared potential of all charges at the two positions,
corrected for the field of the electron itself. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Convolution

set_option maxHeartbeats 1000000

namespace ThermalCrystals.Interacting

/-- The projection of a point of `ℝ³` to the torus. -/
abbrev reducePosition (S : Lattice) (u : Phys) := toCell (toCoord S u)

private lemma smear_mul_integrable (S : Lattice) (η : NeutralSmear) {f : Cell → ℝ}
    (hf : Integrable f μcell) :
    Integrable (fun r => η.profile r * f (reducePosition S r)) volume := by
  have hc : Integrable f (ENNReal.ofReal S.vol • μcell) := hf.smul_measure ENNReal.ofReal_ne_top
  have hl : LocallyIntegrable (S.lift f) volume := locallyIntegrable_lift_of_cell S hc
  have hi := LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (𝕜 := ℝ) (g := η.profile) hl η.smooth.continuous η.compact
  exact hi

/-- The integral over `ℝ³` of a smooth compactly supported function times a periodic function is
the integral over the cell of its periodization times that function. -/
theorem periodized_probe_pair (S : Lattice) (η : NeutralSmear) {F : Cell → ℝ}
    (hF : Integrable F μcell) :
    (∫ r, η.profile r * F (reducePosition S r)) =
      ∫ θ, periodizedSmear S η.profile θ * F θ ∂cellMeasure S := by
  let g := fun r => η.profile r * F (reducePosition S r)
  have hi : Integrable g volume := smear_mul_integrable S η hF
  have hc : HasCompactSupport g := η.compact.mul_right
  have eqn : periodizedSmear S g = fun θ => periodizedSmear S η.profile θ * F θ := by
    funext θ
    have surj : Function.Surjective toCell := (IsOpenQuotientMap.piMap
      (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
        ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective
    obtain ⟨u, rfl⟩ := surj θ
    simp only [periodizedSmear_toCell, ← tsum_mul_right]
    apply tsum_congr
    intro m
    dsimp only [g]
    congr 1
    change F (toCell (toCoord S (fromCoord S _))) = _
    rw [toCoord_fromCoord]
    congr 1
    funext j
    change ((u j + (m j : ℝ) : ℝ) : UnitAddCircle) = (u j : UnitAddCircle)
    rw [AddCircle.coe_add]
    have hm : (((m j : ℝ) : UnitAddCircle)) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).2 ⟨m j, by simp [zsmul_eq_mul]⟩
    rw [hm, add_zero]
  have hp := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have hmeas : AEStronglyMeasurable (periodizedSmear S g) μcell := by
    rw [eqn]
    exact hp.aestronglyMeasurable.mul hF.aestronglyMeasurable
  simpa only [eqn] using (integral_periodized_of_integrable S hi hc hmeas).symm

/-- The potential of one smeared unit charge at the origin of the torus. -/
def singletonKernel (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) : Cell → ℝ :=
  smearedPotential S G η [(1,0)]

private lemma kernel_formula (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (q : Cell) :
    singletonKernel S G η q =
      ∫ θ, G θ * periodizedSmear S η.profile (q-θ) ∂cellMeasure S := by
  simp [singletonKernel, smearedPotential, smearedCharge]

private lemma integral_smear_mul_sub (S : Lattice) {G : Cell → ℝ} (hG : Integrable G μcell)
    (η : NeutralSmear) (q : Cell) :
    (∫ r, η.profile r * G (q-reducePosition S r)) = singletonKernel S G η q := by
  rw [periodized_probe_pair S η (hG.comp_sub_left q), kernel_formula, cellMeasure,
    integral_smul_measure, integral_smul_measure]
  congr 1
  rw [← integral_sub_left_eq_self (fun t => G t * periodizedSmear S η.profile (q-t)) μcell q]
  simp only [sub_sub_cancel, mul_comm]

private lemma integral_smear_mul_add (S : Lattice) {G : Cell → ℝ} (hG : Integrable G μcell)
    (η : NeutralSmear) (q : Cell) :
    (∫ r, η.profile r * G (q+reducePosition S r)) = singletonKernel S G η q := by
  rw [← integral_smear_mul_sub S hG η q, ← integral_neg_eq_self (fun r => η.profile r * G (q+reducePosition S r)) volume]
  simp only [η.even]
  congr 1
  funext r
  have hn : reducePosition S (-r) = -reducePosition S r := by
    change toCell (S.A⁻¹.mulVec (-_)) = _
    rw [Matrix.mulVec_neg]
    rfl
  rw [hn, ← sub_eq_add_neg]

/-- Smearing the potential of a smeared unit charge once more gives the interaction of two smeared
unit charges. -/
theorem singleton_chart_probe (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (y z : Phys) :
    (∫ t, η.profile (t-z) * singletonKernel S G η (reducePosition S (t-y))) = selfInteraction S G η (z-y) := by
  let k := singletonKernel S G η
  let q := reducePosition S (z-y)
  have hc : Continuous k := continuous_of_isSmoothCell
    (smearedPotential_contDiff S hG η [(1,0)])
  have hi : Integrable (fun θ : Cell => k (θ+q)) μcell :=
    (hc.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let w := fun θ => periodizedSmear S η.profile (θ-q) * k θ
  have ht := integral_add_right_eq_self (μ := volume)
    (fun t : Phys => η.profile (t-z) * k (reducePosition S (t-y))) z
  have htor : (∫ θ, w (θ+q) ∂cellMeasure S) = ∫ θ, w θ ∂cellMeasure S := by
    simp only [cellMeasure, integral_smul_measure, integral_add_right_eq_self]
  calc
    _ = ∫ r, η.profile ((r+z)-z) * k (reducePosition S ((r+z)-y)) := ht.symm
    _ = ∫ r, η.profile r * k (reducePosition S r + q) := by
      apply integral_congr_ae
      filter_upwards with r
      rw [add_sub_cancel_right, show r+z-y = r+(z-y) by abel, reducePosition, toCell_toCoord_add]
    _ = ∫ θ, periodizedSmear S η.profile θ * k (θ+q) ∂cellMeasure S :=
      periodized_probe_pair S η (F := fun θ => k (θ+q)) hi
    _ = ∫ θ, w (θ+q) ∂cellMeasure S := by simp only [w, add_sub_cancel_right]
    _ = _ := htor

/-- Integration against a periodic Green function, as a functional on continuous functions. -/
private def greenPair {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) :
    C(Cell, ℂ) →L[ℂ] ℂ :=
  let L : C(Cell, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ θ, (G θ : ℂ) * f θ ∂μcell
    map_add' := fun f g => by
      simp only [ContinuousMap.coe_add, Pi.add_apply, mul_add,
        integral_add (periodicGreen_pair_integrable hG f) (periodicGreen_pair_integrable hG g)]
    map_smul' := fun c f => by
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← integral_const_mul]
      congr 1; funext θ; ring }
  L.mkContinuous (∫ θ, ‖(G θ : ℂ)‖ ∂μcell) (fun f => by
    change ‖∫ θ, (G θ : ℂ) * f θ ∂μcell‖ ≤ _
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (g := fun θ : Cell => ‖(G θ : ℂ)‖ * ‖f‖)
      (hG.1.ofReal.norm.mul_const ‖f‖)
    exact ae_of_all _ fun θ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm θ) (norm_nonneg _))

/-- Two periodic Green functions of the same lattice have the same integral against every
continuous function. -/
theorem continuous_green_test {S : Lattice} {G H : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (hH : IsPeriodicGreen S H) {f : Cell → ℝ} (hf : Continuous f) :
    (∫ θ, G θ * f θ ∂cellMeasure S) = ∫ θ, H θ * f θ ∂cellMeasure S := by
  have eqn : greenPair hG = greenPair hH := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin 3)))
    rintro _ ⟨n, rfl⟩
    have eqc := (periodicGreen_coeff hG (-n)).trans (periodicGreen_coeff hH (-n)).symm
    change (∫ θ, (G θ : ℂ) * UnitAddTorus.mFourier n θ ∂μcell) =
      ∫ θ, (H θ : ℂ) * UnitAddTorus.mFourier n θ ∂μcell
    simpa only [coeff, neg_neg, mul_comm] using eqc
  let test : C(Cell, ℂ) := ⟨_, Complex.continuous_ofReal.comp hf⟩
  have heq := DFunLike.congr_fun eqn test
  change (∫ θ, (G θ : ℂ) * (f θ : ℂ) ∂μcell) = ∫ θ, (H θ : ℂ) * (f θ : ℂ) ∂μcell at heq
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_inj] at heq
  simp only [cellMeasure, integral_smul_measure, heq]

set_option maxHeartbeats 50000 in
private theorem reflect_ae (H : Cell → ℝ) (he : ∀ᵐ u ∂μcell, H (-u) = H u)
    (q : Cell) : ∀ᵐ θ ∂μcell, H (-(q-θ)) = H (q-θ) := by
  have mp : MeasurePreserving (fun θ : Cell => q-θ) μcell μcell := Measure.measurePreserving_sub_left μcell q
  exact mp.quasiMeasurePreserving.ae (p := fun u : Cell => H (-u) = H u) he

set_option maxHeartbeats 120000 in
private lemma kernel_even (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (q : Cell) : singletonKernel S G η (-q) = singletonKernel S G η q := by
  obtain ⟨H, hH, _, he⟩ := periodicGreen_exists S
  have agree (u : Cell) : singletonKernel S G η u = singletonKernel S H η u := by
    rw [kernel_formula, kernel_formula]
    exact continuous_green_test hG hH ((continuous_of_isSmoothCell
      (periodizedSmear_smooth S η.smooth η.compact)).comp (continuous_const.sub continuous_id))
  have hcell := Measure.ae_smul_measure (reflect_ae H he q) (ENNReal.ofReal S.vol)
  let p := periodizedSmear S η.profile
  calc
    _ = singletonKernel S H η (-q) := agree _
    _ = ∫ r, η.profile r * H (-q+reducePosition S r) := (integral_smear_mul_add S hH.1 η (-q)).symm
    _ = ∫ θ, p θ * H (-q+θ) ∂cellMeasure S :=
      periodized_probe_pair S η (F := fun θ => H (-q+θ)) (hH.1.comp_add_left (-q))
    _ = ∫ θ, p θ * H (q-θ) ∂cellMeasure S := by
      apply integral_congr_ae
      filter_upwards [hcell] with θ hθ
      exact congrArg (fun u : ℝ => p θ * u)
        ((congrArg H (show -q+θ = -(q-θ) by abel)).trans hθ)
    _ = ∫ r, η.profile r * H (q-reducePosition S r) :=
      (periodized_probe_pair S η (F := fun θ => H (q-θ)) (hH.1.comp_sub_left q)).symm
    _ = singletonKernel S H η q := integral_smear_mul_sub S hH.1 η q
    _ = _ := (agree q).symm

set_option maxHeartbeats 250000 in
/-- Smearing the potential that the other charges create at electron `i` gives the potential of
the other smeared charges. -/
theorem taggedGreenPotential_eq_tagKernel {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) (v : Phys) :
    let S := Λ.supercell l hl
    B.taggedGreenPotential η.profile x i v =
      tagPotential M hl (singletonKernel S B.green η) x i (reducePosition S v) := by
  classical
  let _ := M.fintypeSite
  intro S
  let n := M.q*l^3
  let q := reducePosition S v
  let f (a b : Fin n) (r : Phys) := if a = i then B.green ((q-(x b).1)-reducePosition S r)
    else if b = i then B.green (((x a).1-q)+reducePosition S r) else 0
  let nucleus (j : Fin 3 → Fin l) (a : M.Site) := toCell (toCoord S (M.nuclearPosition l j a))
  let g (j : Fin 3 → Fin l) (a : M.Site) (r : Phys) :=
    M.charge a * B.green ((q-nucleus j a)-reducePosition S r)
  have ifwd (w : Cell) : Integrable (fun r => η.profile r * B.green (w-reducePosition S r)) volume :=
    smear_mul_integrable S η (f := fun θ => B.green (w-θ)) (B.green_eq.1.comp_sub_left w)
  have irev (w : Cell) : Integrable (fun r => η.profile r * B.green (w+reducePosition S r)) volume :=
    smear_mul_integrable S η (f := fun θ => B.green (w+θ)) (B.green_eq.1.comp_add_left w)
  have ifn (a b : Fin n) : Integrable (fun r => η.profile r * f a b r) volume := by
    by_cases ha : a = i
    · simpa only [f, ha, ite_true] using ifwd (q-(x b).1)
    · by_cases hb : b = i
      · simpa only [f, ha, hb, ite_false, ite_true] using irev ((x a).1-q)
      · simp [f, ha, hb]
  have ign (j) (a) : Integrable (fun r => η.profile r * g j a r) volume := by
    simpa only [g, mul_left_comm (η.profile _) (M.charge a)] using
      (ifwd (q-nucleus j a)).const_mul (M.charge a)
  have wf (a b : Fin n) : (∫ r, η.profile r * f a b r) =
      (if a = i then singletonKernel S B.green η (q-(x b).1)
       else if b = i then singletonKernel S B.green η ((x a).1-q) else 0) := by
    by_cases ha : a = i
    · simpa [f, ha] using integral_smear_mul_sub S B.green_eq.1 η (q-(x b).1)
    · by_cases hb : b = i
      · simpa [f, ha, hb] using integral_smear_mul_add S B.green_eq.1 η ((x a).1-q)
      · simp [f, ha, hb]
  have wg (j) (a) : (∫ r, η.profile r * g j a r) =
      M.charge a * singletonKernel S B.green η (q-nucleus j a) := by
    simp only [g, mul_left_comm (η.profile _) (M.charge a), integral_const_mul,
      integral_smear_mul_sub S B.green_eq.1]
  have key (r : Phys) : η.profile r * tagPotential M hl B.green x i (reducePosition S (v-r)) =
      (∑ a : Fin n, ∑ b ∈ Finset.Iio a, η.profile r * f a b r) -
      ∑ j : Fin 3 → Fin l, ∑ a : M.Site, η.profile r * g j a r := by
    rw [reducePosition, toCell_toCoord_sub]
    unfold tagPotential
    simp only [mul_sub, Finset.mul_sum]
    apply congrArg₂ (fun A B : ℝ => A-B)
    · apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      have fr : reducePosition S v-reducePosition S r-(x b).1 = (q-(x b).1)-reducePosition S r := by dsimp only [q]; abel
      have rv : (x a).1-(reducePosition S v-reducePosition S r) = (x a).1-q+reducePosition S r := by dsimp only [q]; abel
      simp only [f, fr, rv]
    · apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro a _
      simp only [g, q, nucleus, S, sub_right_comm (reducePosition (Λ.supercell l hl) v) (reducePosition (Λ.supercell l hl) r)]
  change (∫ r, η.profile r * tagPotential M hl B.green x i (reducePosition S (v-r))) = _
  simp_rw [key]
  rw [integral_sub
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ifn a b)
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => ign j a)]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => ifn a b),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun a _ => ign j a)]
  simp_rw [integral_finsetSum _ (fun b _ => ifn _ b), integral_finsetSum _ (fun a _ => ign _ a),
    wf, wg]
  rfl

private lemma singleton_charge (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (w : ℝ) (p q : Cell) :
    smearedPotential S G η [(w,p)] q = w * singletonKernel S G η (q-p) := by
  rw [kernel_formula, ← integral_const_mul]
  unfold smearedPotential
  congr 1
  funext θ
  simp [smearedCharge, sub_right_comm q θ p]
  ring

private lemma superpose (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (q : Cell) :
    smearedPotential S G η X q =
      (X.map fun p => p.1 * singletonKernel S G η (q-p.2)).sum := by
  induction X with
  | nil => simp [smearedPotential, smearedCharge]
  | cons p X ih =>
    change smearedPotential S G η ([p] ++ X) q = _
    rw [smearedPotential_append S hG, Pi.add_apply, singleton_charge, ih]
    simp

private lemma smearedPotential_eq_neg_configuration {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig (M.q*l^3)) (q : Cell) :
    let S := Λ.supercell l hl
    smearedPotential S B.green η (chargeList M hl x) q =
      - configurationPotential M hl (singletonKernel S B.green η) x q := by
  classical
  let _ := M.fintypeSite
  intro S
  rw [superpose S B.green_eq]
  simp [chargeList, configurationPotential, List.map_ofFn, List.sum_ofFn, Finset.sum_map_toList, Fintype.sum_prod_type,
    Function.comp_def]
  ring

private lemma chart_split {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear) (x : SectorConfig (M.q*l^3))
    (i : Fin (M.q*l^3)) (a : Fin 3 → ℝ) (y : Phys)
    (anchor : toCell (a + toCoord (Λ.supercell l hl) y) = (x i).1) (t : Phys) :
    let S := Λ.supercell l hl
    B.taggedGreenPotential η.profile x i (fromCoord S a + t) =
      -fullSmearChart B η x a t - singletonKernel S B.green η (reducePosition S (t-y)) := by
  intro S
  have cv (u : Phys) : reducePosition S (fromCoord S a + u) = toCell (a + toCoord S u) := by
    rw [reducePosition, toCell_toCoord_add]
    rw [toCoord_fromCoord]
    rfl
  rw [taggedGreenPotential_eq_tagKernel,
    tagPotential_eq_configuration_sub_self M hl _ (kernel_even S B.green_eq η), cv]
  unfold fullSmearChart
  rw [smearedPotential_eq_neg_configuration, neg_neg, ← anchor, reducePosition, toCell_toCoord_sub]
  congr 2
  change (toCell a + reducePosition S t) - (toCell a + reducePosition S y) = reducePosition S t - reducePosition S y
  abel

/-- The change of the smeared potential along the move from `y` to `z`, corrected for the field of
the electron itself, equals the twice-smeared change of the interaction of electron `i` with all
other charges. -/
theorem restoredMove_eq_smeared_tag_increment {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) (a : Fin 3 → ℝ) (y z : Phys)
    (tag : toCell (a + toCoord (Λ.supercell l hl) y) = (x i).1) :
    let S := Λ.supercell l hl
    CubePartition.restoredMove η.profile (fullSmearChart B η x a) (selfInteraction S B.green η) y z =
      ∫ t, B.taggedGreenPotential η.profile x i (fromCoord S a + t) *
        (η.profile (t-z) - η.profile (t-y)) := by
  intro S
  let k := fun t => singletonKernel S B.green η (reducePosition S (t-y))
  let φ := fullSmearChart B η x a
  let ψ := fun t => B.taggedGreenPotential η.profile x i (fromCoord S a+t)
  have split (t) : ψ t = -φ t-k t := chart_split B η x i a y tag t
  have hred : Continuous (reducePosition S) := (IsOpenQuotientMap.piMap
    (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).continuous.comp
        ((Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)
  have hk : Continuous k := (continuous_of_isSmoothCell
    (smearedPotential_contDiff S B.green_eq η [(1,0)])).comp
      (hred.comp (continuous_id.sub continuous_const))
  have hψ : Continuous ψ := (B.smooth_taggedGreenPotential η.smooth η.compact x i).continuous.comp
    (continuous_const.add continuous_id)
  have hφ : Continuous φ := by
    have eqn : φ = fun t => -ψ t-k t := funext fun t => by linarith [split t]
    exact eqn ▸ (hψ.neg.sub hk)
  have integ (F : Phys → ℝ) (hF : Continuous F) (p : Phys) :
      Integrable (fun t => η.profile (t-p) * F t) volume :=
    hF.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (η.smooth.continuous.comp (continuous_id.sub continuous_const))
      (η.compact.comp_homeomorph (Homeomorph.subRight p))
  let W := fun (F : Phys → ℝ) (p : Phys) => ∫ t, η.profile (t-p) * F t
  have diff (F : Phys → ℝ) (hF : Continuous F) (p q : Phys) :
      (∫ t, F t * (η.profile (t-p)-η.profile (t-q))) = W F p - W F q := by
    simp only [mul_comm (F _), sub_mul, integral_sub (integ F hF p) (integ F hF q), W]
  have rel (p : Phys) : W ψ p = -(W φ p)-W k p := by
    dsimp only [W]
    simp_rw [split, mul_sub, mul_neg]
    have hi : Integrable (fun t => -(η.profile (t-p)*φ t)) volume := (integ φ hφ p).neg
    rw [integral_sub hi (integ k hk p), integral_neg]
  have self (p : Phys) : W k p = selfInteraction S B.green η (p-y) :=
    singleton_chart_probe S B.green_eq η y p
  change (∫ t, φ t * (η.profile (t-y)-η.profile (t-z))) +
    (selfInteraction S B.green η 0 - selfInteraction S B.green η (z-y)) =
    ∫ t, ψ t * (η.profile (t-z)-η.profile (t-y))
  rw [diff φ hφ, diff ψ hψ, rel z, rel y, self z, self y, sub_self]
  ring

/-- The same identity for the full Coulomb energy as a function of the position of electron `i`.
The energy of the other electrons cancels, because the old and the new smear have the same mass.
-/
theorem restoredMove_eq_smeared_coulomb_increment {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) (a : Fin 3 → ℝ) (y z : Phys)
    (tag : toCell (a + toCoord (Λ.supercell l hl) y) = (x i).1) :
    let S := Λ.supercell l hl
    let H := S.lift (fun q => coulomb M l hl B.green (moveTag x i q))
    let V := η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] H
    CubePartition.restoredMove η.profile (fullSmearChart B η x a) (selfInteraction S B.green η) y z =
      ∫ t, V (fromCoord S a + t) * (η.profile (t-z) - η.profile (t-y)) := by
  intro S H V
  rw [restoredMove_eq_smeared_tag_increment B η x i a y z tag]
  let ψ := B.taggedGreenPotential η.profile x i
  let C := V 0 - ψ 0
  have shift (t : Phys) : V t = ψ t + C := by
    have e := B.smeared_hamiltonian_increment η.smooth.continuous η.compact x i t 0
    change V t - V 0 = ψ t - ψ 0 at e
    dsimp only [C]; linarith
  let f (p : Phys) := fun t => η.profile (t-p)
  have hi (p) : Integrable (f p) volume :=
    (η.smooth.continuous.integrable_of_hasCompactSupport η.compact).comp_sub_right p
  have hψ : Continuous (fun t => ψ (fromCoord S a+t)) :=
    (B.smooth_taggedGreenPotential η.smooth η.compact x i).continuous.comp
      (continuous_const.add continuous_id)
  have hp (p : Phys) : Integrable (fun t => ψ (fromCoord S a+t) * f p t) volume :=
    hψ.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (η.smooth.continuous.comp (continuous_id.sub continuous_const))
      (η.compact.comp_homeomorph (Homeomorph.subRight p))
  have hm (p : Phys) : (∫ t, f p t) = 1 :=
    (integral_sub_right_eq_self (μ := volume) η.profile p).trans η.mass
  let δ := fun t => f z t - f y t
  have hd : Integrable δ volume := (hi z).sub (hi y)
  have hw : Integrable (fun t => ψ (fromCoord S a+t) * δ t) volume := by
    simpa only [δ, mul_sub, Pi.sub_def] using (hp z).sub (hp y)
  have zero : (∫ t, C * δ t) = 0 := by
    rw [integral_const_mul, show (∫ t, δ t) = 0 from
      (integral_sub (hi z) (hi y)).trans (by rw [hm, hm, sub_self]), mul_zero]
  change (∫ t, ψ (fromCoord S a+t) * δ t) = ∫ t, V (fromCoord S a+t) * δ t
  symm
  calc
    _ = ∫ t, ψ (fromCoord S a+t) * δ t + C*δ t := by
      apply integral_congr_ae
      filter_upwards with t
      rw [shift, add_mul]
    _ = _ := (integral_add hw (hd.const_mul C)).trans (by rw [zero, add_zero])

/-- The lift of a point of the torus to the neighbourhood of `a` projects to that point. -/
theorem chart_inputPoint (S : Lattice) (a : Fin 3 → ℝ) (x : Cell) :
    toCell (a + toCoord S (CubePartition.inputPoint S (toCell a) x)) = x := by
  let r : Fin 3 → ℝ := fun d => AddCircle.equivIco 1 (-(1/2)) (x d-toCell a d)
  change toCell (a + toCoord S (fromCoord S r)) = x
  rw [toCoord_fromCoord]
  funext d
  change ((a d + r d : ℝ) : UnitAddCircle) = x d
  rw [AddCircle.coe_add, show ((r d : ℝ) : UnitAddCircle) = x d - toCell a d from
    AddCircle.coe_equivIco]
  change toCell a d + (x d-toCell a d) = x d
  abel

/-- The identity `restoredMove_eq_smeared_coulomb_increment` at the present position of electron
`i`. -/
theorem shell_input_restoredMove_eq_smeared_coulomb_increment {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear)
    (x : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) (a : Fin 3 → ℝ) (z : Phys) :
    let S := Λ.supercell l hl
    let y := CubePartition.inputPoint S (toCell a) (x i).1
    let H := S.lift (fun q => coulomb M l hl B.green (moveTag x i q))
    let V := η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] H
    CubePartition.restoredMove η.profile (fullSmearChart B η x a) (selfInteraction S B.green η) y z =
      ∫ t, V (fromCoord S a + t) * (η.profile (t-z) - η.profile (t-y)) :=
  restoredMove_eq_smeared_coulomb_increment B η x i a _ z (chart_inputPoint _ a _)

/-- The potential of a list of smeared charges is the sum of the potentials of the single charges.
-/
theorem smearedPotential_sources (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (q : Cell) :
    smearedPotential S G η X q =
      (X.map fun p => p.1 * smearedPotential S G η [(1,0)] (q-p.2)).sum :=
  superpose S hG η X q

end ThermalCrystals.Interacting

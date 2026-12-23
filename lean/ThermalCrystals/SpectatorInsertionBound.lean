module

public import ThermalCrystals.SpectatorOccupiedLocalOrbital
public import ThermalCrystals.SpectatorGibbsOverlap
public import ThermalCrystals.SpectatorLocalOrbitalCollarMollifier
public import ThermalCrystals.SpectatorPatchCover

/-!
# The insertion bound from the high-transfer tail

The insertion bound for the Gibbs states `GibbsCell M β l hl` and the electrons with spin in a
set `T`. All electrons together are the case of both spins.

* A localized orbital of one spin has an occupation that is bounded below uniformly in the supercell, by `exists_uniform_localized_orbital`.
* The damping is `exp(-ε Σ_i c(x_i)^4)`, with a cutoff `c` of radius `2R`. It lowers the occupation by an amount that is bounded uniformly in the supercell.
* A function `w` that equals one on the ball of radius `R` has pairing one with every probability density supported there.
* The exchange term and the transfers of low energy are bounded by the mean of the density near the point `x`.

The transfers of high energy are bounded by the hypothesis `CollarDampedHighTransferTail`. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped InnerProductSpace ENNReal ContDiff
namespace ThermalCrystals.Interacting
open Spectator ClampedCopies


/-! ## Representatives of the points in one primitive cell -/

/-- Every point of `ℝ³` agrees, up to a lattice vector, with a point of a fixed compact set. -/
theorem exists_primitive_representative (Λ : Lattice) (x : Phys) :
    ∃ x' ∈ orbitalPrimitiveCentres Λ, toCell (toCoord Λ x') = toCell (toCoord Λ x) := by
  let z := toCell (toCoord Λ x)
  let r i : ℝ := AddCircle.equivIco 1 0 (z i)
  refine ⟨fromCoord Λ r, ⟨r, ⟨fun i => (AddCircle.equivIco 1 0 (z i)).2.1, fun i => ?_⟩, rfl⟩, ?_⟩
  · change (AddCircle.equivIco 1 0 (z i)).1 ≤ (1:ℝ)
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (z i)).2.2.le
  · rw [toCoord_fromCoord]
    funext i
    exact AddCircle.coe_equivIco

theorem densityAverageTest_congr (Λ : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η)
    {x x' : Phys} (e : toCell (toCoord Λ x') = toCell (toCoord Λ x)) {r : ℝ} (hr : 0 < r) :
    densityAverageTest Λ hη x' hr = densityAverageTest Λ hη x hr := by
  ext θ
  change periodizedSmear Λ (dilatedProfile η r) (toCell (toCoord Λ x') - θ) =
    periodizedSmear Λ (dilatedProfile η r) (toCell (toCoord Λ x) - θ)
  rw [e]

/-! ## The loss due to the damping -/

/-- The squared cutoff. The sum of its squares over the electrons is the damping exponent. -/
def collarDampingAmplitude (S : Lattice) {R : ℝ} (hR : 0 < R) : C(Cell × Fin 2, ℝ) :=
  ⟨fun t => collarField S hR t.1 ^ 2,
    ((continuous_of_isSmoothCell (collarField_smooth S hR)).comp continuous_fst).pow 2⟩

/-- The mean of the damping exponent `Σ_i c(x_i)^4` in the Gibbs state is bounded uniformly in the
supercell, because the density is periodic and the support of `c` meets a bounded number of
primitive cells. -/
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

/-! ## The hypothesis on the tail and the insertion bound -/

/-- **The high-transfer tail.** The part of the transfer that raises the energy by more than `E`,
tested against a probability density near a point of the window, is at most `D E^(-1/4)`. The
constant `D` depends on `R`, `ε`, `Kd` and the density `η`, but not on the supercell, the Gibbs
state, the orbital, the point or the radius of the probability density. The orbital has norm one
and one spin, is supported in the window, and `Kd` bounds its kinetic operator. -/
def CollarDampedHighTransferTail (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (Kd : ℝ) (η : Phys → ℝ) (hη : GreenSmear 1 η),
    ∃ D : ℝ, ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl)
      (pos : Cell → Phys) (hp : Measurable pos),
      (∀ θ, collarBump (mul_pos two_pos hR) (pos θ) =
        collarField (Λ.supercell l hl) (mul_pos two_pos hR) θ) →
      ∀ (s : Fin 2) (u : SpinOrbital (Λ.supercell l hl)) (hu : ‖u‖ = 1), modeSpin s u →
      (∀ᵐ t ∂spaceSpinMeasure (Λ.supercell l hl),
        t.1 ∉ greenProjection (Λ.supercell l hl) '' closedBall 0 R → u t = 0) →
      (∃ g : sectorMemH2 (Λ.supercell l hl) (oneElectron (Λ.supercell l hl) u),
        ‖kineticOrbital (Λ.supercell l hl) u g‖ ≤ Kd) →
      ∀ (x : Phys) (r : ℝ) (hr : 0 < r), ‖x‖ + r ≤ R → ∀ E ≥ (1:ℝ),
        ‖inner ℂ
          (B.dampedGibbsReplacement u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
            (amplitudeMode (Λ.supercell l hl) (spinMollifierAmplitude (Λ.supercell l hl) hη x hr s *
              spinMollifierAmplitude (Λ.supercell l hl) hη x hr s)))
          (highTransfer B.levels.energy E
            (B.dampedGibbsReplacement u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
              (collarOrbital (Λ.supercell l hl) hR s)))‖ ≤ D * E ^ (-(1/4:ℝ))

/-- For every mass `q₀ > 0` the insertion bound holds for the electrons with spin in `S`,
in all Gibbs cells where these electrons have mass at least `q₀` per primitive cell. -/
def InsertionBound (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (S : Finset (Fin 2)) : Prop :=
  ∀ q₀ > (0:ℝ), ∃ (η : Phys → ℝ) (hη : GreenSmear 1 η) (c A K D r₀ : ℝ),
    0 < c ∧ 0 ≤ A ∧ 0 < K ∧ 0 ≤ D ∧ 0 < r₀ ∧
    ∀ x : Phys, ∀ (r : ℝ) (hr : r ∈ Ioo 0 r₀), ∀ R ≥ (1:ℝ),
      ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
        q₀ ≤ (B.spinMeasure S).real univ →
        c ≤ (A + K*Real.exp (β*R/2)) *
          Real.sqrt (∫ θ, densityAverageTest Λ hη x hr.1 θ ∂B.spinMeasure S) + D*R^(-(1/4:ℝ))

/-- **The insertion bound for the electrons with spin in `T`**, from the high-transfer tail.
The enclosed-mass law of the Newton potential enters through the bound of the mean kinetic energy,
which gives the occupied orbital. -/
theorem insertionBound_of_highTransferTail {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (tail : CollarDampedHighTransferTail Λ M β)
    (T : Finset (Fin 2)) : InsertionBound Λ M β T := by
  intro q₀ hq
  obtain ⟨u0,hu0,ad,had,P,p,Rd,Kd,hp,bank⟩ := exists_uniform_localized_orbital M hβ T hq
  obtain ⟨R,hR,hRd,centres,fits⟩ := exists_collar_radius Λ Rd
  have h2R : 0 < 2*R := mul_pos two_pos hR
  obtain ⟨Cc,hCc,count⟩ := collar_damping_count M (β:=β) hR
  set ε := p/(4*(Cc+1)) with hεdef
  have hε : 0 < ε := by positivity
  set Wn := Real.sqrt (∫ x, (collarBump hR x)^2) with hWn
  have hWn0 : 0 ≤ Wn := Real.sqrt_nonneg _
  obtain ⟨η,_,hη,_,_⟩ := exists_flat_smear le_rfl one_pos
  obtain ⟨D,hD⟩ := tail R hR ε hε Kd η hη
  refine ⟨η, hη, p/2, Wn, Wn+1, |D|, 1, by positivity, hWn0, by positivity,
    abs_nonneg _, one_pos, ?_⟩
  intro x r hr E hE
  obtain ⟨x',hx',hxe⟩ := exists_primitive_representative Λ x
  have loc : ‖x'‖ + r ≤ R := by linarith [centres x' hx', hr.2]
  have large_l : ∀ᶠ l : ℕ in atTop, 2 ≤ l := eventually_ge_atTop 2
  filter_upwards [hD, fits, large_l] with l tailL fitL l2 hl B hm
  let S := Λ.supercell l hl
  let N := M.q*l^3
  have fit : 4*R < greenInjectivityRadius S := fitL hl
  have large : 2 ≤ N := by
    have hq : 1 ≤ M.q := M.q_pos
    have : 2 ≤ l^3 := le_trans l2 (Nat.le_self_pow (by norm_num) l)
    exact le_trans this (Nat.le_mul_of_pos_left _ hq)
  -- the occupied orbital
  obtain ⟨s,hsT,z,_,unit,occ,graph,vsupp,vae⟩ := bank l hl B hm
  set V := orbitalTranslate (localOrbital hu0 S had) (greenProjection S z) with hV
  set ud := orbitalSpinLift S s V with hud
  have unit' : ‖ud‖ = 1 := unit
  have hus : modeSpin s ud := by
    filter_upwards [vae] with q hq
    intro hs
    change ud q = 0
    rw [hq, ite_eq_right hs]
  have hsupp : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ greenProjection S '' closedBall 0 R → ud t = 0 := by
    filter_upwards [vae] with q hq
    intro out
    rw [hq]
    have : V q.1 = 0 := vsupp q.1 (fun h => out (image_mono (closedBall_subset_closedBall hRd) h))
    split_ifs <;> simp [this]
  -- the collar damping
  obtain ⟨pos,hpm,_,_,eval⟩ := collar_lift S (A := 4*R) (by positivity) fit
  let hb := collarBump h2R
  have hh : Measurable (hb : Phys → ℝ) := hb.continuous.measurable
  have profile : ∀ θ, hb (pos θ) = collarField S h2R θ := fun θ =>
    (eval _ (by simpa [show 2*(2*R) = 4*R by ring] using collarBump_support h2R) θ).symm
  let ca := collarDampingAmplitude S h2R
  have shape : ∀ t : Cell × Fin 2, ca t = hb (pos t.1) ^ 2 := fun t => by
    change collarField S h2R t.1 ^ 2 = _
    rw [profile]
  have loss := B.thermal_orbital_damping_loss large ca ud unit' hε.le hh hpm shape
  have cnt := count l hl B fit
  -- the mollifier and the ball where the damping weight is bounded below
  let aX := spinMollifierAmplitude S hη x' hr.1 s
  have unitX : ‖amplitudeMode S aX‖ = 1 := spinMollifierAmplitude_unit S hη x' hr.1 s
  let w := collarOrbital S hR s
  have hws : modeSpin s w := collarOrbital_spin S hR s
  obtain ⟨pair,pf0⟩ := collar_mollifier_pair S hR fit hη x' hr.1 loc s
  have pf : ∀ᵐ t ∂spaceSpinMeasure S, hb (pos t.1) ≠ 1 → amplitudeMode S (aX*aX) t = 0 := by
    filter_upwards [pf0] with t ht
    intro hne
    exact ht (by rw [← profile]; exact hne)
  have wnorm : ‖w‖ = Wn := collarOrbital_norm S hR (by linarith) s
  -- the three estimates
  have overlap := B.measured_overlap large s ud w unit' hus hws hε.le hh hpm aX unitX pair pf
  have low := B.measured_low_window ud unit' (fun n => sectorDamping S n hε.le hh hpm)
    (fun n => sectorDamping_norm_le S n hε.le hh hpm) aX unitX w E
  have high := tailL hl B pos hpm profile s ud unit' hus hsupp graph x' r hr.1 loc E hE
  have readout := B.spinMollifier_average_le hη x' hr.1 hsT
  rw [densityAverageTest_congr Λ hη hxe hr.1] at readout
  -- combine
  let 𝒯 := B.dampedGibbsReplacement ud unit' hε.le hh hpm
  let f := amplitudeMode S (aX*aX)
  let qq := ∫ q, ∑ i : Fin N, aX (q i)^2 ∂B.configurationLaw
  let zz := ∫ θ, densityAverageTest Λ hη x hr.1 θ ∂B.spinMeasure T
  let donor := ∑' j, canonicalGibbs B.levels j *
    dampedOrbitalSquare S ud unit' (fun n => sectorDamping S n hε.le hh hpm) (B.fermionKet j)
  have sq : Real.sqrt qq ≤ Real.sqrt zz := Real.sqrt_le_sqrt readout
  have sq0 : 0 ≤ Real.sqrt qq := Real.sqrt_nonneg _
  have donor_lb : p/2 ≤ donor := by
    have hloss : B.orbitalOccupation ud - 2*ε*Cc ≤ donor :=
      le_trans (by nlinarith [hε.le]) loss
    have : 2*ε*Cc ≤ p/2 := by
      rw [hεdef]
      have hC1 : 0 < Cc + 1 := by linarith
      rw [show 2*(p/(4*(Cc+1)))*Cc = (p/2)*(Cc/(Cc+1)) by field_simp; ring]
      have : Cc/(Cc+1) ≤ 1 := (div_le_one hC1).mpr (by linarith)
      nlinarith [hp.le]
    linarith
  have split : inner ℂ (𝒯 f) (𝒯 w) =
      inner ℂ (𝒯 f) (highTransfer B.levels.energy E (𝒯 w)) +
        inner ℂ (𝒯 f) (𝒯 w - highTransfer B.levels.energy E (𝒯 w)) := by
    rw [← inner_add_right]; congr 1; abel
  have high' : ‖inner ℂ (𝒯 f) (highTransfer B.levels.energy E (𝒯 w))‖ ≤ D * E ^ (-(1/4:ℝ)) := high
  have low' : ‖inner ℂ (𝒯 f) (𝒯 w - highTransfer B.levels.energy E (𝒯 w))‖ ≤
      Real.exp (β*E/2) * Real.sqrt qq * ‖w‖ := low
  have ov' : ‖inner ℂ (𝒯 f) (𝒯 w) - (donor : ℂ)‖ ≤ (Real.exp (-ε) * ‖w‖) * Real.sqrt qq := overlap
  have dabs : donor ≤ ‖(donor : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  have tri : ‖(donor : ℂ)‖ ≤ ‖inner ℂ (𝒯 f) (𝒯 w)‖ + ‖inner ℂ (𝒯 f) (𝒯 w) - (donor : ℂ)‖ := by
    have := norm_sub_le (inner ℂ (𝒯 f) (𝒯 w)) (inner ℂ (𝒯 f) (𝒯 w) - (donor : ℂ))
    simpa using this
  have tri2 : ‖inner ℂ (𝒯 f) (𝒯 w)‖ ≤ D * E ^ (-(1/4:ℝ)) + Real.exp (β*E/2) * Real.sqrt qq * ‖w‖ := by
    rw [split]; exact (norm_add_le _ _).trans (add_le_add high' low')
  have hexp : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE0 : 0 ≤ E ^ (-(1/4:ℝ)) := Real.rpow_nonneg (by linarith) _
  have hDabs : D * E ^ (-(1/4:ℝ)) ≤ |D| * E ^ (-(1/4:ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self D) hE0
  rw [wnorm] at tri2 ov'
  have hB0 : 0 ≤ Real.exp (β*E/2) := (Real.exp_pos _).le
  have e1 : (Real.exp (-ε) * Wn) * Real.sqrt qq ≤ Wn * Real.sqrt zz :=
    mul_le_mul (mul_le_of_le_one_left hWn0 hexp) sq sq0 hWn0
  have e2 : Real.exp (β*E/2) * Real.sqrt qq ≤ Real.exp (β*E/2) * Real.sqrt zz :=
    mul_le_mul_of_nonneg_left sq hB0
  have e3 := mul_le_mul_of_nonneg_right e2 hWn0
  show p/2 ≤ (Wn + (Wn+1) * Real.exp (β*E/2)) * Real.sqrt zz + |D| * E ^ (-(1/4:ℝ))
  linarith [donor_lb, dabs, tri, tri2, ov', e1, e2, e3, hDabs, mul_nonneg hB0 sq0]

end ThermalCrystals.Interacting

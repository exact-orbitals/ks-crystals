import ThermalCrystals.SharedCountTransfer
import ThermalCrystals.SharedCountTail
import ThermalCrystals.GibbsPreparedVariational
import ThermalCrystals.LocalBlobGatedWindow

/-!
# The local count tail of the physical Gibbs state from the replacement comparison

`SharedCountTransfer` proves the upper count transition from one abstract
transfer inequality. This file supplies its positive-temperature instance.

* `GibbsCell.ReplacementNetGain` is the comparison of the free energy of an
  assembled replacement trial (any normalized spectrum in the prescribed
  physical particle and spin sector) with that of the postselected Gibbs
  state, in the extended spectral sums of the canonical variational
  principle `GibbsCell.smooth_gate_vs_trial`.
* `GibbsCell.netGain_transfer` is the canonical variational principle
  `F(Gibbs) ≤ F(trial)` in the form of the abstract transfer inequality with
  entropy weight `1/β`.
* `ReplacementTrialComparison` is the *open* physical comparison: the net
  Coulomb energy and postselection entropy of the number- and spin-preserving
  replacement trial for the actual Gibbs state. It is a hypothesis of the
  theorems below, not an axiom, and it is not an external published result.
-/

noncomputable section
open MeasureTheory Set Metric Finset Filter
open scoped Classical ENNReal

namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate

/-- A cover of a ball by balls of a fixed fraction of its radius has a
multiplicity independent of the radius. -/
theorem projected_ball_tag_cover_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (m : ℕ) (_ : 0 < m), ∀ r > (0:ℝ), ∃ offset : Fin m → E, ∀ {Y : Type*} (π : E → Y)
      (z : E) {N : ℕ} (y : Fin N → Y),
      (Finset.univ.filter (fun i => y i ∈ π '' Metric.closedBall z (κ*r))).card ≤
        ∑ j, (Finset.univ.filter (fun i => y i ∈ π '' Metric.closedBall (z + offset j) r)).card := by
  obtain ⟨m, hm, off, cover⟩ := projected_ball_tag_cover (E := E) one_pos hκ
  refine ⟨m, hm, fun r hr => ⟨fun j => r • off j, ?_⟩⟩
  intro Y π z N y
  let φ := fun w : E => z + r • w
  have img (c : E) (ρ : ℝ) (hρ : 0 ≤ ρ) : φ '' closedBall c ρ = closedBall (z + r • c) (r*ρ) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      have e : z + r • w - (z + r • c) = r • (w - c) := by rw [smul_sub]; abel
      rw [e, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left hw hr.le
    · intro hx
      refine ⟨r⁻¹ • (x - z), ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm] at hx ⊢
        have e : r⁻¹ • (x - z) - c = r⁻¹ • (x - (z + r • c)) := by
          rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; abel
        rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        calc r⁻¹ * ‖x - (z + r • c)‖ ≤ r⁻¹ * (r*ρ) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)
          _ = ρ := by field_simp
      · change z + r • r⁻¹ • (x - z) = x
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  have h := cover (π ∘ φ) 0 y
  have e1 : (π ∘ φ) '' closedBall 0 κ = π '' closedBall z (κ*r) := by
    rw [image_comp, img 0 κ hκ, smul_zero, add_zero, mul_comm]
  have e2 (j : Fin m) : (π ∘ φ) '' closedBall (0 + off j) 1 = π '' closedBall (z + r • off j) r := by
    rw [zero_add, image_comp, img _ 1 zero_le_one, mul_one]
  simp only [e1, e2] at h
  exact h

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The accepted mass of a bounded gate is its squared integral. -/
theorem GibbsCell.gateMass_eq (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ)
    (hm : Measurable g) :
    ((B.radialGateLaw g) univ).toReal = ∫ x, (g x)^2 ∂B.configurationLaw := by
  rw [GibbsCell.radialGateLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hm.pow_const 2).aestronglyMeasurable).symm

/-- **The replacement comparison at one gate.** Some normalized spectrum
`(e,q)` in the prescribed physical sector (the assembled, number- and
spin-preserving replacement trial) has free energy below that of the
postselected Gibbs state by at least `gain`, in the extended spectral sums of
`GibbsCell.smooth_gate_vs_trial`: both energies are measured against the
actual eigensystem and canonical free energy, and both entropies are
spectral. The trial energy and the entropy of the postselected state are
finite. Only a positive gain is a constraint. -/
def GibbsCell.ReplacementNetGain (B : GibbsCell M β l hl) (g : GateKinetic.Rep (M.q*l^3))
    (hg : ∀ x, |g x| ≤ 1) (gain : ℝ) : Prop :=
  let H := SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)
  let T := B.radialSelectedOperator g g.continuous.measurable hg
  let F := canonicalFreeEnergy B.levels
  0 < gain → ∃ (ι : Type) (e : HilbertBasis ι ℂ H) (q : ι → ℝ),
    (∀ i, q i ∈ Icc (0:ℝ) 1) ∧ (∑' i, ENNReal.ofReal (q i)) = 1 ∧
    (∀ i, 0 < q i → e i ∈ B.trace.space _) ∧
    ∀ (κ : Type) (u : HilbertBasis κ ℂ H) (s : κ → ℝ),
      (∀ j, 0 ≤ s j ∧ T (u j) = (s j:ℂ) • u j) → (∑' j, ENNReal.ofReal (s j)) = 1 →
      ((∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (B.ψ j) (e i)‖^2 *
          (q i * (β*(B.levels.energy j-F))))) +
        ∑' j, ENNReal.ofReal (Real.negMulLog (s j))) ≠ ⊤ ∧
      ENNReal.ofReal (β*gain) + ((∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (B.ψ j) (e i)‖^2 *
          (q i * (β*(B.levels.energy j-F))))) +
        ∑' j, ENNReal.ofReal (Real.negMulLog (s j))) ≤
      ENNReal.ofReal β * (∑' j, ENNReal.ofReal ((B.levels.energy j-F) *
          (inner ℂ (B.ψ j) (T (B.ψ j))).re)) +
        ∑' i, ENNReal.ofReal (Real.negMulLog (q i))

/-- **Gibbs instance of the transfer inequality.** The canonical variational
principle turns a replacement net gain into the abstract transfer inequality
with entropy weight `1/β`. -/
theorem GibbsCell.netGain_transfer (B : GibbsCell M β l hl) (g : GateKinetic.Rep (M.q*l^3))
    (D : GateKinetic.Derivatives (Λ.supercell l hl) g) (hg : ∀ x, |g x| ≤ 1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ) = g x)
    (hp : (B.radialGateLaw g) univ ≠ 0) {gain : ℝ} (h : B.ReplacementNetGain g hg gain) :
    let p := ∫ x, (g x)^2 ∂B.configurationLaw
    p*gain ≤ (1/β)*Real.negMulLog p +
      (∑ i, ∑ a, ∫ x, (D.d i a x)^2 ∂B.configurationLaw)/2 := by
  intro p
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  have kin0' : 0 ≤ (∑ i, ∑ a, ∫ x, (D.d i a x)^2 ∂B.configurationLaw) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
  by_cases hgain0 : gain ≤ 0
  · have p0 : 0 ≤ p := integral_nonneg fun x => sq_nonneg _
    have p1 : p ≤ 1 := by
      change (∫ x, (g x)^2 ∂B.configurationLaw) ≤ 1
      rw [← B.gateMass_eq g g.continuous.measurable]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one ((B.radialGateLaw_le hg univ).trans (by simp))
    have := Real.negMulLog_nonneg p0 p1
    have : p*gain ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p0 hgain0
    have : 0 ≤ 1/β*Real.negMulLog p := by positivity
    linarith
  obtain ⟨ι, e, q, hq, mass, mem, comp⟩ := h (lt_of_not_ge hgain0)
  obtain ⟨κ, u, s, hs, one, ineq⟩ := B.smooth_gate_vs_trial g D hg symm hp e q hq mass mem
  obtain ⟨fin, cmp⟩ := comp κ u s hs one
  set p' := ((B.radialGateLaw g) univ).toReal with hp'
  have pe : p' = p := B.gateMass_eq g g.continuous.measurable
  have finite : (B.radialGateLaw g) univ ≠ ⊤ :=
    ((B.radialGateLaw_le hg univ).trans_lt (measure_lt_top _ _)).ne
  have ppos : 0 < p' := ENNReal.toReal_pos hp finite
  have ple : p' ≤ 1 := by
    have h1 := B.radialGateLaw_le hg univ
    rw [hp']
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (h1.trans (by simp))
  set kin := ∑ i, ∑ a, ∫ x, (D.d i a x)^2 ∂B.configurationLaw
  have kin0 : 0 ≤ kin := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
    integral_nonneg fun x => sq_nonneg _
  set X := (∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (B.ψ j) (e i)‖^2 *
      (q i * (β*(B.levels.energy j-canonicalFreeEnergy B.levels))))) +
    ∑' j, ENNReal.ofReal (Real.negMulLog (s j))
  have chain : ENNReal.ofReal (β*gain) + X ≤
      (ENNReal.ofReal (-Real.log p') + ENNReal.ofReal (β*(kin/(2*p')))) + X := by
    refine cmp.trans (ineq.trans (le_of_eq ?_))
    simp only [X]
    ring
  have core := ENNReal.le_of_add_le_add_right fin chain
  have logNonneg : 0 ≤ -Real.log p' := neg_nonneg.mpr (Real.log_nonpos ppos.le ple)
  rw [← ENNReal.ofReal_add logNonneg (by positivity)] at core
  have real : β*gain ≤ -Real.log p' + β*(kin/(2*p')) := by
    by_cases hgain : β*gain ≤ 0
    · exact hgain.trans (by positivity)
    · exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp core
  rw [← pe]
  have e1 : p'*gain = (p'/β)*(β*gain) := by field_simp
  rw [e1, Real.negMulLog_def]
  calc (p'/β)*(β*gain) ≤ (p'/β)*(-Real.log p' + β*(kin/(2*p'))) :=
        mul_le_mul_of_nonneg_left real (by positivity)
    _ = 1/β*(-p'*Real.log p') + kin/2 := by field_simp

/-- **The open replacement comparison** for a fixed neutral motif and inverse
temperature, with shell factor `W` and crowded-core gain `c₂`. For every cap
ratio `A` there is a kinetic constant `C₁` (fixed before the core radius) and
for every core radius `r` a lower-order constant `C₂`, such that for every
finite physical Gibbs state admitting the window, every centre, threshold
`K ≥ 4` and collar radius `t` of the window, in every supercell beyond a size
`L₀` fixed with the core radius, the replacement trial has net
gain per accepted mass `c₂ K² (p - low)/(r p) - C₁ K²/r² - C₂ K^(3/2)`.
Here `p` is the accepted mass of the physical gate with outer cap `A K` and
`low` its part with at most `K/2` tags in the core ball of radius `2r`.

This is the comparison of the net Coulomb energy and postselection entropy of
the assembled, number- and spin-preserving replacement trial with the
original Gibbs state, compared in the true sector. It
is the remaining scientific input of the count tail; it is *not* proved here. -/
def ReplacementTrialComparison (M : NeutralMotif Λ) (β W c₂ : ℝ) : Prop :=
  ∀ A > (0:ℝ), ∃ C₁ ≥ (0:ℝ), ∀ (r : ℝ) (hr : 0 < r), ∃ C₂ ≥ (0:ℝ), ∃ L₀ : ℕ,
    ∀ {l : ℕ} {hl : 1 ≤ l}, L₀ ≤ l → ∀ (B : GibbsCell M β l hl) (z : Phys) (K : ℝ) (hK : 4 ≤ K),
      2*((2*W+2)*r+3*r) < greenInjectivityRadius (Λ.supercell l hl) →
      ∀ (ha : 0 < (2*W+2)*r+3*r), ∀ t ∈ Icc ((2*W+2)*r) ((2*W+2)*r+r), ∀ ht : 2*r < t,
        let S := Λ.supercell l hl
        let ℓ := r/(32*(1+A*K)*(1+∫ s, collarProfile s))
        let f := gate (N := M.q*l^3) K (1/4) (A*K) (physicalCountProfile S z hr)
          (physicalCountProfile S z ha) (physicalCollarProfile S z ℓ hr ht)
        let p := ∫ x, (f x)^2 ∂B.configurationLaw
        let low := ∫ x in {x : SectorConfig (M.q*l^3) | taggedCount (radialCoreBall S z (2*r)) x ≤ K / 2},
          (f x)^2 ∂B.configurationLaw
        (B.radialGateLaw f) univ ≠ 0 →
        B.ReplacementNetGain f (abs_le_one (by linarith) _ _ _)
          ((c₂*K^2*(p - low)/r - p*(C₁*K^2/r^2 + C₂*K^(3/2:ℝ)))/p)


/-- A configuration event requiring at least `K` tags has no mass once `K`
exceeds the particle number. Below a fixed level, any event is paid by a
large enough exponential prefactor. -/
theorem small_threshold_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) {K K₂ c s : ℝ} (hK : 0 ≤ K) (hKK : K ≤ K₂) (hc : 0 ≤ c)
    (hs : 0 ≤ s) :
    μ.real A ≤ Real.exp (c*K₂^s) * Real.exp (-c*K^s) := by
  rw [← Real.exp_add]
  have h1 : K^s ≤ K₂^s := Real.rpow_le_rpow hK hKK hs
  have h2 : 0 ≤ c*K₂^s + -c*K^s := by nlinarith
  exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr h2)

/-- **Small supercells and small thresholds.** A capped-event bound proved
for supercells beyond `L₀` admitting the window and thresholds beyond `K₁`
extends to every physical Gibbs state and every `K ≥ 4`, at the price of a
larger exponential prefactor: below these sizes the particle number, hence
the threshold, is bounded. -/
theorem gibbs_capped_of_large {W A r Cu Bu cu K₁ : ℝ} {L₀ : ℕ} (hr : 0 < r) (hCu : 0 ≤ Cu)
    (hBu : 0 ≤ Bu) (hcu : 0 < cu)
    (main : ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys) (K : ℝ), L₀ ≤ l → K₁ ≤ K →
      4 ≤ K → 2*((2*W+2)*r+3*r) < greenInjectivityRadius (Λ.supercell l hl) →
      state.configurationLaw.real {x | K ≤ taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r) x ∧
          taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z (2*((2*W+2)*r+3*r))) x ≤ A*K} ≤
        Cu / K^(3:ℕ) * state.configurationLaw.real
          {x | A*K ≤ taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z (2*((2*W+2)*r+3*r))) x} +
        Bu * Real.exp (-cu * K^(5/4:ℝ))) :
    ∃ Bc ≥ (0:ℝ), ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys) (K : ℝ), 4 ≤ K →
        let S := Λ.supercell l hl
        let small := taggedCount (N := M.q*l^3) (radialCoreBall S z r)
        let large := taggedCount (N := M.q*l^3) (radialCoreBall S z (2*((2*W+2)*r+3*r)))
        state.configurationLaw.real {x | K ≤ small x ∧ large x ≤ A*K} ≤
          Cu / K^(3:ℕ) * state.configurationLaw.real {x | A*K ≤ large x} +
            Bc * Real.exp (-cu * K^(5/4:ℝ)) := by
  let a2 := 2*((2*W+2)*r+3*r)
  let inj := greenInjectivityRadius Λ
  have injPos : 0 < inj := (greenInjectivityRadius_spec Λ).1
  let N₀ := (M.q:ℝ) * (max (a2/inj) L₀)^3
  let K₂ := max K₁ N₀
  refine ⟨max Bu (Real.exp (cu*K₂^(5/4:ℝ))), le_max_of_le_left hBu, ?_⟩
  intro l hl state z K hK S small large
  let ν := state.configurationLaw
  have K0 : 0 ≤ K := by linarith
  have rest : 0 ≤ Cu / K^(3:ℕ) * ν.real {x | A*K ≤ large x} := by positivity
  have weak : Bu * Real.exp (-cu * K^(5/4:ℝ)) ≤
      max Bu (Real.exp (cu*K₂^(5/4:ℝ))) * Real.exp (-cu * K^(5/4:ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  have triv (hKK : K ≤ K₂) (E : Set (SectorConfig (M.q*l^3))) : ν.real E ≤
      Cu / K^(3:ℕ) * ν.real {x | A*K ≤ large x} +
        max Bu (Real.exp (cu*K₂^(5/4:ℝ))) * Real.exp (-cu * K^(5/4:ℝ)) := by
    have h := small_threshold_bound ν E K0 hKK hcu.le (by norm_num : (0:ℝ) ≤ 5/4)
    have h2 : Real.exp (cu*K₂^(5/4:ℝ)) * Real.exp (-cu * K^(5/4:ℝ)) ≤
        max Bu (Real.exp (cu*K₂^(5/4:ℝ))) * Real.exp (-cu * K^(5/4:ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    linarith
  by_cases fitL : a2 < greenInjectivityRadius S ∧ L₀ ≤ l
  · obtain ⟨fit, lbig⟩ := fitL
    by_cases big : K₁ ≤ K
    · have h := main state z K lbig big hK fit
      exact h.trans (by linarith)
    · exact triv ((le_of_not_ge big).trans (le_max_left _ _)) _
  · have scale := BlobBudget.window_supercell_injectivity Λ l hl
    have lsmall : (l:ℝ) ≤ max (a2/inj) L₀ := by
      by_cases fit : a2 < greenInjectivityRadius S
      · have : l < L₀ := lt_of_not_ge (fun h => fitL ⟨fit, h⟩)
        exact le_max_of_le_right (by exact_mod_cast this.le)
      · apply le_max_of_le_left
        rw [le_div_iff₀ injPos]
        have : ¬ a2 < (l:ℝ)*inj := by rw [← scale]; exact fit
        linarith
    have count (x : SectorConfig (M.q*l^3)) : small x ≤ N₀ := by
      have h1 : small x ≤ ((M.q*l^3 : ℕ) : ℝ) := by
        change (((Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S z r)).card : ℕ) : ℝ) ≤ _
        exact_mod_cast (show (Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S z r)).card ≤ M.q*l^3 by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (M.q*l^3))) (fun i => (x i).1 ∈ radialCoreBall S z r))
      have h2 : ((M.q*l^3 : ℕ) : ℝ) ≤ N₀ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) lsmall 3) (Nat.cast_nonneg _)
      exact h1.trans h2
    by_cases low : K ≤ N₀
    · exact triv (low.trans (le_max_right _ _)) _
    · have empty : {x | K ≤ small x ∧ large x ≤ A*K} = (∅ : Set (SectorConfig (M.q*l^3))) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact low (hx.1.trans (count x))
      rw [empty, measureReal_empty]
      positivity

/-- The capped-event comparison for every physical Gibbs state, for every
cap ratio and every large core radius: the hypothesis of the local count
moment. -/
def GibbsUpperTransition (M : NeutralMotif Λ) (β W : ℝ) : Prop :=
  ∀ A > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ r ≥ r₀, ∃ C ≥ (0:ℝ), ∃ Bc ≥ (0:ℝ), ∃ c > (0:ℝ),
    ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys) (K : ℝ), 4 ≤ K →
      let S := Λ.supercell l hl
      let small := taggedCount (N := M.q*l^3) (radialCoreBall S z r)
      let large := taggedCount (N := M.q*l^3) (radialCoreBall S z (2*((2*W+2)*r+3*r)))
      state.configurationLaw.real {x | K ≤ small x ∧ large x ≤ A*K} ≤
        C / K^(3:ℕ) * state.configurationLaw.real {x | A*K ≤ large x} +
          Bc * Real.exp (-c * K^(5/4:ℝ))

/-- **Uniform exponential local count moment from the capped-event
comparison.** -/
theorem gibbs_count_exp_moment_of_upper {W : ℝ} (hW : 0 < W) (upper : GibbsUpperTransition M β W) :
    ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ),
      ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys),
        let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
        (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
        (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
          D / (1 - Real.exp (-c / 2)) := by
  let κ := 2*((2*W+2)+3)
  have hκ : 0 ≤ κ := by positivity
  obtain ⟨m, hm, cover⟩ := projected_ball_tag_cover_scaled (E := Phys) hκ
  have hA : (0:ℝ) < (m:ℝ)*2 := by positivity
  obtain ⟨r, hr, trans⟩ := upper _ hA
  have rpos := hr
  obtain ⟨C, hC, Bc, hBc, c, hc, gate⟩ := trans r le_rfl
  obtain ⟨D, hD, estimate⟩ := local_count_exp_moment_of_upper_transition hm
    (s := 5/4) (by norm_num) (scale := 2) (by norm_num) hC hBc hc (K₀ := 4) (by norm_num)
  refine ⟨r, rpos, c, hc, D, hD, ?_⟩
  intro l hl state z small
  let S := Λ.supercell l hl
  let large := fun z => taggedCount (N := M.q*l^3) (radialCoreBall S z (2*((2*W+2)*r+3*r)))
  let X (z : Phys) (x : Fin (M.q*l^3) → Cell × Fin 2) :=
    (Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S z r)).card
  have meas (z : Phys) : Measurable (X z) := by
    have h := (measurable_taggedCount (N := M.q*l^3) (measurableSet_radialCoreBall S z r)).nat_floor
    change Measurable (fun x => ⌊((X z x : ℕ) : ℝ)⌋₊) at h
    simpa using h
  apply estimate state.configurationLaw X large (M.q*l^3) meas
  · intro z x
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le (Finset.univ : Finset (Fin (M.q*l^3))) (fun i => (x i).1 ∈ radialCoreBall S z r)
  · intro z
    obtain ⟨offset, hoff⟩ := cover r rpos
    refine ⟨fun j => z + offset j, ?_⟩
    intro x
    have h := hoff (fun v => toCell (toCoord S v)) z (fun i => (x i).1)
    have e : 2*((2*W+2)*r+3*r) = κ*r := by ring
    change ((Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S z (2*((2*W+2)*r+3*r)))).card : ℝ) ≤
      ∑ j, ((Finset.univ.filter (fun i => (x i).1 ∈ radialCoreBall S (z + offset j) r)).card : ℝ)
    rw [e]
    exact_mod_cast h
  · intro z K hK
    have h := gate state z K hK
    have e : (m:ℝ)*2*K = (m:ℝ)*(2*K) := by ring
    simp only [e] at h
    exact h

end ThermalCrystals.PhysicalBoundary

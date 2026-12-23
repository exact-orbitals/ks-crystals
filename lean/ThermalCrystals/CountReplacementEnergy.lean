module

public import ThermalCrystals.CountReplacement
public import ThermalCrystals.CountReplacementCoulomb
public import ThermalCrystals.CountCoreGain
public import ThermalCrystals.GreenFunctionSplit

/-! # The free-energy gain of the trial from its estimates

A window consists of a Gibbs state, a ball, a count `K` and a cutoff. A trial in the window has a
normalized spectrum and smeared charges that replace the inside electrons. Its energy, the kinetic
energy of the new orbitals, the loss of nuclear attraction, the self energy and the entropy are
each estimated separately. Together with the gain of the pairs in the inner ball these estimates
bound the free energy of the trial below that of the postselected state. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal

namespace ThermalCrystals.Interacting
open RadialCountCutoff Crowding

variable {Λ : Lattice}

/-! ### Windows and trials -/

/-- A window: the ratio `A` of the counts, the radius `r` of the inner ball, the supercell and its
Gibbs state, the centre `z`, the count `K`, the radius `t` of the ball, and the cutoff. The balls
fit in the supercell. -/
structure CountWindow (M : NeutralMotif Λ) (β W : ℝ) where
  A : ℝ
  r : ℝ
  l : ℕ
  hl : 1 ≤ l
  B : GibbsCell M β l hl
  z : Phys
  K : ℝ
  t : ℝ
  hA : 0 < A
  hr : 0 < r
  hK : 4 ≤ K
  ha : 0 < (2*W+2)*r+3*r
  ht : t ∈ Icc ((2*W+2)*r) ((2*W+2)*r+r)
  ht2 : 2*r < t
  fit : 2*((2*W+2)*r+3*r) < greenInjectivityRadius (Λ.supercell l hl)
  /-- The cutoff. -/
  cutoff : SmoothMultiplier.Rep (M.q*l^3)
  cutoff_le : ∀ x, |cutoff x| ≤ 1

namespace CountWindow
variable {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W)

/-- The lattice of the supercell. -/
abbrev S : Lattice := Λ.supercell D.l D.hl
/-- The number of electrons. -/
abbrev N : ℕ := M.q*D.l^3
/-- The law of the configurations in the Gibbs state. -/
abbrev ν : Measure (SectorConfig D.N) := D.B.configurationLaw

/-- The product of the three factors of the cutoff. -/
def productCutoff : SmoothMultiplier.Rep D.N :=
  RadialCountCutoff.cutoff (N := D.N) D.K (1/4) (D.A*D.K) (countProfile_cartesian D.S D.z D.hr)
    (countProfile_cartesian D.S D.z D.ha)
    (collarProfile_cartesian D.S D.z (D.r/(32*(1+D.A*D.K)*(1+∫ s, collarProfile s))) D.hr D.ht2)

/-- The postselected mass. -/
def p : ℝ := ∫ x, (D.cutoff x)^2 ∂D.ν

/-- The labels of the electrons in the ball of radius `t`, which are replaced. -/
def inside (x : SectorConfig D.N) : Finset (Fin D.N) := radialCoreLabels (torusBall D.S D.z D.t) x

/-- The labels of the electrons in the inner ball of radius `2r`. -/
def core (x : SectorConfig D.N) : Finset (Fin D.N) := radialCoreLabels (torusBall D.S D.z (2*D.r)) x

theorem core_subset_inside (x : SectorConfig D.N) : D.core x ⊆ D.inside x := by
  intro i hi
  simp only [core, inside, radialCoreLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Set.image_mono (Metric.closedBall_subset_closedBall D.ht2.le) hi

/-- The postselected operator. -/
def T := D.B.radialSelectedOperator D.cutoff D.cutoff.continuous.measurable D.cutoff_le

/-- The `n`-th eigenfunction times the cutoff of the window. -/
abbrev level (n : ℕ) : SpaceSpinL2 D.S D.N :=
  D.B.radialTruncatedEigenfunction D.cutoff D.cutoff.continuous.measurable D.cutoff_le n

/-- The kinetic energy of the inside electrons in the `n`-th eigenfunction times the cutoff. -/
def levelInsideKinetic (n : ℕ) : ℝ :=
  (1/2:ℝ) * ∑ i : Fin D.N, ∑ j : Fin 3,
    ∫ x, (torusBall D.S D.z D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
      ‖sectorGradient D.S (D.level n) i j x‖^2 ∂fermionConfigMeasure D.S D.N

theorem levelInsideKinetic_nonneg (n : ℕ) : 0 ≤ D.levelInsideKinetic n :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun x => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (sq_nonneg _))

/-- The sum of the energies `levelInsideKinetic` with the Gibbs weights, without division by
`p`. -/
def insideKinetic : ℝ := ∑' n, canonicalGibbs D.B.levels n * D.levelInsideKinetic n

/-- The energy of the postselected state relative to the free energy of the Gibbs state, times
`β`. -/
def postEnergy : ℝ≥0∞ :=
  ENNReal.ofReal β * ∑' j, ENNReal.ofReal ((D.B.levels.energy j - canonicalFreeEnergy D.B.levels) *
    (inner ℂ (D.B.ψ j) (D.T (D.B.ψ j))).re)

end CountWindow

/-- A trial in a window: a normalized spectrum on the antisymmetric sector, the profiles and radii
of the smeared charges, which may depend on the configuration, and a bound of the kinetic energy
of the new inside orbitals. -/
structure ReplacementTrial {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W) where
  ι : Type
  e : HilbertBasis ι ℂ (SpaceSpinL2 D.S D.N)
  q : ι → ℝ
  range : ∀ i, q i ∈ Icc (0:ℝ) 1
  mass : (∑' i, ENNReal.ofReal (q i)) = 1
  sector : ∀ i, 0 < q i → e i ∈ D.B.trace.space D.S
  profile : SectorConfig D.N → Fin D.N → Phys → ℝ
  radius : SectorConfig D.N → Fin D.N → ℝ
  smear : ∀ x, ∀ i ∈ D.inside x, GreenSmear (radius x i) (profile x i)
  bumpKinetic : ℝ

namespace ReplacementTrial
variable {M : NeutralMotif Λ} {β W : ℝ} {D : CountWindow M β W} (tr : ReplacementTrial D)

/-- The energy of the trial relative to the free energy of the Gibbs state, times `β`. -/
def energy : ℝ≥0∞ :=
  ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (D.B.ψ j) (tr.e i)‖^2 *
    (tr.q i * (β*(D.B.levels.energy j - canonicalFreeEnergy D.B.levels))))

/-- The change of the classical Coulomb energy, times the squared cutoff. -/
def coulomb (x : SectorConfig D.N) : ℝ :=
  (D.cutoff x)^2 * bumpCoulombChange M D.l D.hl D.B.green (D.inside x) (tr.profile x) x

/-- The loss of nuclear attraction, times the squared cutoff. -/
def nuclear (x : SectorConfig D.N) : ℝ :=
  (D.cutoff x)^2 * nuclearShortLoss M D.l D.hl (D.inside x) (tr.profile x) x

/-- The self energy of the smeared charges, times the squared cutoff. -/
def self (x : SectorConfig D.N) : ℝ :=
  (D.cutoff x)^2 * bumpSelfEnergy M D.l D.hl D.B.green (D.inside x) (tr.profile x)

end ReplacementTrial

/-- The entropy `-∑_j s_j log s_j` of a spectrum, in `[0, ∞]`. -/
def spectralEntropy {κ : Type} (s : κ → ℝ) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (Real.negMulLog (s j))

section Estimates
variable {M : NeutralMotif Λ} {β W : ℝ}

/-- **The energy estimate.** The energies of the trial and of the postselected state are finite.
The energy of the trial exceeds that of the postselected state by at most the change of the
classical Coulomb energy, minus the kinetic energy of the inside electrons, plus that of the new
inside orbitals, plus an error of order `K^{3/2}`. -/
def EnergyBoundAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cE : ℝ) : Prop :=
  (D.B.truncatedLaw D.cutoff) univ ≠ 0 →
    tr.energy ≠ ⊤ ∧ D.postEnergy ≠ ⊤ ∧ Integrable tr.coulomb D.ν ∧
    tr.energy.toReal ≤ D.postEnergy.toReal + β/D.p * ((∫ x, tr.coulomb x ∂D.ν) -
      D.insideKinetic + tr.bumpKinetic + cE * D.K^(3/2:ℝ) * D.p)

/-- The kinetic energy of the new inside orbitals is at most `c K²/r²` times the postselected
mass. -/
def KineticEstimateAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cK : ℝ) : Prop :=
  tr.bumpKinetic ≤ cK * D.K^2/D.r^2 * D.p

/-- The Hardy estimate: the loss of nuclear attraction is at most half of the kinetic energy of
the inside electrons plus `c K p`. -/
def HardyEstimateAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cH : ℝ) : Prop :=
  Integrable tr.nuclear D.ν ∧ (∫ x, tr.nuclear x ∂D.ν) ≤ D.insideKinetic/2 + cH * D.K * D.p

/-- The self energy of the smeared charges is at most `c K^{3/2} p`. -/
def SelfEnergyEstimateAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cs : ℝ) : Prop :=
  Integrable tr.self D.ν ∧ (∫ x, tr.self x ∂D.ν) ≤ cs * D.K^(3/2:ℝ) * D.p

/-- The entropy of the postselected state exceeds that of the trial by at most half of the kinetic
energy of the inside electrons plus `c K p`, times `β / p`. -/
def EntropyEstimateAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cS : ℝ) : Prop :=
  (D.B.truncatedLaw D.cutoff) univ ≠ 0 →
    ∀ (κ : Type) (u : HilbertBasis κ ℂ (SpaceSpinL2 D.S D.N)) (s : κ → ℝ),
      (∀ j, 0 ≤ s j ∧ D.T (u j) = (s j:ℂ) • u j) → (∑' j, ENNReal.ofReal (s j)) = 1 →
      spectralEntropy s ≠ ⊤ ∧ spectralEntropy tr.q ≠ ⊤ ∧
      (spectralEntropy s).toReal ≤ (spectralEntropy tr.q).toReal +
        β/D.p * (D.insideKinetic/2 + cS * D.K * D.p)

end Estimates

private theorem coef_le {c X : ℝ} (hX : 0 ≤ X) : c * X ≤ max 0 c * X :=
  mul_le_mul_of_nonneg_right (le_max_right 0 c) hX

private theorem coef_le_of_le {c X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) : c * X ≤ max 0 c * Y :=
  (coef_le hX).trans (mul_le_mul_of_nonneg_left hXY (le_max_left _ _))

/-- For finite energies and entropies, the free-energy gain follows from the inequality of real
numbers. -/
theorem netGain_of_real {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W)
    (tr : ReplacementTrial D) (gain : ℝ) (hβ : 0 < β)
    (h : ∀ (κ : Type) (u : HilbertBasis κ ℂ (SpaceSpinL2 D.S D.N)) (s : κ → ℝ),
      (∀ j, 0 ≤ s j ∧ D.T (u j) = (s j:ℂ) • u j) → (∑' j, ENNReal.ofReal (s j)) = 1 →
      tr.energy ≠ ⊤ ∧ D.postEnergy ≠ ⊤ ∧ spectralEntropy s ≠ ⊤ ∧ spectralEntropy tr.q ≠ ⊤ ∧
      β*gain + tr.energy.toReal + (spectralEntropy s).toReal ≤
        D.postEnergy.toReal + (spectralEntropy tr.q).toReal) :
    D.B.ReplacementNetGain D.cutoff D.cutoff_le gain := by
  intro gpos
  refine ⟨tr.ι, tr.e, tr.q, tr.range, tr.mass, tr.sector, ?_⟩
  intro κ u s hs one
  obtain ⟨f1, f2, f3, f4, ineq⟩ := h κ u s hs one
  change tr.energy + spectralEntropy s ≠ ⊤ ∧
    ENNReal.ofReal (β*gain) + (tr.energy + spectralEntropy s) ≤ D.postEnergy + spectralEntropy tr.q
  refine ⟨ENNReal.add_ne_top.mpr ⟨f1, f3⟩, ?_⟩
  rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal f2, ← ENNReal.ofReal_toReal f3,
    ← ENNReal.ofReal_toReal f4, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  rw [← ENNReal.ofReal_add (mul_pos hβ gpos).le (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The free-energy gain in one window.** The five estimates and the gain `K² (p - X) / (256 r)`
of the pairs in the inner ball bound the free energy of the trial below that of the postselected
state. -/
theorem netGain_of_window {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W)
    (tr : ReplacementTrial D) (X cE cK cH cs cS : ℝ) (hp' : (D.B.truncatedLaw D.cutoff) univ ≠ 0)
    (readout : EnergyBoundAt D tr cE) (blobK : KineticEstimateAt D tr cK) (hardy : HardyEstimateAt D tr cH)
    (selfB : SelfEnergyEstimateAt D tr cs) (entropy : EntropyEstimateAt D tr cS)
    (hX : (∫ x, tr.coulomb x ∂D.ν) ≤ (∫ x, tr.nuclear x ∂D.ν) + (∫ x, tr.self x ∂D.ν) -
      D.K^2/(256*D.r)*(D.p - X)) :
    D.B.ReplacementNetGain D.cutoff D.cutoff_le
      ((1/256*D.K^2*(D.p - X)/D.r - D.p*(max 0 cK*D.K^2/D.r^2 +
        (max 0 cE + max 0 cH + max 0 cs + max 0 cS)*D.K^(3/2:ℝ)))/D.p) := by
  set K := D.K
  set r := D.r
  set C₂ := max 0 cE + max 0 cH + max 0 cs + max 0 cS
  have hr := D.hr
  have hK := D.hK
  have hβ : 0 < β := D.B.temperature ▸ D.B.levels.beta_pos
  have K1 : 1 ≤ K := by linarith
  have hK32 : K ≤ K^(3/2:ℝ) := by
    calc K = K^(1:ℝ) := (Real.rpow_one K).symm
      _ ≤ K^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le K1 (by norm_num)
  have Kpos : 0 < K := by linarith
  have pe : ((D.B.truncatedLaw D.cutoff) univ).toReal = D.p := D.B.cutoffMass_eq _ D.cutoff.continuous.measurable
  have finite : (D.B.truncatedLaw D.cutoff) univ ≠ ⊤ :=
    ((D.B.truncatedLaw_le D.cutoff_le univ).trans_lt (measure_lt_top _ _)).ne
  have ppos : 0 < D.p := pe ▸ ENNReal.toReal_pos hp' finite
  obtain ⟨fE, fP, iC, eR⟩ := readout hp'
  obtain ⟨iN, bN⟩ := hardy
  obtain ⟨iS, bS⟩ := selfB
  let a := K^2/(256*r)
  apply netGain_of_real D tr _ hβ
  intro κ u s hs one
  obtain ⟨fS, fQ, eS⟩ := entropy hp' κ u s hs one
  refine ⟨fE, fP, fS, fQ, ?_⟩
  set Q := β/D.p with hQ
  have Q0 : 0 ≤ Q := by positivity
  have Qp : Q*D.p = β := by rw [hQ]; field_simp
  set k := D.insideKinetic
  set Xc := ∫ x, tr.coulomb x ∂D.ν
  set Nn := ∫ x, tr.nuclear x ∂D.ν
  set Sf := ∫ x, tr.self x ∂D.ν
  set K32 := K^(3/2:ℝ)
  have K320 : 0 ≤ K32 := by positivity
  have gainEq : β*((1/256*K^2*(D.p - X)/r - D.p*(max 0 cK*K^2/r^2 + C₂*K32))/D.p) =
      Q*(a*(D.p - X)) - β*(max 0 cK*K^2/r^2 + C₂*K32) := by
    simp only [a, hQ]; field_simp
  have KpK : K*D.p ≤ K32*D.p := mul_le_mul_of_nonneg_right hK32 ppos.le
  have c1 := coef_le (c := cK) (show 0 ≤ K^2/r^2*D.p by positivity)
  have cE' := coef_le (c := cE) (mul_nonneg K320 ppos.le)
  have cS' := coef_le (c := cs) (mul_nonneg K320 ppos.le)
  have cH' := coef_le_of_le (c := cH) (mul_nonneg Kpos.le ppos.le) KpK
  have cT := coef_le_of_le (c := cS) (mul_nonneg Kpos.le ppos.le) KpK
  have eR' : tr.energy.toReal ≤ D.postEnergy.toReal + Q * (Xc - k + tr.bumpKinetic + cE * (K32 * D.p)) := by
    have h := eR; rw [mul_assoc cE] at h; exact h
  have bN' : Nn ≤ k/2 + cH * (K * D.p) := by
    have h := bN; rw [mul_assoc cH] at h; exact h
  have bS' : Sf ≤ cs * (K32 * D.p) := by
    have h := bS; rw [mul_assoc cs] at h; exact h
  have bK' : tr.bumpKinetic ≤ cK * (K^2/r^2*D.p) := by
    calc tr.bumpKinetic ≤ cK * K^2/r^2 * D.p := blobK
      _ = cK * (K^2/r^2*D.p) := by ring
  have eS' : (spectralEntropy s).toReal ≤ (spectralEntropy tr.q).toReal + Q * (k/2 + cS * (K * D.p)) := by
    have h := eS; rw [mul_assoc cS] at h; exact h
  have qX := mul_le_mul_of_nonneg_left hX Q0
  have qN := mul_le_mul_of_nonneg_left bN' Q0
  have qS := mul_le_mul_of_nonneg_left bS' Q0
  have qK := mul_le_mul_of_nonneg_left bK' Q0
  have sumC : cK * (K^2/r^2*D.p) + cE * (K32*D.p) + cs * (K32*D.p) + cH * (K*D.p) +
      cS * (K*D.p) ≤ (max 0 cK*K^2/r^2 + C₂*K32)*D.p := by
    have e : (max 0 cK*K^2/r^2 + C₂*K32)*D.p = max 0 cK * (K^2/r^2*D.p) +
        max 0 cE * (K32*D.p) + max 0 cH * (K32*D.p) + max 0 cs * (K32*D.p) +
        max 0 cS * (K32*D.p) := by simp only [C₂]; ring
    rw [e]; linarith
  have qT := mul_le_mul_of_nonneg_left sumC Q0
  have Qp' : Q * ((max 0 cK*K^2/r^2 + C₂*K32)*D.p) = β*(max 0 cK*K^2/r^2 + C₂*K32) := by
    calc Q * ((max 0 cK*K^2/r^2 + C₂*K32)*D.p) = (Q*D.p) * (max 0 cK*K^2/r^2 + C₂*K32) := by ring
      _ = _ := by rw [Qp]
  have hX' : Xc ≤ Nn + Sf - a*(D.p - X) := hX
  rw [gainEq]
  linarith

end ThermalCrystals.Interacting

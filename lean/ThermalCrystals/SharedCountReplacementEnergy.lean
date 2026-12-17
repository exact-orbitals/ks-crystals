import ThermalCrystals.SharedCountReplacement
import ThermalCrystals.SharedCountReplacementCoulomb
import ThermalCrystals.SharedCountCoreGain
import ThermalCrystals.SharedCountClassicalInputs

/-!
# The energy and entropy budget of the replacement trial

This file states the comparison data of one count window (`CountWindow`), the replacement
trial (`ReplacementTrial`) and one estimate per physical term of the comparison
(`EnergyReadoutAt`, `BlobKineticAt`, `HardyAt`, `SelfAt`, `EntropyAt`), and proves the
bookkeeping that combines them: the per-window budget `netGain_of_window`, which the
calibrated trial (`SharedCountCalibratedReplacement`) uses.
-/

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate BlobBudget

variable {Λ : Lattice}

/-! ### The comparison data and the trial -/

/-- The data of one comparison in `ReplacementTrialComparison`: cap ratio,
core radius, supercell, physical Gibbs state, centre, crowd threshold and
collar radius, with the window fitting in the supercell. -/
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
  /-- The gate of the comparison: the physical count gate of
  `ReplacementTrialComparison`, or the restricted gate of the calibrated trial. -/
  gate : GateKinetic.Rep (M.q*l^3)
  gate_le : ∀ x, |gate x| ≤ 1

namespace CountWindow
variable {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W)

abbrev S : Lattice := Λ.supercell D.l D.hl
abbrev N : ℕ := M.q*D.l^3
abbrev ν : Measure (SectorConfig D.N) := D.B.configurationLaw

/-- The physical count gate of `ReplacementTrialComparison`. -/
def physGate : GateKinetic.Rep D.N :=
  RadialCountGate.gate (N := D.N) D.K (1/4) (D.A*D.K) (physicalCountProfile D.S D.z D.hr)
    (physicalCountProfile D.S D.z D.ha)
    (physicalCollarProfile D.S D.z (D.r/(32*(1+D.A*D.K)*(1+∫ s, collarProfile s))) D.hr D.ht2)

/-- Accepted mass. -/
def p : ℝ := ∫ x, (D.gate x)^2 ∂D.ν

/-- Labels inside the collar sphere: the replaced electrons. -/
def inside (x : SectorConfig D.N) : Finset (Fin D.N) := radialCoreLabels (radialCoreBall D.S D.z D.t) x

/-- Labels in the core ball of radius `2r`. -/
def core (x : SectorConfig D.N) : Finset (Fin D.N) := radialCoreLabels (radialCoreBall D.S D.z (2*D.r)) x

theorem core_subset_inside (x : SectorConfig D.N) : D.core x ⊆ D.inside x := by
  intro i hi
  simp only [core, inside, radialCoreLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Set.image_mono (Metric.closedBall_subset_closedBall D.ht2.le) hi

/-- The postselected Gibbs operator of the gate. -/
def T := D.B.radialSelectedOperator D.gate D.gate.continuous.measurable D.gate_le

/-- The kinetic energy of the postselected Gibbs state carried by the
electrons inside the collar sphere (unnormalized: weights `c_n`, not `c_n/p`). -/
def insideKinetic : ℝ :=
  ∑' n, canonicalGibbs D.B.levels n * ((1/2:ℝ) * ∑ i : Fin D.N, ∑ j : Fin 3,
    ∫ x, (radialCoreBall D.S D.z D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
      ‖(sectorGradient D.S (D.B.radialGatedKet D.gate D.gate.continuous.measurable D.gate_le n) i j :
        SectorConfig D.N → ℂ) x‖^2 ∂fermionConfigMeasure D.S D.N)

/-- The postselected energy in the extended spectral sum of `ReplacementNetGain`. -/
def postEnergy : ℝ≥0∞ :=
  ENNReal.ofReal β * ∑' j, ENNReal.ofReal ((D.B.levels.energy j - canonicalFreeEnergy D.B.levels) *
    (inner ℂ (D.B.ψ j) (D.T (D.B.ψ j))).re)

end CountWindow

/-- A replacement trial for one comparison: a normalized spectrum in the
prescribed physical sector, the replaced electrons' blob charge profiles
(possibly depending on the old configuration), and the kinetic energy of the
prepared blob orbitals as read out from the trial. -/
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
  blobKinetic : ℝ

namespace ReplacementTrial
variable {M : NeutralMotif Λ} {β W : ℝ} {D : CountWindow M β W} (tr : ReplacementTrial D)

/-- The trial energy in the actual eigenbasis, as in `ReplacementNetGain`. -/
def energy : ℝ≥0∞ :=
  ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (D.B.ψ j) (tr.e i)‖^2 *
    (tr.q i * (β*(D.B.levels.energy j - canonicalFreeEnergy D.B.levels))))

/-- The gated classical Coulomb change of the replacement at a configuration. -/
def coulomb (x : SectorConfig D.N) : ℝ :=
  (D.gate x)^2 * blobCoulombChange M D.l D.hl D.B.green (D.inside x) (tr.profile x) x

/-- The gated near-nuclear loss. -/
def nuclear (x : SectorConfig D.N) : ℝ :=
  (D.gate x)^2 * nuclearShortLoss M D.l D.hl (D.inside x) (tr.profile x) x

/-- The gated blob self energy. -/
def self (x : SectorConfig D.N) : ℝ :=
  (D.gate x)^2 * blobSelfEnergy M D.l D.hl D.B.green (D.inside x) (tr.profile x)

end ReplacementTrial

/-- Spectral entropy in the extended sum. -/
def spectralEntropy {κ : Type} (s : κ → ℝ) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (Real.negMulLog (s j))

section Estimates
variable {M : NeutralMotif Λ} {β W : ℝ}

/-- **Kinetic plus Coulomb readout of a trial at one window (open).** The
trial energy in the actual eigenbasis and the postselected energy are finite,
the gated classical Coulomb change is integrable, and per accepted mass the
trial energy exceeds the postselected energy by at most the gated classical
Coulomb change, minus the inside kinetic energy of the postselected state,
plus the blob kinetic energy, plus a `K^{3/2}` remainder (the interaction
readout error of the prepared determinants). -/
def EnergyReadoutAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cE : ℝ) : Prop :=
  (D.B.radialGateLaw D.gate) univ ≠ 0 →
    tr.energy ≠ ⊤ ∧ D.postEnergy ≠ ⊤ ∧ Integrable tr.coulomb D.ν ∧
    tr.energy.toReal ≤ D.postEnergy.toReal + β/D.p * ((∫ x, tr.coulomb x ∂D.ν) -
      D.insideKinetic + tr.blobKinetic + cE * D.K^(3/2:ℝ) * D.p)

/-- Blob kinetic cost at one window: at most `c K²/r²` per accepted mass. -/
def BlobKineticAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cK : ℝ) : Prop :=
  tr.blobKinetic ≤ cK * D.K^2/D.r^2 * D.p

/-- Hardy for the near-nuclear loss at one window. -/
def HardyAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cH : ℝ) : Prop :=
  Integrable tr.nuclear D.ν ∧ (∫ x, tr.nuclear x ∂D.ν) ≤ D.insideKinetic/2 + cH * D.K * D.p

/-- Self error at one window. -/
def SelfAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cs : ℝ) : Prop :=
  Integrable tr.self D.ν ∧ (∫ x, tr.self x ∂D.ν) ≤ cs * D.K^(3/2:ℝ) * D.p

/-- Entropy loss at one window. -/
def EntropyAt (D : CountWindow M β W) (tr : ReplacementTrial D) (cS : ℝ) : Prop :=
  (D.B.radialGateLaw D.gate) univ ≠ 0 →
    ∀ (κ : Type) (u : HilbertBasis κ ℂ (SpaceSpinL2 D.S D.N)) (s : κ → ℝ),
      (∀ j, 0 ≤ s j ∧ D.T (u j) = (s j:ℂ) • u j) → (∑' j, ENNReal.ofReal (s j)) = 1 →
      spectralEntropy s ≠ ⊤ ∧ spectralEntropy tr.q ≠ ⊤ ∧
      (spectralEntropy s).toReal ≤ (spectralEntropy tr.q).toReal +
        β/D.p * (D.insideKinetic/2 + cS * D.K * D.p)

end Estimates

private theorem coef_le {c X : ℝ} (hX : 0 ≤ X) : c * X ≤ max 0 c * X :=
  mul_le_mul_of_nonneg_right (le_max_right 0 c) hX

private theorem coef_le' {c X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) : c * X ≤ max 0 c * Y :=
  (coef_le hX).trans (mul_le_mul_of_nonneg_left hXY (le_max_left _ _))

/-- The real form of the net gain: with finite sums and a positive gain, the
real inequality gives `ReplacementNetGain`. -/
theorem netGain_of_real {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W)
    (tr : ReplacementTrial D) (gain : ℝ) (hβ : 0 < β)
    (h : ∀ (κ : Type) (u : HilbertBasis κ ℂ (SpaceSpinL2 D.S D.N)) (s : κ → ℝ),
      (∀ j, 0 ≤ s j ∧ D.T (u j) = (s j:ℂ) • u j) → (∑' j, ENNReal.ofReal (s j)) = 1 →
      tr.energy ≠ ⊤ ∧ D.postEnergy ≠ ⊤ ∧ spectralEntropy s ≠ ⊤ ∧ spectralEntropy tr.q ≠ ⊤ ∧
      β*gain + tr.energy.toReal + (spectralEntropy s).toReal ≤
        D.postEnergy.toReal + (spectralEntropy tr.q).toReal) :
    D.B.ReplacementNetGain D.gate D.gate_le gain := by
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

/-- **The budget at one window.** Given the Coulomb comparison integrated
against the gate with the crowded-core gain `K²(p - X)/(256 r)`, the five
window estimates give the net gain with `C₁ = max 0 cK` and
`C₂ = Σ max 0 (·)`. -/
theorem netGain_of_window {M : NeutralMotif Λ} {β W : ℝ} (D : CountWindow M β W)
    (tr : ReplacementTrial D) (X cE cK cH cs cS : ℝ) (hp' : (D.B.radialGateLaw D.gate) univ ≠ 0)
    (readout : EnergyReadoutAt D tr cE) (blobK : BlobKineticAt D tr cK) (hardy : HardyAt D tr cH)
    (selfB : SelfAt D tr cs) (entropy : EntropyAt D tr cS)
    (hX : (∫ x, tr.coulomb x ∂D.ν) ≤ (∫ x, tr.nuclear x ∂D.ν) + (∫ x, tr.self x ∂D.ν) -
      D.K^2/(256*D.r)*(D.p - X)) :
    D.B.ReplacementNetGain D.gate D.gate_le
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
  have pe : ((D.B.radialGateLaw D.gate) univ).toReal = D.p := D.B.gateMass_eq _ D.gate.continuous.measurable
  have finite : (D.B.radialGateLaw D.gate) univ ≠ ⊤ :=
    ((D.B.radialGateLaw_le D.gate_le univ).trans_lt (measure_lt_top _ _)).ne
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
  have cH' := coef_le' (c := cH) (mul_nonneg Kpos.le ppos.le) KpK
  have cT := coef_le' (c := cS) (mul_nonneg Kpos.le ppos.le) KpK
  have eR' : tr.energy.toReal ≤ D.postEnergy.toReal + Q * (Xc - k + tr.blobKinetic + cE * (K32 * D.p)) := by
    have h := eR; rw [mul_assoc cE] at h; exact h
  have bN' : Nn ≤ k/2 + cH * (K * D.p) := by
    have h := bN; rw [mul_assoc cH] at h; exact h
  have bS' : Sf ≤ cs * (K32 * D.p) := by
    have h := bS; rw [mul_assoc cs] at h; exact h
  have bK' : tr.blobKinetic ≤ cK * (K^2/r^2*D.p) := by
    calc tr.blobKinetic ≤ cK * K^2/r^2 * D.p := blobK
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

end ThermalCrystals.PhysicalBoundary

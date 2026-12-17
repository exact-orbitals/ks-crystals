import ThermalCrystals.Ground.LiftProbeGate
import ThermalCrystals.Ground.LiftColumnEvaluation
import ThermalCrystals.Ground.LiftSecondTagForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedMatrix

/-! # Identify both sides of the signed form on the same varying graph -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {Q E H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Two columns with the same evaluated value agree after a scalar test. -/
private theorem probeCommonValue (J : E →L[ℝ] H) (L : Q →L[ℝ] H)
    (z : Column n E) (u : Column n Q) (v : Column n H)
    (eval : ∀ᵐ x ∂volume, L (u x) = v x)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume) (read : J.compLpL 2 volume z = v) :
    J (probe b z) = L (probe b u) := by
  have hit : L.compLpL 2 volume u = v := Lp.ext ((L.coeFn_compLpL u).trans eval)
  have same := congrArg (probe (H := H) b) (read.trans hit.symm)
  exact (ColumnTransport.probe_map J b z).symm.trans
    (same.trans (ColumnTransport.probe_map L b u))

/-- Use the value equation of seed_letter_iff and the corresponding
firstLift_seed_cut equality for the very same localized form column.
The latter has the actual η cutoff, after m1_seed_form_cut. -/
theorem m1_seed_form_read (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (R : E ≃L[ℝ] energyGraph 3 I)
    (u : Column n (Column 3 Q)) (v : Column n (Column 3 H))
    (eval : ∀ᵐ x ∂volume, I.compLpL 2 volume (u x) = v x)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    ∀ w : energyGraph n J, energyValue J w = v →
      energyTransverse I (R (probe b (energyTransverse J w))) = probe b u := by
  intro J w read
  exact ColumnTransport.injective I inj
    (probeCommonValue J (I.compLpL 2 (volume : Measure Phys)) (energyTransverse J w) u v eval b read)

/-- Both transverse test columns are determined by the two ambient
actions. No bound on either form lift enters the identification. -/
theorem m1_seed_form_test (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (R : E ≃L[ℝ] energyGraph 3 I) (A : E →L[ℝ] E)
    (B : Q →L[ℝ] Q) (P : H →L[ℝ] H) (act : I.comp B = P.comp I)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let z := R.symm (yGraphTest I ψ hs hc θ)
    let q := jetColumn (fun y => ψ y • B θ)
    J.comp A = (P.compLpL 2 volume).comp J →
    energyTransverse I (R (A z)) = q ∧
    energyTransverse I (R (A (A z))) = B.compLpL 2 volume q := by
  intro J z q cmp
  obtain ⟨one, two⟩ := pairProbeGate I inj R A B P act hs hc θ cmp
  rw [one, two, ← probeGateTest I inj B P act hs hc (B θ), transverseMask_transverse]
  exact ⟨rfl, rfl⟩

end ThermalCrystals.Ground.LiftRegularity

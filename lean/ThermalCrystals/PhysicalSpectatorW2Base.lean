import ThermalCrystals.PhysicalSpectatorSwapContraction
import ThermalCrystals.PhysicalSpectatorInsertionGraph
import ThermalCrystals.PhysicalSpectatorGibbsReadout

/-! Public restatements of a few file-private definitions and lemmas of the
spectator base, so that the floor files can use them without editing (and
hence rebuilding) the upstream modules. Each statement and proof is copied
from its upstream file. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.PhysicalSpectator

private abbrev Tag := Cell × Fin 2
private abbrev Config (n : ℕ) := Fin n → Tag
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private abbrev headEquiv := MeasurableEquiv.piUnique (fun _ : Fin 1 => Tag)
private abbrev headPres (S : Lattice) := measurePreserving_piUnique (fun _ : Fin 1 => spaceSpinMeasure S)

def headWave (S : Lattice) (t : Fin 2) (k : Fin 3 → ℤ) (x : Tag) :=
  sectorModeValue S (fun _ : Fin 1 => t) (fun _ => k) (fun _ => x)

theorem oneElectron_coeff (S : Lattice) (f : Mode S) (t : Fin 2) (k : Fin 3 → ℤ) :
    sectorCoeff S (oneElectron S f) (fun _ => t) (fun _ => k) =
      ∫ x, inner ℂ (headWave S t k x) (f x) ∂spaceSpinMeasure S := by
  rw [sectorCoeff,L2.inner_def, ← (headPres S).integral_comp' (fun x => inner ℂ (headWave S t k x) (f x))]
  apply integral_congr_ae
  filter_upwards [sectorMode_apply_ae S (fun _ : Fin 1 => t) (fun _ => k),
    Lp.coeFn_compMeasurePreserving f (headPres S)] with q h₁ h₂
  change inner ℂ (sectorMode S _ _ q) (oneElectron S f q) = _
  rw [h₁, show oneElectron S f q = f (headEquiv q) from h₂]
  have eqn : (fun _ : Fin 1 => headEquiv q) = q := funext (fun i => congrArg q (Subsingleton.elim _ _))
  change inner ℂ _ _ = inner ℂ (sectorModeValue S (fun _ => t) (fun _ => k) (fun _ : Fin 1 => headEquiv q)) _
  rw [eqn]

/-- Continuous first-tag amplitude on configurations. -/
def taggedAmplitude (n : ℕ) (a : C(Tag,ℝ)) : C(Config (n+1),ℂ) :=
  ⟨fun q => (a (q 0) : ℂ), Complex.continuous_ofReal.comp (a.continuous.comp (continuous_apply 0))⟩

/-- Multiplication of a configuration ket by the amplitude of its first tag. -/
def timesAmplitude (S : Lattice) (n : ℕ) (a : C(Tag,ℝ)) (ψ : SpaceSpinL2 S (n+1)) :
    SpaceSpinL2 S (n+1) :=
  let A := ContinuousMap.toLp (E := ℂ) ∞ (fermionConfigMeasure S (n+1)) ℂ (taggedAmplitude n a)
  (ContinuousLinearMap.mul ℂ ℂ).holderL _ ∞ 2 2 A ψ

theorem timesAmplitude_ae (S : Lattice) (n : ℕ) (a : C(Tag,ℝ)) (ψ : SpaceSpinL2 S (n+1)) :
    ⇑(timesAmplitude S n a ψ) =ᵐ[fermionConfigMeasure S (n+1)] fun q => (a (q 0) : ℂ) * ψ q := by
  let A := ContinuousMap.toLp (E := ℂ) ∞ (fermionConfigMeasure S (n+1)) ℂ (taggedAmplitude n a)
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) A ψ,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (fermionConfigMeasure S (n+1)) (taggedAmplitude n a)] with q hq ha
  exact hq.trans (congrArg (· * ψ q) ha)

private def singleWave (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) : C(Tag,ℂ) :=
  (sectorModeContinuous S (fun _ : Fin 1 => s) (fun _ => k)).comp
    ⟨fun t => fun _ => t, continuous_pi fun _ => continuous_id⟩

/-- The physical one-particle Fourier orbital in a specified spin row. -/
def planeWaveMode (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) : Mode S :=
  ContinuousMap.toLp (E := ℂ) 2 (spaceSpinMeasure S) ℂ (singleWave S s k)

theorem planeWaveMode_ae (S : Lattice) (s : Fin 2) (k : Fin 3 → ℤ) :
    ⇑(planeWaveMode S s k) =ᵐ[spaceSpinMeasure S] fun x =>
      sectorModeValue S (fun _ : Fin 1 => s) (fun _ => k) (fun _ => x) :=
  ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (spaceSpinMeasure S) (singleWave S s k)

/-- Splitting the first coordinate of a physical Fourier ket gives the very
same labelled insertion used by the measured annihilator. -/
theorem sectorMode_eq_insert_planeWave (S : Lattice) {n : ℕ} (s : SectorSpin (n+1)) (k : SectorFreq (n+1)) :
    sectorMode S s k = insertMode S n (planeWaveMode S (s 0) (k 0))
      (sectorMode S (s ∘ Fin.succ) (k ∘ Fin.succ)) := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))
  have head := Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving
  have tail := Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [sectorMode_apply_ae S s k,insertMode_ae S (planeWaveMode S (s 0) (k 0)) (sectorMode S _ _),
    head.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (spaceSpinMeasure S) (singleWave S (s 0) (k 0))),
    tail.ae_eq_comp (sectorMode_apply_ae S (s ∘ Fin.succ) (k ∘ Fin.succ))] with q hp hi hh ht
  change planeWaveMode S (s 0) (k 0) (q 0) =
    sectorModeValue S (fun _ : Fin 1 => s 0) (fun _ => k 0) (fun _ => q 0) at hh
  change sectorMode S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ) =
    sectorModeValue S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ) at ht
  rw [hp,hi,hh,ht]
  simp [sectorModeValue,Fin.prod_univ_succ]

end ThermalCrystals.PhysicalSpectator

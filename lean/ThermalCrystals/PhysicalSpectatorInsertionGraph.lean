import ThermalCrystals.PhysicalSpectatorInsertMode
import ThermalCrystals.SmoothGateKinetic

/-! # Kinetic graph of physical labelled insertion and removal

Separating the first physical position and spin gives the tensor-product
Fourier coefficients with the physical normalization. The kinetic multiplier
splits additively. Testing the labelled insertion on Fourier eigenmodes
gives the adjoint removal identity on the full H² domain.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.PhysicalSpectator

private abbrev Tag := Cell × Fin 2
private abbrev Config (n : ℕ) := Fin n → Tag
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private abbrev headEquiv := MeasurableEquiv.piUnique (fun _ : Fin 1 => Tag)
private abbrev headPres (S : Lattice) := measurePreserving_piUnique (fun _ : Fin 1 => spaceSpinMeasure S)

/-- Identify a physical single-electron probe with the one-electron sector. -/
def oneElectron (S : Lattice) (u : Mode S) : SpaceSpinL2 S 1 :=
  Lp.compMeasurePreserving headEquiv (headPres S) u

/-- The physical one-particle kinetic graph, written in the tagged-coordinate space. -/
def probeKinOp (S : Lattice) (u : Mode S) (hu : sectorMemH2 S (oneElectron S u)) : Mode S :=
  Lp.compMeasurePreserving headEquiv.symm (headPres S).symm (sectorKinOp S (oneElectron S u) hu)

theorem oneElectron_probeKinOp (S : Lattice) (u : Mode S) (hu : sectorMemH2 S (oneElectron S u)) :
    oneElectron S (probeKinOp S u hu) = sectorKinOp S (oneElectron S u) hu := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (probeKinOp S u hu) (headPres S),
    (headPres S).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving
      (sectorKinOp S (oneElectron S u) hu) (headPres S).symm)] with q h₁ h₂
  exact h₁.trans (h₂.trans (congrArg _ (headEquiv.symm_apply_apply q)))

private def headWave (S : Lattice) (t : Fin 2) (k : Fin 3 → ℤ) (x : Tag) :=
  sectorModeValue S (fun _ : Fin 1 => t) (fun _ => k) (fun _ => x)

private theorem head_coeff (S : Lattice) (f : Mode S) (t : Fin 2) (k : Fin 3 → ℤ) :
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

/-- Physical Fourier factorization for the tagged insertion. -/
theorem insertMode_coeff (S : Lattice) {n : ℕ} (f : Mode S) (z : SpaceSpinL2 S n)
    (s : SectorSpin (n+1)) (k : SectorFreq (n+1)) :
    sectorCoeff S (insertMode S n f z) s k =
      sectorCoeff S (oneElectron S f) (fun _ => s 0) (fun _ => k 0) *
        sectorCoeff S z (s ∘ Fin.succ) (k ∘ Fin.succ) := by
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S n
  let d := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Tag) (0 : Fin (n+1))
  have hd := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (0 : Fin (n+1))
  rw [head_coeff, sectorCoeff, L2.inner_def, sectorCoeff, L2.inner_def, ← integral_prod_mul]
  rw [← hd.integral_comp' (fun p : Tag × Config n => inner ℂ (headWave S (s 0) (k 0) p.1) (f p.1) *
    inner ℂ (sectorMode S (s ∘ Fin.succ) (k ∘ Fin.succ) p.2) (z p.2))]
  apply integral_congr_ae
  have tail := Measure.quasiMeasurePreserving_snd.comp hd.quasiMeasurePreserving
  filter_upwards [insertMode_ae S f z, sectorMode_apply_ae S s k,
    tail.ae_eq_comp (sectorMode_apply_ae S (s ∘ Fin.succ) (k ∘ Fin.succ))] with q h₁ h₂ h₃
  change sectorMode S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ) =
    sectorModeValue S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ) at h₃
  have hm : sectorModeValue S s k q = headWave S (s 0) (k 0) (q 0) *
      sectorModeValue S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ) := by
    simp [sectorModeValue, headWave, Fin.prod_univ_succ]
  change inner ℂ _ _ = inner ℂ (headWave S (s 0) (k 0) (q 0)) (f (q 0)) *
    inner ℂ (sectorMode S (s ∘ Fin.succ) (k ∘ Fin.succ) (q ∘ Fin.succ)) (z (q ∘ Fin.succ))
  rw [h₁,h₂,h₃,hm]
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem insertMode_graph (S : Lattice) {n : ℕ} (f : Mode S) (hf : sectorMemH2 S (oneElectron S f))
    (z : SpaceSpinL2 S n) (hz : sectorMemH2 S z) :
    ∃ h : sectorMemH2 S (insertMode S n f z), sectorKinOp S (insertMode S n f z) h =
      insertMode S n (probeKinOp S f hf) z + insertMode S n f (sectorKinOp S z hz) := by
  apply GateKinetic.graph_of_coeff
  intro s k
  have add (a b : SpaceSpinL2 S (n+1)) : sectorCoeff S (a+b) s k = sectorCoeff S a s k + sectorCoeff S b s k := inner_add_right ..
  rw [add]
  simp only [insertMode_coeff,oneElectron_probeKinOp,sectorCoeff_kinOp]
  have split : sectorSymbol S k = sectorSymbol S (fun _ : Fin 1 => k 0) + sectorSymbol S (k ∘ Fin.succ) := by
    simp [sectorSymbol,Fin.sum_univ_succ]
  rw [split]
  push_cast
  ring

/-- The removal adjoint of the *same physical insertion* preserves H².
The subtracted term differentiates the removed orbital. -/
theorem removeMode_graph (S : Lattice) {n : ℕ} (u : Mode S) (hu : sectorMemH2 S (oneElectron S u))
    (ψ : SpaceSpinL2 S (n+1)) (hψ : sectorMemH2 S ψ) :
    ∃ h : sectorMemH2 S ((insertMode S n u).adjoint ψ), sectorKinOp S ((insertMode S n u).adjoint ψ) h =
      (insertMode S n u).adjoint (sectorKinOp S ψ hψ) - (insertMode S n (probeKinOp S u hu)).adjoint ψ := by
  apply GateKinetic.graph_of_coeff
  intro s k
  let z := sectorMode S s k
  let V := insertMode S n u
  obtain ⟨hg,hK⟩ := insertMode_graph S u hu z (sectorMode_memH2 S s k)
  have symm : inner ℂ (V z) (sectorKinOp S ψ hψ) = inner ℂ (sectorKinOp S (V z) hg) ψ := by
    rw [← sectorKin_eq_inner_kinOp S _ _ hg.memH1 hψ, ← inner_conj_symm (𝕜 := ℂ) (sectorKinOp S (V z) hg) ψ,
      ← sectorKin_eq_inner_kinOp S _ _ hψ.memH1 hg, sectorKin_conj]
  change inner ℂ z (_ - _) = (sectorSymbol S k : ℂ) * inner ℂ z _
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, symm, hK, sectorKinOp_mode, map_smul, inner_add_left,
    inner_smul_left, Complex.conj_ofReal]
  ring

end ThermalCrystals.PhysicalSpectator

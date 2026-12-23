module

public import ThermalCrystals.GibbsInsideReplacement
public import ThermalCrystals.LocalSpinTrialExterior

/-! Replacing the electrons inside `U` by a determinant of orbitals supported in `U`. The
determinant is given the spin count of the old inside electrons, and the state is antisymmetrized.
The new state stays in every spin sector that contains the old one. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset
namespace ThermalCrystals.Interacting
variable {N n m : ℕ}

/-- The determinant with the symmetric spin function is continuous. -/
theorem continuous_fixedSpinSlater (old : Fin n → Fin 2) (f : Fin n → C(Cell,ℝ)) :
    Continuous (fun z : SectorConfig n => (fixedSpinTrial old (boxSlater (fun i => f i)) z : ℂ)) := by
  have spin : Continuous (fun z : SectorConfig n => fun i => (z i).2) :=
    continuous_pi fun i => continuous_snd.comp (continuous_apply i)
  have discrete : Continuous (symmetricSpin old) := continuous_of_discreteTopology
  apply Complex.continuous_ofReal.comp
  apply (discrete.comp spin).mul
  unfold boxSlater
  apply continuous_const.mul
  apply Continuous.matrix_det
  exact continuous_matrix fun i j => (f i).continuous.comp (continuous_fst.comp (continuous_apply j))

/-- For almost every old configuration `y` of the inside electrons and all orthonormal orbitals
supported in `U`, the antisymmetric extension lies in every spin sector that contains `v`. Its
squared norm is that of `v(y, ·)` times the number of choices of inside labels, and with the given
labels inside it is the product of the determinant and `v(y, ·)`. -/
theorem fixedSpinSlater_chamber_wedge_sectors (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) (v : SpaceSpinL2 S N) (hv : v ∈ FermionSpace S N) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ∀ (f : Fin n → C(Cell,ℝ)),
      (∀ i j, (∫ θ, f i θ*f j θ ∂cellMeasure S)=if i=j then 1 else 0) →
      (∀ i θ, θ ∉ U → f i θ=0) →
      let φ := fun z => (fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => f i)) z : ℂ)
      ∃ w ∈ FermionSpace S N, (∀ k, v ∈ SpinSector S N k → w ∈ SpinSector S N k) ∧
        (⇑w =ᵐ[fermionConfigMeasure S N] chamberWaveExtension S e U v y φ) ∧
        (‖w‖^2 = ((Fintype.card (Equiv.Perm (Fin N)):ℝ) / (chamberStabilizer (insideLabels e)).card) *
          ∫ b, ‖chamberColumn S e U v y b‖^2 ∂fermionConfigMeasure S m) ∧
        ∀ᵐ q ∂(fermionConfigMeasure S n).prod (fermionConfigMeasure S m),
          q.1 ∈ chamberPositions U → q.2 ∈ chamberPositions Uᶜ →
            w (chamberJoin e q) = φ q.1 * chamberColumn S e U v y q.2 := by
  classical
  filter_upwards [chamberWave_wedge_sectors S e U hU v hv] with y hy
  intro f hf supp φ
  let old := fun i => (y i).2
  let wave : C(SectorConfig n,ℂ) := ⟨φ,continuous_fixedSpinSlater old f⟩
  apply hy wave
  · have hi := (fixedSpinTrial_mass S old (boxSlater (fun i => f i))).trans
      (boxSlater_normalized (cellMeasure S) _ (fun i => (f i).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)) hf)
    simpa only [wave,φ,Complex.norm_real,Real.norm_eq_abs,sq_abs,ContinuousMap.coe_mk] using hi
  · intro z hz
    obtain ⟨i,hi⟩ : ∃ i, (z i).1 ∉ U := by simpa [chamberPositions] using hz
    have h₁ := boxSlater_eq_zero_outside (fun i => (f i : Cell → ℝ)) U supp (fun i => (z i).1) i hi
    simp [wave,φ,fixedSpinTrial,h₁]
  · intro α z
    change (fixedSpinTrial old _ (z ∘ α) : ℂ) = _ * _
    rw [fixedSpinTrial_antisymmetric]
    push_cast
    rfl
  · exact ae_of_all _ fun z h => by
      change (fixedSpinTrial old _ z : ℂ) = 0
      rw [fixedSpinTrial_sector old _ z h,Complex.ofReal_zero]

/-- The same statement for `v` in one spin sector. -/
theorem fixedSpinSlater_chamber_wedge (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) {k : ℕ} (v : SpaceSpinL2 S N) (hv : v ∈ SpinSector S N k) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ∀ (f : Fin n → C(Cell,ℝ)),
      (∀ i j, (∫ θ, f i θ*f j θ ∂cellMeasure S)=if i=j then 1 else 0) →
      (∀ i θ, θ ∉ U → f i θ=0) →
      let φ := fun z => (fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => f i)) z : ℂ)
      ∃ w ∈ SpinSector S N k, (⇑w =ᵐ[fermionConfigMeasure S N] chamberWaveExtension S e U v y φ) ∧
        (‖w‖^2 = ((Fintype.card (Equiv.Perm (Fin N)):ℝ) / (chamberStabilizer (insideLabels e)).card) *
          ∫ b, ‖chamberColumn S e U v y b‖^2 ∂fermionConfigMeasure S m) ∧
        ∀ᵐ q ∂(fermionConfigMeasure S n).prod (fermionConfigMeasure S m),
          q.1 ∈ chamberPositions U → q.2 ∈ chamberPositions Uᶜ →
            w (chamberJoin e q) = φ q.1 * chamberColumn S e U v y q.2 := by
  filter_upwards [fixedSpinSlater_chamber_wedge_sectors S e U hU v ((mem_spinSector _ _).mp hv).1] with y hy
  intro f hf supp φ
  obtain ⟨w, _, keep, rep, norm, recover⟩ := hy f hf supp
  exact ⟨w, keep k hv, rep, norm, recover⟩

/-- The space of all antisymmetric functions, or one with a fixed number of electrons with spin
up. -/
def IsFermionOrSpinSector {S : Lattice} {N : ℕ} (V : Submodule ℂ (SpaceSpinL2 S N)) : Prop :=
  V = FermionSpace S N ∨ ∃ k : ℕ, V = SpinSector S N k

theorem IsFermionOrSpinSector.isClosed {S : Lattice} {N : ℕ}
    {V : Submodule ℂ (SpaceSpinL2 S N)} (h : IsFermionOrSpinSector V) :
    IsClosed (V : Set (SpaceSpinL2 S N)) := by
  rcases h with rfl | ⟨k, rfl⟩
  · exact fermionSpace_isClosed _ _
  · exact spinSector_isClosed _ _ _

theorem SpinTrace.isPreparationSector {N : ℕ} (s : SpinTrace N) (S : Lattice) :
    IsFermionOrSpinSector (s.space S) := by
  cases s with
  | full => exact Or.inl rfl
  | fixed k => exact Or.inr ⟨k.val,rfl⟩

/-- The same statement for `v` in any of these spaces. -/
theorem fixedSpinSlater_chamber_wedge_in (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) {V : Submodule ℂ (SpaceSpinL2 S N)} (hV : IsFermionOrSpinSector V)
    (v : SpaceSpinL2 S N) (hv : v ∈ V) :
    ∀ᵐ y ∂fermionConfigMeasure S n, ∀ (f : Fin n → C(Cell,ℝ)),
      (∀ i j, (∫ θ, f i θ*f j θ ∂cellMeasure S)=if i=j then 1 else 0) →
      (∀ i θ, θ ∉ U → f i θ=0) →
      let φ := fun z => (fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => f i)) z : ℂ)
      ∃ w ∈ V, (⇑w =ᵐ[fermionConfigMeasure S N] chamberWaveExtension S e U v y φ) ∧
        (‖w‖^2 = ((Fintype.card (Equiv.Perm (Fin N)):ℝ) / (chamberStabilizer (insideLabels e)).card) *
          ∫ b, ‖chamberColumn S e U v y b‖^2 ∂fermionConfigMeasure S m) ∧
        ∀ᵐ q ∂(fermionConfigMeasure S n).prod (fermionConfigMeasure S m),
          q.1 ∈ chamberPositions U → q.2 ∈ chamberPositions Uᶜ →
            w (chamberJoin e q) = φ q.1 * chamberColumn S e U v y q.2 := by
  rcases hV with rfl | ⟨k, rfl⟩
  · filter_upwards [fixedSpinSlater_chamber_wedge_sectors S e U hU v hv] with y hy
    intro f hf supp φ
    obtain ⟨w, mem, _, rep, norm, recover⟩ := hy f hf supp
    exact ⟨w, mem, rep, norm, recover⟩
  · exact fixedSpinSlater_chamber_wedge S e U hU v hv

end ThermalCrystals.Interacting

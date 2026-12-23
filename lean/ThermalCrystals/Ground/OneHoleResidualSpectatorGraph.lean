module

public import ThermalCrystals.Ground.OneHoleFormTrace
public import ThermalCrystals.GibbsNonvacuity.KatoResolvent

/-! # The fixed-cell spectator operator graph -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Transport GibbsNonvacuity

/-- The invertible bounded perturbation of the identity in the Kato resolvent factorization. -/
def spectatorKatoUnit {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) : (SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n)ˣ :=
  Units.oneSub (-K.pert) (by
    rw [ContinuousLinearMap.opNorm_neg]
    exact (LinearMap.mkContinuous_norm_le _ (by norm_num : (0 : ℝ) ≤ 1 / 2) _).trans_lt (by norm_num))

private theorem spectatorKatoUnit_apply {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) (u : SpaceSpinL2 S n) :
    (spectatorKatoUnit K : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n) u = u + K.pert u := by
  change (1 - -K.pert : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n) u = _
  simp

/-- The spectator resolvent obtained by inverting the bounded perturbation. -/
def spectatorKatoResolvent {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n :=
  K.R0 ∘L ↑(spectatorKatoUnit K)⁻¹

private theorem spectatorKatoResolvent_eqn {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) (u f : SpaceSpinL2 S n)
    (hu : u = spectatorKatoResolvent K f) :
    ∃ h₂ : sectorMemH2 S u,
      sectorKinOp S u h₂ + potMul V u (K.memLp u h₂) + (K.shift : ℂ) • u = f := by
  let A := spectatorKatoUnit K
  let y := (↑A⁻¹ : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n) f
  have hAy : (A : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n) y = f := by
    change ((↑A : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n) * ↑A⁻¹) f = f
    rw [Units.mul_inv]
    rfl
  change u = K.R0 y at hu
  subst u
  refine ⟨freeRes_memH2 S K.shift_pos y, ?_⟩
  rw [← hAy, spectatorKatoUnit_apply, K.pert_apply, add_right_comm, kinOp_freeRes]

private theorem eq_spectatorKatoResolvent {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) (u : SpaceSpinL2 S n) (hu : sectorMemH2 S u) :
    u = spectatorKatoResolvent K
      (sectorKinOp S u hu + potMul V u (K.memLp u hu) + (K.shift : ℂ) • u) := by
  let A := spectatorKatoUnit K
  let y := sectorKinOp S u hu + (K.shift : ℂ) • u
  have hy : K.R0 y = u := freeRes_kinOp S K.shift_pos u hu
  have hAy : (A : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n) y =
      sectorKinOp S u hu + potMul V u (K.memLp u hu) + (K.shift : ℂ) • u := by
    rw [spectatorKatoUnit_apply, K.pert_apply, potMul_congr hy _ (K.memLp u hu)]
    dsimp only [y]
    abel
  rw [← hAy]
  change u = K.R0 (((↑A⁻¹ : SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n) * ↑A) y)
  rw [Units.inv_mul]
  exact hy.symm

/-- The continuous linear test of the graph equation on one ensemble and spin slice. -/
def spectatorGraphTest {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) (e₀ : ℝ) (a : ℕ) (σ : Fin 2) :
    (ColumnSpace S n × ColumnSpace S n) →L[ℂ] SpaceSpinL2 S n :=
  let slice := oneHoleSliceCLM S n a σ
  let left := slice.comp (ContinuousLinearMap.fst ℂ (ColumnSpace S n) (ColumnSpace S n))
  let right := slice.comp (ContinuousLinearMap.snd ℂ (ColumnSpace S n) (ColumnSpace S n))
  left - (spectatorKatoResolvent K).comp (right + ((K.shift + e₀ : ℝ) : ℂ) • left)

/-- The graph of the shifted spectator operator, imposed on each ensemble and tag-spin slice. -/
def oneHoleSpectatorColumnGraph {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) (e₀ : ℝ) : Submodule ℂ (ColumnSpace S n × ColumnSpace S n) :=
  ⨅ a : ℕ, ⨅ σ : Fin 2, (spectatorGraphTest K e₀ a σ).ker

theorem isClosed_oneHoleSpectatorColumnGraph {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) (e₀ : ℝ) :
    IsClosed (oneHoleSpectatorColumnGraph K e₀ : Set (ColumnSpace S n × ColumnSpace S n)) := by
  unfold oneHoleSpectatorColumnGraph
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun a => isClosed_iInter fun σ => (spectatorGraphTest K e₀ a σ).isClosed_ker

/-- The fixed-cell graph is stable under integrating both coordinates of an
integrable graph-valued function. -/
theorem oneHoleSpectatorColumnGraph_integral_mem {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) (e₀ : ℝ)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ColumnSpace S n}
    (hu : Integrable u μ) (hv : Integrable v μ)
    (h : ∀ᵐ x ∂μ, (u x, v x) ∈ oneHoleSpectatorColumnGraph K e₀) :
    ((∫ x, u x ∂μ), (∫ x, v x ∂μ)) ∈ oneHoleSpectatorColumnGraph K e₀ := by
  rw [← integral_pair hu hv]
  simp only [oneHoleSpectatorColumnGraph, Submodule.mem_iInf] at h ⊢
  intro a σ
  change spectatorGraphTest K e₀ a σ (∫ x, (u x, v x) ∂μ) = 0
  rw [← (spectatorGraphTest K e₀ a σ).integral_comp_comm (hu.prodMk hv)]
  exact integral_eq_zero_of_ae (h.mono fun x hx => hx a σ)

/-- Graph membership is equivalent to the shifted spectator operator identity on every slice. -/
theorem mem_oneHoleSpectatorColumnGraph_iff {S : Lattice} {n : ℕ} {V : ConfigPot n}
    (K : KatoQuarter S n V) (e₀ : ℝ) (v w : ColumnSpace S n) :
    (v, w) ∈ oneHoleSpectatorColumnGraph K e₀ ↔
      ∀ a σ, ∃ h₂ : sectorMemH2 S (columnSlice v a σ),
        columnSlice w a σ = sectorKinOp S (columnSlice v a σ) h₂ +
          potMul V (columnSlice v a σ) (K.memLp _ h₂) - (e₀ : ℂ) • columnSlice v a σ := by
  have hTest (a : ℕ) (σ : Fin 2) :
      (v, w) ∈ (spectatorGraphTest K e₀ a σ).ker ↔
        columnSlice v a σ = spectatorKatoResolvent K
          (columnSlice w a σ + ((K.shift + e₀ : ℝ) : ℂ) • columnSlice v a σ) := by
    change columnSlice v a σ - spectatorKatoResolvent K
      (columnSlice w a σ + ((K.shift + e₀ : ℝ) : ℂ) • columnSlice v a σ) = 0 ↔ _
    exact sub_eq_zero
  simp only [oneHoleSpectatorColumnGraph, Submodule.mem_iInf, hTest]
  constructor
  · intro h a σ
    obtain ⟨h₂, he⟩ := spectatorKatoResolvent_eqn K _ _ (h a σ)
    push_cast at he
    refine ⟨h₂, eq_sub_iff_add_eq.mpr ?_⟩
    rw [add_smul, ← add_assoc, add_right_comm (columnSlice w a σ)] at he
    exact add_right_cancel he.symm
  · intro h a σ
    obtain ⟨h₂, he⟩ := h a σ
    rw [he]
    push_cast
    rw [add_smul]
    refine (eq_spectatorKatoResolvent K _ h₂).trans (congrArg (spectatorKatoResolvent K) ?_)
    abel

/-- If the trace is in the form domain and in the graph, its slices satisfy the equation with the
residual as source. -/
theorem isOneHoleSpectatorResidual_of_columnGraph {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys)
    (K : KatoQuarter (Λ.supercell l hl) (spectators M l)
      (holeCoulomb M l hl E.cell.green (reducePosition (Λ.supercell l hl) c)))
    {v w : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : SpectatorFormDomain E (reducePosition (Λ.supercell l hl) c) v)
    (hw : (v, w) ∈ oneHoleSpectatorColumnGraph K E.groundEnergy) :
    IsOneHoleSpectatorResidual E c v w := by
  have h := (mem_oneHoleSpectatorColumnGraph_iff K E.groundEnergy v w).1 hw
  let S := Λ.supercell l hl
  let V := holeCoulomb M l hl E.cell.green (reducePosition S c)
  let h₂ (a : ℕ) (σ : Fin 2) := (h a σ).choose
  refine ⟨{ toSpectatorFormDomain := hv, memH2 := h₂ }, ?_⟩
  intro a σ
  let x := columnSlice v a σ
  let Tx := sectorKinOp S x (h₂ a σ)
  let Vx := potMul V x (K.memLp x (h₂ a σ))
  let Ex := (E.groundEnergy : ℂ) • x
  have he : columnSlice w a σ = Tx + Vx - Ex := (h a σ).choose_spec
  filter_upwards [Lp.coeFn_sub (Tx + Vx) Ex, Lp.coeFn_add Tx Vx,
    potMul_ae x (K.memLp x (h₂ a σ)), Lp.coeFn_smul (E.groundEnergy : ℂ) x] with q hsub hadd hV hE
  rw [he, hsub, Pi.sub_apply, hadd, Pi.add_apply, show Vx q = _ from hV, show Ex q = _ from hE,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, sub_mul]
  ring

end ThermalCrystals.Ground

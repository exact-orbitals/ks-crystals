import ThermalCrystals.Ground.GroundVariational
import ThermalCrystals.Ground.ShellGates

/-!
# The empty-shell form bound

At a nucleus-free receiver `z` the spectator form satisfies
`V_z ≥ -C a⁻² (1 + N_{B_{2a}(z)})²`. Its proof localizes the spectator vector with a squared
partition of smooth symmetric gates (`ShellGates.lean`), inserts in each gated piece a radial
packet in a shell that the gate keeps empty of spectators, and tests the ground energy
(`GroundVariational.lean`).

## The assembly (`shell_form_lower`)

This section proves the localization-plus-insertion step on the physical spectator sector
from a `ShellFamily`: a finite squared partition `χ_α` of smooth permutation-symmetric gates with
packets `f_α` and cores `C_α` such that

* `f_α` and its kinetic image vanish outside `C_α`, and `χ_α` vanishes whenever a spectator
  lies in `C_α` (the empty shell);
* the IMS cost `½ ∑_α |∇_Y χ_α|²` and, on the support of each gate, the packet kinetic energy
  `Re ⟪f_α, K f_α⟫` are at most `c · L` for a count weight `L`.

Given, for each gated piece, the packet-average inequality of the Coulomb energy (the
spherical-mean fact `hpack`), the conclusion is

`Re ⟪w, K w⟫ + ∫ U_z |w|² - E₀ ‖w‖² ≥ -2c ∫ L |w|²`

for every antisymmetric spectator graph vector `w`. With `L = a⁻² (1 + N_U)²` this is (FB).
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalSpectator GateKinetic PhysicalBoundary

variable {S : Lattice} {n : ℕ}

/-- A squared partition of smooth symmetric spectator gates with one inserted packet per gate.
The gate `χ_α` keeps the core `C_α` of its packet free of spectators. -/
structure ShellFamily (S : Lattice) (n : ℕ) (L : (Fin n → Cell × Fin 2) → ℝ) (c : ℝ) where
  ι : Type
  [fintype : Fintype ι]
  χ : ι → Rep n
  D : ∀ α, Derivatives S (χ α)
  sum_sq : ∀ q, ∑ α, χ α q ^ 2 = 1
  symm : ∀ α (σ : Equiv.Perm (Fin n)) q, χ α (q ∘ σ) = χ α q
  ims_bound : ∀ q, (1 / 2 : ℝ) * ∑ α, ∑ j, ∑ a, (D α).d j a q ^ 2 ≤ c * L q
  f : ι → OneMode S
  f_graph : ∀ α, sectorMemH2 S (oneElectron S (f α))
  f_norm : ∀ α, ‖f α‖ = 1
  core : ι → Set (Cell × Fin 2)
  f_core : ∀ α, ∀ᵐ p ∂spaceSpinMeasure S, p ∉ core α → f α p = 0
  Kf_core : ∀ α, ∀ᵐ p ∂spaceSpinMeasure S, p ∉ core α → probeKinOp S (f α) (f_graph α) p = 0
  gate_core : ∀ α q, (∃ j, q j ∈ core α) → χ α q = 0
  kin_bound : ∀ α q, χ α q ≠ 0 → (inner ℂ (f α) (probeKinOp S (f α) (f_graph α))).re ≤ c * L q

attribute [instance] ShellFamily.fintype

/-! ### Small facts about gates -/

private theorem lp_norm_sq' {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
  rw [L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change (Complex.ofReal ‖f‖) ^ 2 = ∫ x, (Complex.ofReal ‖f x‖) ^ 2 ∂μ at h
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal] at h
  exact_mod_cast h

private theorem integrable_norm_sq' (u : SpaceSpinL2 S n) :
    Integrable (fun q => ‖u q‖ ^ 2) (fermionConfigMeasure S n) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)

theorem norm_sq_mult (g : Rep n) (u : SpaceSpinL2 S n) :
    ‖mult S g u‖ ^ 2 = ∫ q, g q ^ 2 * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n := by
  rw [lp_norm_sq']
  refine integral_congr_ae ?_
  filter_upwards [mult_ae S g u] with q hq
  rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem integrable_gate_sq (g : Rep n) (u : SpaceSpinL2 S n) :
    Integrable (fun q => g q ^ 2 * ‖u q‖ ^ 2) (fermionConfigMeasure S n) := by
  refine (integrable_norm_sq' u).bdd_mul (c := ‖g‖ ^ 2) (g.continuous.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := g.norm_coe_le_norm q
  rw [Real.norm_eq_abs] at this
  nlinarith [abs_nonneg (g q), sq_abs (g q)]

/-- A permutation-symmetric gate preserves antisymmetry. -/
theorem mult_mem_fermion (g : Rep n) (hg : ∀ (σ : Equiv.Perm (Fin n)) q, g (q ∘ σ) = g q)
    {u : SpaceSpinL2 S n} (hu : u ∈ FermionSpace S n) : mult S g u ∈ FermionSpace S n := by
  rw [mem_fermionSpace] at hu ⊢
  intro σ
  apply Lp.ext
  have hσ := congrArg (fun v : SpaceSpinL2 S n => (v : _ → ℂ)) (hu σ)
  have h1 := fermionPerm_apply_ae σ u
  have hsm := Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) u
  have hsm' := Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (mult S g u)
  have hperm : ∀ᵐ q ∂fermionConfigMeasure S n, u (q ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * u q := by
    filter_upwards [h1, hsm] with q e1 e2
    rw [← e1, congrFun hσ q, e2]; rfl
  filter_upwards [fermionPerm_apply_ae σ (mult S g u), hsm', mult_ae S g u,
    (perm_measurePreserving S σ).quasiMeasurePreserving.ae_eq_comp (mult_ae S g u), hperm]
    with q e1 e2 e3 e4 e5
  have e4' : (mult S g u) (q ∘ σ) = (g (q ∘ σ) : ℂ) * u (q ∘ σ) := e4
  rw [e1, e2, Pi.smul_apply, smul_eq_mul, e3, e4', hg σ q, e5]
  ring

/-! ### The assembly -/

/-- **Localization plus insertion.** From a shell family, the variational principle of the
`N = n + 1`-electron Hamiltonian `K + V`, and the packet-average inequality of each gated piece,
the spectator form at the receiver potential `U` is bounded below by `-2c ∫ L |w|²`. -/
theorem shell_form_lower {N : ℕ} (hN : N = n + 1) (V : (Fin N → Cell × Fin 2) → ℝ)
    (hV : ∀ σ : Equiv.Perm (Fin N), ∀ᵐ q ∂fermionConfigMeasure S N, V (q ∘ σ) = V q)
    (E₀ : ℝ)
    (hvar : ∀ (Φ H : SpaceSpinL2 S N), Φ ∈ FermionSpace S N → ∀ hg : sectorMemH2 S Φ,
      (∀ᵐ c ∂fermionConfigMeasure S N, H c = sectorKinOp S Φ hg c + (V c : ℂ) * Φ c) →
      E₀ * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ H).re)
    {L : (Fin n → Cell × Fin 2) → ℝ} {c : ℝ} (F : ShellFamily S n L c)
    (U : (Fin n → Cell × Fin 2) → ℝ)
    (w : SpaceSpinL2 S n) (hwF : w ∈ FermionSpace S n) (hw : sectorMemH2 S w)
    (hU : Integrable (fun q => U q * ‖w q‖ ^ 2) (fermionConfigMeasure S n))
    (hL : Integrable (fun q => L q * ‖w q‖ ^ 2) (fermionConfigMeasure S n))
    (hY : ∀ α, ∃ Y : SpaceSpinL2 S (n + 1), Y =ᵐ[fermionConfigMeasure S (n + 1)]
      fun q => (V (q ∘ Fin.cast hN) : ℂ) * insertMode S n (F.f α) (mult S (F.χ α) w) q)
    (hpack : ∀ α (Y : SpaceSpinL2 S (n + 1)), Y =ᵐ[fermionConfigMeasure S (n + 1)]
      (fun q => (V (q ∘ Fin.cast hN) : ℂ) * insertMode S n (F.f α) (mult S (F.χ α) w) q) →
      (inner ℂ (insertMode S n (F.f α) (mult S (F.χ α) w)) Y).re ≤
        ∫ q, U q * ‖(mult S (F.χ α) w) q‖ ^ 2 ∂fermionConfigMeasure S n) :
    -(2 * c) * ∫ q, L q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n ≤
      (inner ℂ w (sectorKinOp S w hw)).re + (∫ q, U q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n) -
        E₀ * ‖w‖ ^ 2 := by
  classical
  obtain ⟨h2, hims⟩ := ims_kinetic F.χ F.D F.sum_sq w hw
  let u : F.ι → SpaceSpinL2 S n := fun α => mult S (F.χ α) w
  have huF : ∀ α, u α ∈ FermionSpace S n := fun α => mult_mem_fermion _ (F.symm α) hwF
  have huC : ∀ α, ∀ᵐ Y ∂fermionConfigMeasure S n, (∃ j, Y j ∈ F.core α) → u α Y = 0 := by
    intro α
    filter_upwards [mult_ae S (F.χ α) w] with Y hY hc
    change (mult S (F.χ α) w) Y = 0
    rw [hY, F.gate_core α Y hc]; simp
  -- integrability of the localized weights
  have hLu : ∀ α, Integrable (fun q => L q * ‖u α q‖ ^ 2) (fermionConfigMeasure S n) := by
    intro α
    have hpt : (fun q => L q * ‖u α q‖ ^ 2) =ᵐ[fermionConfigMeasure S n]
        fun q => F.χ α q ^ 2 * (L q * ‖w q‖ ^ 2) := by
      filter_upwards [mult_ae S (F.χ α) w] with q hq
      change L q * ‖(mult S (F.χ α) w) q‖ ^ 2 = _
      rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    refine (hL.bdd_mul (c := ‖F.χ α‖ ^ 2) ((F.χ α).continuous.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)).congr hpt.symm
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.pow_apply]
    have := (F.χ α).norm_coe_le_norm q
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (F.χ α q), sq_abs (F.χ α q)]
  -- the energy test on each gated piece
  have piece : ∀ α, E₀ * ‖u α‖ ^ 2 ≤ c * (∫ q, L q * ‖u α q‖ ^ 2 ∂fermionConfigMeasure S n) +
      (inner ℂ (u α) (sectorKinOp S (u α) (h2 α))).re +
      ∫ q, U q * ‖u α q‖ ^ 2 ∂fermionConfigMeasure S n := by
    intro α
    obtain ⟨Y, hYα⟩ := hY α
    have t := insertion_energy_test hN V hV E₀ hvar (F.f α) (F.f_graph α) ⟨u α, huF α⟩ (h2 α)
      (F.core α) (F.f_core α) (F.Kf_core α) (huC α) Y hYα
    have hp := hpack α Y hYα
    rw [F.f_norm α] at t
    simp only [one_pow, one_mul] at t
    have hk : (inner ℂ (F.f α) (probeKinOp S (F.f α) (F.f_graph α))).re * ‖u α‖ ^ 2 ≤
        c * ∫ q, L q * ‖u α q‖ ^ 2 ∂fermionConfigMeasure S n := by
      rw [lp_norm_sq', ← integral_const_mul, ← integral_const_mul]
      refine integral_mono_ae ((integrable_norm_sq' (u α)).const_mul _) ((hLu α).const_mul c) ?_
      filter_upwards [mult_ae S (F.χ α) w] with q hq
      by_cases h0 : F.χ α q = 0
      · change _ * ‖(mult S (F.χ α) w) q‖ ^ 2 ≤ c * (L q * ‖(mult S (F.χ α) w) q‖ ^ 2)
        rw [hq, h0]; simp
      · have := F.kin_bound α q h0
        have hn := sq_nonneg ‖u α q‖
        nlinarith
    linarith
  -- sum the pieces
  have sumL := ims_weight F.χ F.sum_sq w L hL
  have sumU := ims_weight F.χ F.sum_sq w U hU
  have sumM := ims_mass F.χ F.sum_sq (S := S) w
  have total := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => piece α
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  change E₀ * ∑ α, ‖mult S (F.χ α) w‖ ^ 2 ≤ c * ∑ α, ∫ q, L q * ‖(mult S (F.χ α) w) q‖ ^ 2
      ∂fermionConfigMeasure S n + ∑ α, (inner ℂ (mult S (F.χ α) w)
        (sectorKinOp S (mult S (F.χ α) w) (h2 α))).re +
      ∑ α, ∫ q, U q * ‖(mult S (F.χ α) w) q‖ ^ 2 ∂fermionConfigMeasure S n at total
  rw [sumL, sumU, sumM, hims] at total
  -- the IMS error
  have hd : (1 / 2 : ℝ) * ∑ α, ∑ j, ∑ a, ‖mult S ((F.D α).d j a) w‖ ^ 2 ≤
      c * ∫ q, L q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n := by
    simp only [norm_sq_mult]
    have hi := fun α j a => integrable_gate_sq ((F.D α).d j a) w
    rw [← integral_const_mul]
    have e : (∑ α, ∑ j, ∑ a, ∫ q, (F.D α).d j a q ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n) =
        ∫ q, ∑ α, ∑ j, ∑ a, (F.D α).d j a q ^ 2 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n := by
      rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun a _ => hi α j a]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hi α j a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun a _ => hi α j a]
    rw [e, ← integral_const_mul]
    refine integral_mono_ae ((integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun a _ => hi α j a).const_mul _) (hL.const_mul c)
      (Filter.Eventually.of_forall fun q => ?_)
    have hb := F.ims_bound q
    have hn := sq_nonneg ‖w q‖
    simp only
    rw [show (∑ α, ∑ j, ∑ a, (F.D α).d j a q ^ 2 * ‖w q‖ ^ 2) =
        (∑ α, ∑ j, ∑ a, (F.D α).d j a q ^ 2) * ‖w q‖ ^ 2 by
      simp only [Finset.sum_mul]]
    nlinarith
  linarith

/-- **The assembly on a ground cell.** `shell_form_lower` with the actual conducting-Ewald
Hamiltonian of the ground cell, its ground energy and its variational principle. -/
theorem GroundCell.shell_form_lower {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)
    {L : (Fin (spectators M l) → Cell × Fin 2) → ℝ} {c : ℝ}
    (F : ShellFamily (Λ.supercell l hl) (spectators M l) L c)
    (U : (Fin (spectators M l) → Cell × Fin 2) → ℝ)
    (w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hwF : w ∈ FermionSpace (Λ.supercell l hl) (spectators M l))
    (hw : sectorMemH2 (Λ.supercell l hl) w)
    (hU : Integrable (fun q => U q * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)))
    (hL : Integrable (fun q => L q * ‖w q‖ ^ 2)
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)))
    (hY : ∀ α, ∃ Y : SpaceSpinL2 (Λ.supercell l hl) (spectators M l + 1),
      Y =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)]
      fun q => (coulomb M l hl E.cell.green (q ∘ Fin.cast (particles_succ M hl)) : ℂ) *
        insertMode _ _ (F.f α) (mult _ (F.χ α) w) q)
    (hpack : ∀ α (Y : SpaceSpinL2 (Λ.supercell l hl) (spectators M l + 1)),
      Y =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)]
      (fun q => (coulomb M l hl E.cell.green (q ∘ Fin.cast (particles_succ M hl)) : ℂ) *
        insertMode _ _ (F.f α) (mult _ (F.χ α) w) q) →
      (inner ℂ (insertMode _ _ (F.f α) (mult _ (F.χ α) w)) Y).re ≤
        ∫ q, U q * ‖(mult _ (F.χ α) w) q‖ ^ 2
          ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) :
    -(2 * c) * ∫ q, L q * ‖w q‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l) ≤
      (inner ℂ w (sectorKinOp _ w hw)).re +
        (∫ q, U q * ‖w q‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) -
          E.groundEnergy * ‖w‖ ^ 2 :=
  ThermalCrystals.Ground.shell_form_lower (particles_succ M hl) (coulomb M l hl E.cell.green) E.coulomb_perm_ae
    E.groundEnergy (fun Φ H hΦ hg hH => E.variational_lower Φ H hΦ hg hH) F U w hwF hw hU hL
    hY hpack

end ThermalCrystals.Ground

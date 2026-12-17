import ThermalCrystals.Ground.SlotHarmonicBase

/-!
# interface and scaling identities

Facts about the shared objects of `SlotHarmonicBase` that slot harmonicity uses
before any estimate.

* `SlotHarmonic.laplacian_isTest`: the Laplacian of a test is a test.
* `SlotHarmonic.harm_of_slot_limits`: the two slot limits along the full tangent sequence give the
  harmonic-tangent hypothesis `harm` for a limit form along a subsequence (uniqueness of limits).
* `tangentColumn_pairForm`: placing the scaled column in one slot of the `ℓ²` sum of the column
  spaces does not change its pair form (`lp.single` is a linear isometry).
* `scaledColumn_pairForm`: `Λ_{F*}(φ, h) = (r³ M)⁻¹ Λ_F(φ(·/r), h(·/r))` for the scaled column
  `F*(ξ) = (r³/M)^{1/2} F(r ξ)` (substitution `x = r ξ`).
* `laplacian_comp_smul`: `Δ(φ(s ·)) = s² (Δφ)(s ·)` for a `C²` function.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground.SlotHarmonic

/-- The standard orthonormal basis formula for the Laplacian on `Space`. -/
private theorem slotIface_laplacian_eq (φ : Space → ℂ) :
    Δ φ = fun x => ∑ i, iteratedFDeriv ℝ 2 φ x
      ![(stdOrthonormalBasis ℝ Space) i, (stdOrthonormalBasis ℝ Space) i] :=
  InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis φ

/-- **The Laplacian of a test is a test**: smooth and compactly supported. -/
theorem laplacian_isTest (φ : Space → ℂ) (hφ : IsTest φ) : IsTest (Δ φ) := by
  rw [slotIface_laplacian_eq]
  refine ⟨?_, ?_⟩
  · have hD : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 φ) :=
      hφ.1.iteratedFDeriv_right (by simp)
    exact ContDiff.sum fun i _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space) ℂ
        ![(stdOrthonormalBasis ℝ Space) i, (stdOrthonormalBasis ℝ Space) i]).contDiff.comp hD
  · refine (hφ.2.iteratedFDeriv (𝕜 := ℝ) 2).mono fun x hx => ?_
    contrapose hx
    rw [Function.notMem_support] at hx ⊢
    simp [hx]

/-- **Bridge to the harmonic-tangent hypothesis `harm`.** The two slot limits along the full
tangent sequence and the convergence of the pair forms along a subsequence `σ` to a form `Λ` give
`Λ(Δφ, h) = 0` and `Λ(φ, Δh) = 0` for all tests, by uniqueness of limits along `σ`. -/
theorem harm_of_slot_limits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {σ : ℕ → ℕ}
    (hσ : StrictMono σ) {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (lim : ∀ φ h, IsTest φ → IsTest h →
      Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)))
    (slot : ∀ φ h, IsTest φ → IsTest h →
      Tendsto (fun i => pairForm (F i) (Δ φ) h) atTop (𝓝 0) ∧
        Tendsto (fun i => pairForm (F i) φ (Δ h)) atTop (𝓝 0)) :
    ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0 := by
  intro φ h hφ hh
  have hs : Tendsto σ atTop atTop := hσ.tendsto_atTop
  exact ⟨tendsto_nhds_unique (lim _ _ (laplacian_isTest φ hφ) hh) ((slot φ h hφ hh).1.comp hs),
    tendsto_nhds_unique (lim _ _ hφ (laplacian_isTest h hh)) ((slot φ h hφ hh).2.comp hs)⟩

/-- The substitution `x = r ξ` in one slot integral of a scaled family:
`∫ ψ(ξ) a F(r ξ) dξ = (a r⁻³) ∫ ψ(x/r) F(x) dx` for `r > 0`. -/
private theorem slotIface_integral_scale {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : Space → H) (a : ℝ) {r : ℝ} (hr : 0 < r)
    (ψ : Space → ℂ) :
    ∫ ξ, ψ ξ • ((a : ℂ) • F (r • ξ)) =
      ((a * (r ^ 3)⁻¹ : ℝ) : ℂ) • ∫ x, ψ (r⁻¹ • x) • F x := by
  have hd : Module.finrank ℝ Space = 3 := by simp
  have hsub := Measure.integral_comp_smul (volume : Measure Space)
    (fun x => ψ (r⁻¹ • x) • F x) r
  rw [hd, abs_of_pos (inv_pos.2 (pow_pos hr 3))] at hsub
  simp only [inv_smul_smul₀ hr.ne'] at hsub
  have hcomm : (fun ξ => ψ ξ • ((a : ℂ) • F (r • ξ))) = fun ξ => (a : ℂ) • (ψ ξ • F (r • ξ)) :=
    funext fun ξ => smul_comm _ _ _
  rw [hcomm, integral_smul, hsub, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  exact (Complex.ofReal_mul _ _).symm

/-- **Scaling of a pair form.** For `r > 0`,
`Λ_{a F(r ·)}(φ, h) = a² r⁻⁶ Λ_F(φ(·/r), h(·/r))`. -/
private theorem slotIface_pairForm_scale {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : Space → H) (a : ℝ) {r : ℝ} (hr : 0 < r)
    (φ h : Space → ℂ) :
    pairForm (fun ξ => (a : ℂ) • F (r • ξ)) φ h =
      ((a * (r ^ 3)⁻¹) ^ 2 : ℝ) * pairForm F (fun x => φ (r⁻¹ • x)) (fun x => h (r⁻¹ • x)) := by
  unfold pairForm
  rw [slotIface_integral_scale F a hr h, slotIface_integral_scale F a hr φ, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
  push_cast
  ring

end ThermalCrystals.Ground.SlotHarmonic

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

variable {Λ : Lattice}

/-- `lp.single 2 k` as a linear isometry into the `ℓ²` sum. -/
private def slotIface_singleIsometry {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)] (k : ι) :
    G k →ₗᵢ[ℂ] lp G 2 where
  toLinearMap := lp.lsingle 2 k
  norm_map' := lp.norm_single (by norm_num) k

/-- Placing a family in slot `k` of an `ℓ²` sum of Hilbert spaces does not change its pair
form. -/
private theorem slotIface_pairForm_single {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)] [∀ k, CompleteSpace (G k)]
    (k : ι) (F : Space → G k) (φ h : Space → ℂ) :
    pairForm (fun x => lp.single 2 k (F x)) φ h = pairForm F φ h := by
  let L := slotIface_singleIsometry G k
  have hint : ∀ ψ : Space → ℂ, ∫ x, ψ x • lp.single 2 k (F x) = L (∫ x, ψ x • F x) := by
    intro ψ
    rw [← L.integral_comp_comm]
    exact integral_congr_ae (ae_of_all _ fun x => (lp.single_smul 2 k (ψ x) (F x)).symm)
  unfold pairForm
  beta_reduce
  rw [← L.inner_map_map]
  congr 1
  · exact hint h
  · exact hint φ

/-- **Interface identity.** Placing a column family in one slot of the `ℓ²` sum does not change
its pair form. -/
theorem tangentColumn_pairForm {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (r : ℕ → ℝ) (j : ℕ → ℕ) (i : ℕ) (φ h : Space → ℂ) :
    pairForm (G.tangentColumn c r j i) φ h =
      pairForm ((G.ensemble (j i)).scaledColumn c (r i)) φ h :=
  slotIface_pairForm_single _ (j i) _ φ h

/-- **Scaling identity.** For `r > 0`, the pair form of the scaled column
`F*(ξ) = (r³/M)^{1/2} F(r ξ)` is `Λ_{F*}(φ, h) = (r³ M)⁻¹ Λ_F(φ(·/r), h(·/r))`, where `F` is the
chart column and `M = M_E(r)` the finite-volume Gaussian mass. -/
theorem scaledColumn_pairForm {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (c : Phys) (r : ℝ) (hr : 0 < r) (φ h : Space → ℂ) :
    pairForm (E.scaledColumn c r) φ h =
      (((r ^ 3 * (E.gaussMass c r).toReal)⁻¹ : ℝ) : ℂ) *
        pairForm (E.chartColumn c) (fun x => φ (r⁻¹ • x)) (fun x => h (r⁻¹ • x)) := by
  have hsc : E.scaledColumn c r =
      fun ξ => ((Real.sqrt (r ^ 3 / (E.gaussMass c r).toReal) : ℝ) : ℂ) •
        E.chartColumn c (r • ξ) := rfl
  rw [hsc, slotIface_pairForm_scale _ _ hr]
  congr 2
  have hr3 : r ^ 3 ≠ 0 := (pow_pos hr 3).ne'
  have hm : 0 ≤ r ^ 3 / (E.gaussMass c r).toReal :=
    div_nonneg (pow_pos hr 3).le ENNReal.toReal_nonneg
  have hcancel : r ^ 3 * (r ^ 3)⁻¹ = 1 := mul_inv_cancel₀ hr3
  rw [mul_pow, Real.sq_sqrt hm]
  calc r ^ 3 / (E.gaussMass c r).toReal * ((r ^ 3)⁻¹) ^ 2
      = (r ^ 3 * (r ^ 3)⁻¹) * ((r ^ 3)⁻¹ * ((E.gaussMass c r).toReal)⁻¹) := by ring
    _ = (r ^ 3 * (E.gaussMass c r).toReal)⁻¹ := by rw [hcancel, one_mul, mul_inv]

/-- **Scaling of the Laplacian.** For a `C²` function, `Δ(φ(s ·)) = s² (Δφ)(s ·)`. -/
theorem laplacian_comp_smul (φ : Space → ℂ) (hφ : ContDiff ℝ 2 φ) (s : ℝ) :
    Δ (fun x => φ (s • x)) = fun x => (s ^ 2 : ℝ) • (Δ φ) (s • x) := by
  let L : Space →L[ℝ] Space := s • ContinuousLinearMap.id ℝ Space
  have hfun : (fun x => φ (s • x)) = φ ∘ L := rfl
  rw [hfun, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  funext x
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.iteratedFDeriv_comp_right hφ x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv : (fun k => L (![(stdOrthonormalBasis ℝ Space) i, (stdOrthonormalBasis ℝ Space) i] k)) =
      fun k => s • ![(stdOrthonormalBasis ℝ Space) i, (stdOrthonormalBasis ℝ Space) i] k := rfl
  rw [hv, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl

end ThermalCrystals.Ground

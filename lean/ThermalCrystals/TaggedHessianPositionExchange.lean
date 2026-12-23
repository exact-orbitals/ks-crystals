module

public import ThermalCrystals.TaggedHessianCoulombTerm
public import ThermalCrystals.L2Norm

/-! # Exchanging the old and the new position of the moved electron

The squared change of a potential `V` when electron 0 moves is integrated over the configuration
and the new position. Exchanging the old and the new position preserves this integral. Afterwards
the wave function is evaluated at the configuration `x`, and the squared change of `V` is
integrated over the new position `r`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier


/-! ### The exchange of the two positions -/

section Swap

variable {N : ℕ}

/-- Electron 0 moves to the extra position, and its old position is recorded. -/
def tagSwap (hN : 1 ≤ N) (p : SectorConfig N × (Cell × Fin 2)) : SectorConfig N × (Cell × Fin 2) :=
  (Function.update p.1 ⟨0, hN⟩ p.2, p.1 ⟨0, hN⟩)

theorem tagSwap_involutive (hN : 1 ≤ N) (p : SectorConfig N × (Cell × Fin 2)) :
    tagSwap hN (tagSwap hN p) = p := by
  obtain ⟨q, r⟩ := p
  simp [tagSwap]

theorem measurable_tagSwap (hN : 1 ≤ N) : Measurable (tagSwap hN) :=
  measurable_update'.prodMk ((measurable_pi_apply _).comp measurable_fst)

/-- The exchange of the two positions as a measurable equivalence. -/
def tagSwapEquiv (hN : 1 ≤ N) : SectorConfig N × (Cell × Fin 2) ≃ᵐ SectorConfig N × (Cell × Fin 2) where
  toFun := tagSwap hN
  invFun := tagSwap hN
  left_inv := tagSwap_involutive hN
  right_inv := tagSwap_involutive hN
  measurable_toFun := measurable_tagSwap hN
  measurable_invFun := measurable_tagSwap hN

private theorem coordinate_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun p : (α × β) × α => ((p.2, p.1.2), p.1.1))
      ((μ.prod ν).prod μ) ((μ.prod ν).prod μ) := by
  have h1 := measurePreserving_prodAssoc μ ν μ
  have h2 : MeasurePreserving (Prod.swap : α × (β × α) → (β × α) × α) (μ.prod (ν.prod μ)) ((ν.prod μ).prod μ) :=
    Measure.measurePreserving_swap
  have h3 : MeasurePreserving (Prod.map (Prod.swap : β × α → α × β) id) ((ν.prod μ).prod μ) ((μ.prod ν).prod μ) :=
    (Measure.measurePreserving_swap).prod (MeasurePreserving.id μ)
  exact (h3.comp (h2.comp h1))

theorem measurePreserving_tagSwap (S : Lattice) (hN : 1 ≤ N) :
    MeasurePreserving (tagSwap hN) ((fermionConfigMeasure S N).prod (spaceSpinMeasure S))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  let μ := spaceSpinMeasure S
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cell × Fin 2) 0)
  have he : MeasurePreserving e (fermionConfigMeasure S (n+1)) (μ.prod (fermionConfigMeasure S n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  have h0 : MeasurePreserving (Prod.map e id) ((fermionConfigMeasure S (n+1)).prod μ)
      ((μ.prod (fermionConfigMeasure S n)).prod μ) := he.prod (MeasurePreserving.id μ)
  have h1 : MeasurePreserving (Prod.map e.symm id) ((μ.prod (fermionConfigMeasure S n)).prod μ)
      ((fermionConfigMeasure S (n+1)).prod μ) := he.symm.prod (MeasurePreserving.id μ)
  have hT := h1.comp ((coordinate_swap μ (fermionConfigMeasure S n)).comp h0)
  convert hT using 1
  funext p
  obtain ⟨q, r⟩ := p
  simp only [Function.comp_apply, Prod.map_apply, id_eq, tagSwap]
  refine Prod.ext ?_ rfl
  change Function.update q 0 r = placeTag 0 (q ∘ Fin.succ) r
  rw [placeTag_zero_update]

/-- The exchange of the old and the new position preserves integrals over both. -/
theorem lintegral_tagSwap (S : Lattice) (hN : 1 ≤ N) (F : SectorConfig N × (Cell × Fin 2) → ℝ≥0∞)
    (hF : AEMeasurable F ((fermionConfigMeasure S N).prod (spaceSpinMeasure S))) :
    (∫⁻ q, ∫⁻ r, F (q, r) ∂spaceSpinMeasure S ∂fermionConfigMeasure S N) =
      ∫⁻ x, ∫⁻ r, F (Function.update x ⟨0, hN⟩ r, x ⟨0, hN⟩) ∂spaceSpinMeasure S ∂fermionConfigMeasure S N := by
  have hm := measurePreserving_tagSwap S hN
  have hF' : AEMeasurable (F ∘ tagSwap hN) ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    hF.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
  rw [← lintegral_prod F hF, ← hm.lintegral_comp_emb (tagSwapEquiv hN).measurableEmbedding F]
  exact lintegral_prod _ hF'

/-- Moving electron 0 to a new position is a quasi measure preserving map. -/
theorem quasiMeasurePreserving_update_zero (S : Lattice) (hN : 1 ≤ N) :
    QuasiMeasurePreserving (fun p : SectorConfig N × (Cell × Fin 2) => Function.update p.1 ⟨0, hN⟩ p.2)
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) (fermionConfigMeasure S N) :=
  Measure.quasiMeasurePreserving_fst.comp (measurePreserving_tagSwap S hN).quasiMeasurePreserving

theorem relocKernel_aestronglyMeasurable (S : Lattice) (hN : 1 ≤ N) {V : SectorConfig N → ℝ}
    (hV : AEStronglyMeasurable V (fermionConfigMeasure S N)) (g : SpinOrbital S) (θ : C(Cell,ℝ))
    (u : FermionSpace S N) :
    AEStronglyMeasurable (relocKernel S hN V g θ u) ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) := by
  have hq := quasiMeasurePreserving_update_zero S hN
  have v1 : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => V p.1)
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    hV.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have v2 : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => V (Function.update p.1 ⟨0, hN⟩ p.2))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) := hV.comp_quasiMeasurePreserving hq
  have dv : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) =>
      ((V p.1 - V (Function.update p.1 ⟨0, hN⟩ p.2) : ℝ) : ℂ))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (v1.sub v2)
  have hg : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => g (p.1 ⟨0, hN⟩))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    ((Lp.stronglyMeasurable g).comp_measurable ((measurable_pi_apply _).comp measurable_fst)).aestronglyMeasurable
  have hθ : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => ((θ p.2.1 : ℝ) : ℂ))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    (Complex.continuous_ofReal.comp (θ.continuous.comp (continuous_fst.comp continuous_snd))).aestronglyMeasurable
  have hu : AEStronglyMeasurable (fun p : SectorConfig N × (Cell × Fin 2) => u.val (Function.update p.1 ⟨0, hN⟩ p.2))
      ((fermionConfigMeasure S N).prod (spaceSpinMeasure S)) :=
    (Lp.aestronglyMeasurable u.val).comp_quasiMeasurePreserving hq
  exact ((dv.mul hg).mul hθ).mul hu

/-- Moving one electron changes the count in a region by at most one. -/
theorem electronCount_update_le (U : Set Cell) (x : SectorConfig N) (i : Fin N) (r : Cell × Fin 2) :
    electronCount U (Function.update x i r) ≤ 1 + electronCount U x := by
  classical
  have he (z : SectorConfig N) : electronCount U z = ∑ k, U.indicator (fun _ => (1:ℝ)) (z k).1 := by
    simp [electronCount, Set.indicator, Finset.sum_boole]
  rw [he, he, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have rest : ∑ k ∈ Finset.univ.erase i, U.indicator (fun _ => (1:ℝ)) ((Function.update x i r k).1) =
      ∑ k ∈ Finset.univ.erase i, U.indicator (fun _ => (1:ℝ)) (x k).1 :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [rest]
  have h1 : U.indicator (fun _ => (1:ℝ)) ((Function.update x i r i).1) ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have h2 : 0 ≤ U.indicator (fun _ => (1:ℝ)) (x i).1 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  linarith

end Swap

/-! ### Bounds in `[0, ∞]` -/

theorem ofReal_integral_le_lintegral_of_ae_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ)
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

theorem finset_sum_lintegral_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-! ### Potentials of the Gibbs states -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- A function of the configuration for every supercell and Gibbs state. -/
abbrev CellPotential (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Type :=
  ∀ (l : ℕ) (hl : 1 ≤ l), GibbsCell M β l hl → SectorConfig (M.q*l^3) → ℝ

/-! ### The kernel after the exchange -/

theorem enorm_complex_real (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

theorem relocKernel_swap {n : ℕ} (S' : Lattice) (hN : 1 ≤ n) (V : SectorConfig n → ℝ) (g : SpinOrbital S')
    (θ : C(Cell,ℝ)) (u : FermionSpace S' n) (x : SectorConfig n) (r : Cell × Fin 2) :
    ‖relocKernel S' hN V g θ u (Function.update x ⟨0, hN⟩ r, x ⟨0, hN⟩)‖ₑ^2 =
      ‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ^2 * ‖g r‖ₑ^2 *
        (ENNReal.ofReal ((θ (x ⟨0, hN⟩).1)^2) * ‖u.val x‖ₑ^2) := by
  have h1 : Function.update (Function.update x ⟨0, hN⟩ r) ⟨0, hN⟩ (x ⟨0, hN⟩) = x := by simp
  simp only [relocKernel, h1, Function.update_self, eNorm_mul, mul_pow]
  rw [show ‖((V (Function.update x ⟨0, hN⟩ r) - V x : ℝ) : ℂ)‖ₑ = ‖V (Function.update x ⟨0, hN⟩ r) - V x‖ₑ from
    enorm_complex_real _, show ‖((θ (x ⟨0, hN⟩).1 : ℝ) : ℂ)‖ₑ = ‖θ (x ⟨0, hN⟩).1‖ₑ from enorm_complex_real _,
    ← ofReal_norm (θ (x ⟨0, hN⟩).1), ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  ring

theorem countShell_enorm_sq (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S N) :
    ∀ᵐ x ∂fermionConfigMeasure S N, ‖(countShell S N χ j u).val x‖ₑ^2 =
      ENNReal.ofReal (shellCutoff j (∑ i, χ (x i).1)^2) * ‖u.val x‖ₑ^2 := by
  filter_upwards [countMultiplier_ae S χ ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩ u] with x hx
  change ‖(countMultiplier S N χ _ u).val x‖ₑ^2 = _
  rw [hx, eNorm_mul, mul_pow, enorm_complex_real, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]
  rfl

end ThermalCrystals.Interacting

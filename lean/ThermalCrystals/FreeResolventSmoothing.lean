module

public import ThermalCrystals.SpectralLimitResolvent
public import ThermalCrystals.LatticeSums
public import Mathlib.Analysis.Normed.Group.Tannery

/-! The free resolvent on a fibre maps L² into the continuous functions, with a norm that tends to
zero as the shift grows, uniformly over the Brillouin zone. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.SpectralLimit
open Uniqueness
local notation "H" => Lp ℂ 2 μcell
local notation "Modes" => Fin 3 → ℤ

/-- A summable bound of `(kin n + S)⁻²`. -/
def resolventSqMajorant (L : Lattice) (S : ℝ) (n : Modes) : ℝ :=
  min (S⁻¹^2) (powKinMajorant L 2 n)

private theorem majorant_nonneg (L : Lattice) (n : Modes) : 0 ≤ powKinMajorant L 2 n := by
  have hk : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ,Set.mem_pi]
  exact (Real.rpow_nonneg (add_nonneg zero_le_one (kin_nonneg L 0 n)) _).trans
    (rpow_kin_le_powKinMajorant L (s:=2) (by norm_num) hk n)

private theorem shell_summable (L : Lattice) (S : ℝ) : Summable (resolventSqMajorant L S) :=
  Summable.of_nonneg_of_le (fun n => le_min (sq_nonneg _) (majorant_nonneg L n))
    (fun n => min_le_right _ _) (powKinMajorant_summable L (s:=2) (by norm_num))

/-- A bound, common to all fibres, of the free resolvent with shift `S` as a map from L² to the
continuous functions. -/
def freeSmoothingBound (L : Lattice) (S : ℝ) := Real.sqrt (∑' n, resolventSqMajorant L S n)

theorem freeSmoothingBound_tendsto (L : Lattice) :
    Tendsto (freeSmoothingBound L) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕:=atTop) (f:=resolventSqMajorant L) (g:=fun _ : Modes => (0:ℝ))
    (powKinMajorant_summable L (s:=2) (by norm_num))
  have ht (n : Modes) : Tendsto (fun S => resolventSqMajorant L S n) atTop (𝓝 0) := by
    have hl := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).min (tendsto_const_nhds (x:=powKinMajorant L 2 n))
    simpa [resolventSqMajorant,min_eq_left (majorant_nonneg L n)] using hl
  have hlim := h ht (.of_forall fun S n => by
    change ‖min (S⁻¹^2) _‖ ≤ _
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (majorant_nonneg L n))]
    exact min_le_right _ _)
  unfold freeSmoothingBound
  simpa only [tsum_zero,Real.sqrt_zero] using hlim.sqrt

private theorem inv_sq_le_shell (L : Lattice) (κ : BZ) {S : ℝ} (hS : 1 ≤ S) (n : Modes) :
    ((L.kin κ.val n+S)⁻¹)^2 ≤ resolventSqMajorant L S n := by
  have h0 := kin_nonneg L κ.val n
  have hS0 : 0 < S := by linarith
  apply le_min
  · apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ hS0 (by linarith)
  · have hm := rpow_kin_le_powKinMajorant L (s:=2) (by norm_num) κ.property n
    rw [Real.rpow_neg (by positivity),Real.rpow_two,← inv_pow] at hm
    refine le_trans ?_ hm
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ (by positivity) (by linarith)

theorem freeGap (L : Lattice) (κ : BZ) {S : ℝ} (hS : 1 ≤ S) (i : ℕ) :
    1 ≤ (freeEigenbasis L κ.val).ε i+S := by
  change 1 ≤ L.kin κ.val (freeEnum i)+S
  linarith [kin_nonneg L κ.val (freeEnum i)]

/-- The free resolvent on the fibre at `κ` with shift `S`. -/
abbrev freeResolvent (L : Lattice) (κ : BZ) (S : ℝ) (hS : 1 ≤ S) :=
  spectralResolvent (freeEigenbasis L κ.val) S (freeGap L κ hS)

theorem exists_freeResolventRep (L : Lattice) (κ : BZ) (S : ℝ) (hS : 1 ≤ S) (x : H) :
    ∃ F : C(Cell,ℂ), (ContinuousMap.toLp 2 μcell ℂ F = freeResolvent L κ S hS x) ∧
      ‖F‖ ≤ freeSmoothingBound L S * ‖x‖ := by
  let E := freeEigenbasis L κ.val
  let b := hilbertBasis E
  let z := b.repr x
  let w := fun i : ℕ => (L.kin κ.val (freeEnum i)+S)⁻¹
  let T := fun i : ℕ => ((w i:ℂ)*z i) • UnitAddTorus.mFourier (freeEnum i)
  have hw (i) : 0 ≤ w i := inv_nonneg.mpr (by linarith [kin_nonneg L κ.val (freeEnum i)])
  have hT (i) : ‖T i‖ = w i * ‖z i‖ := by
    simp only [T,norm_smul,UnitAddTorus.mFourier_norm,mul_one,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hw i)]
  have hb := freeEnum.summable_iff.mpr (shell_summable L S)
  have hz : HasSum (fun i : ℕ => ‖z i‖^2) (‖x‖^2) := by
    simpa [z] using lp.hasSum_norm (p:=2) (by norm_num) (b.repr x)
  have hB (s : Finset ℕ) : (∑ i ∈ s, w i*‖z i‖) ≤ freeSmoothingBound L S * ‖x‖ := by
    apply (Real.sum_mul_le_sqrt_mul_sqrt s w (fun i => ‖z i‖)).trans
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · calc
        ∑ i ∈ s, (w i)^2 ≤ ∑ i ∈ s, resolventSqMajorant L S (freeEnum i) := Finset.sum_le_sum
          fun i _ => inv_sq_le_shell L κ hS _
        _ ≤ ∑' i, resolventSqMajorant L S (freeEnum i) := hb.sum_le_tsum _ (fun i _ => le_min (sq_nonneg _) (majorant_nonneg L _))
        _ = _ := freeEnum.tsum_eq _
    · rw [← Real.sqrt_sq (norm_nonneg x)]
      rw [← hz.tsum_eq]
      exact Real.sqrt_le_sqrt (hz.summable.sum_le_tsum s (fun i _ => sq_nonneg _))
  have hs : Summable (fun i => ‖T i‖) := by
    simp only [hT]
    exact summable_of_sum_le (fun i => mul_nonneg (hw i) (norm_nonneg _)) hB
  have ht := hs.of_norm.hasSum
  refine ⟨∑' i, T i,?_,(norm_tsum_le_tsum_norm hs).trans ?_⟩
  · have hsum := ht.mapL (ContinuousMap.toLp 2 μcell ℂ)
    apply hsum.unique
    apply ((b.hasSum_repr (freeResolvent L κ S hS x))).congr_fun
    intro i
    rw [show b.repr (freeResolvent L κ S hS x) i = ((w i:ℂ)*z i) from spectralResolvent_coeff E S _ x i]
    dsimp only [T]
    rw [map_smul]
    congr 1
    rw [show b i = eigenvector E i from hilbertBasis_apply E i]
    apply Lp.ext
    exact ((E.memL2 i).coeFn_toLp).trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μcell
      (UnitAddTorus.mFourier (freeEnum i))).symm
  · simp only [hT]
    exact Real.tsum_le_of_sum_le (fun i => mul_nonneg (hw i) (norm_nonneg _)) hB

/-- The continuous representative of the free resolvent applied to `x`. -/
def freeResolventRep (L : Lattice) (κ : BZ) (S : ℝ) (hS : 1 ≤ S) (x : H) : C(Cell,ℂ) :=
  (exists_freeResolventRep L κ S hS x).choose

private theorem continuousRep_eq (L : Lattice) (κ : BZ) (S : ℝ) (hS : 1 ≤ S) (x : H) :
    ContinuousMap.toLp 2 μcell ℂ (freeResolventRep L κ S hS x) = freeResolvent L κ S hS x :=
  (exists_freeResolventRep L κ S hS x).choose_spec.1

/-- The free resolvent as a bounded map from L² into the continuous functions. -/
def freeResolventContinuous (L : Lattice) (κ : BZ) (S : ℝ) (hS : 1 ≤ S) : H →L[ℂ] C(Cell,ℂ) :=
  letI : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  LinearMap.mkContinuous
    { toFun := freeResolventRep L κ S hS
      map_add' := fun x y => by
        apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) μcell
        rw [map_add,continuousRep_eq,continuousRep_eq,continuousRep_eq,map_add]
      map_smul' := fun c x => by
        apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) μcell
        rw [map_smul,continuousRep_eq,continuousRep_eq,map_smul]
        rfl }
    (freeSmoothingBound L S) (fun x => (exists_freeResolventRep L κ S hS x).choose_spec.2)

/-- The free resolvent as a bounded map from L² into L∞. -/
def freeResolventTop (L : Lattice) (κ : BZ) (S : ℝ) (hS : 1 ≤ S) : H →L[ℂ] Lp ℂ ∞ μcell :=
  (ContinuousMap.toLp ∞ μcell ℂ).comp (freeResolventContinuous L κ S hS)

/-- The map into L∞ agrees almost everywhere with the free resolvent on L². -/
theorem freeResolventTop_ae (L : Lattice) (κ : BZ) (S : ℝ) (hS : 1 ≤ S) (x : H) :
    (freeResolventTop L κ S hS x : Cell → ℂ) =ᵐ[μcell]
      (spectralResolvent (freeEigenbasis L κ.val) S (freeGap L κ hS) x : Cell → ℂ) := by
  let F := freeResolventRep L κ S hS x
  change (ContinuousMap.toLp ∞ μcell ℂ F : Cell → ℂ) =ᵐ[μcell] (freeResolvent L κ S hS x : Cell → ℂ)
  rw [← continuousRep_eq]
  exact (ContinuousMap.coeFn_toLp (p:=∞) (𝕜:=ℂ) μcell F).trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μcell F).symm

theorem freeResolventTop_coeff (L : Lattice) (κ : BZ) (S : ℝ) (hS : 1 ≤ S) (x : H) (n : Modes) :
    coeff (freeResolventTop L κ S hS x : Cell → ℂ) n =
      (((L.kin κ.val n + S)⁻¹ : ℝ) : ℂ) * coeff x n := by
  let E := freeEigenbasis L κ.val
  have he (y : H) (i : ℕ) : (hilbertBasis E).repr y i = coeff y (freeEnum i) := by
    rw [HilbertBasis.repr_apply_apply,hilbertBasis_apply,eigenvector_inner]
    exact inner2_eq_coeff _ _
  have h := spectralResolvent_coeff E S (freeGap L κ hS) x (freeEnum.symm n)
  rw [he,he,freeEnum.apply_symm_apply] at h
  rw [coeff_congr_ae (freeResolventTop_ae L κ S hS x)]
  simpa [E,freeEigenbasis] using h

theorem freeResolventTop_norm_le (L : Lattice) (κ : BZ) (S : ℝ) (hS : 1 ≤ S) :
    ‖freeResolventTop L κ S hS‖ ≤ freeSmoothingBound L S := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  let F := freeResolventRep L κ S hS x
  have hF : ‖F‖ ≤ freeSmoothingBound L S * ‖x‖ := (exists_freeResolventRep L κ S hS x).choose_spec.2
  change ‖ContinuousMap.toLp ∞ μcell ℂ F‖ ≤ _
  apply le_trans _ hF
  have hh := Lp.norm_le_of_ae_bound (f:=ContinuousMap.toLp ∞ μcell ℂ F) (norm_nonneg F) (by
    filter_upwards [ContinuousMap.coeFn_toLp (p:=∞) (𝕜:=ℂ) μcell F] with t ht
    rw [ht]; exact F.norm_coe_le_norm t)
  simpa using hh

theorem eventually_norm_freeResolventTop_lt (L : Lattice) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ S : ℝ in atTop, ∃ hS : 1 ≤ S, ∀ κ : BZ, ‖freeResolventTop L κ S hS‖ < d := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(freeSmoothingBound_tendsto L).eventually_lt_const hd]
    with S hS hC
  exact ⟨hS,fun κ => (freeResolventTop_norm_le L κ S hS).trans_lt hC⟩

end ThermalCrystals.SpectralLimit

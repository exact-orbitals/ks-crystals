module

public import ThermalCrystals.FreeResolventSmoothing
public import ThermalCrystals.Uniqueness.FourierFinite

/-! Uniform convergence of the Fourier series of a function with bounded kinetic graph norm, with
an error that depends only on the lattice. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
open Uniqueness SpectralLimit
local notation "Mode" => Fin 3 → ℤ
local notation "U" => C(Cell,ℂ)
local notation "H" => Lp ℂ 2 μcell

/-- The partial Fourier sum over the finite set `Q` of modes. -/
def fourierSection (Q : Finset Mode) (f : Cell → ℂ) : U :=
  ∑ n ∈ Q, coeff f n • UnitAddTorus.mFourier n

/-- The square root of the sum of the squared inverse kinetic weights over the modes outside `Q`.
-/
def fourierGraphTail (L : Lattice) (Q : Finset Mode) : ℝ :=
  Real.sqrt (∑' n : {n // n ∉ Q}, powKinMajorant L 2 n.val)

theorem fourierGraphTail_tendsto (L : Lattice) :
    Tendsto (fourierGraphTail L) atTop (𝓝 0) := by
  unfold fourierGraphTail
  simpa only [Real.sqrt_zero] using (tendsto_tsum_compl_atTop_zero (powKinMajorant L 2)).sqrt

private theorem graph_sum {L : Lattice} {κ : BZ} {f : Cell → ℂ} (A : H)
    (graph : ∀ n, coeff A n = ((1+L.kin κ.val n : ℝ):ℂ)*coeff f n) (J : Set Mode) :
    Summable (fun n : J => ‖coeff f n.val‖) ∧
    (∑' n : J, ‖coeff f n.val‖) ≤ Real.sqrt (∑' n : J, powKinMajorant L 2 n.val)*‖A‖ := by
  let w n := (1+L.kin κ.val n)⁻¹
  let z n := ‖coeff A n‖
  have hw n : 0 ≤ w n := inv_nonneg.mpr (by linarith [kin_nonneg L κ.val n])
  have hm n : w n^2 ≤ powKinMajorant L 2 n := by
    have h := rpow_kin_le_powKinMajorant L (s:=2) (by norm_num) κ.property n
    simpa [w,Real.rpow_neg (by linarith [kin_nonneg L κ.val n] : (0:ℝ) ≤ 1+L.kin κ.val n),Real.rpow_two] using h
  have pos n := (sq_nonneg (w n)).trans (hm n)
  have M := (powKinMajorant_summable L (s:=2) (by norm_num)).subtype (· ∈ J)
  have zsum : HasSum (fun n => z n ^2) (‖A‖^2) := by
    have h := lp.hasSum_norm (p:=2) (by norm_num) ((UnitAddTorus.mFourierBasis (d:=Fin 3)).repr A)
    have hn : ‖(UnitAddTorus.mFourierBasis (d:=Fin 3)).repr A‖ = ‖A‖ :=
      (UnitAddTorus.mFourierBasis (d:=Fin 3)).repr.norm_map A
    simpa only [z, coeff_coeFn_eq_repr, ENNReal.toReal_ofNat, Real.rpow_two, hn] using h
  have zid n : ‖coeff f n‖ = w n*z n := by
    have h := congrArg norm (graph n)
    have ht : 0 < 1+L.kin κ.val n := by linarith [kin_nonneg L κ.val n]
    dsimp only [w,z]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le] at h
    rw [h,inv_mul_cancel_left₀ ht.ne']
  have bound (s : Finset J) : (∑ n ∈ s, ‖coeff f n.val‖) ≤
      Real.sqrt (∑' n : J, powKinMajorant L 2 n.val)*‖A‖ := by
    simp only [zid]
    apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun n : J => w n.val) (fun n => z n.val)).trans
    have wsum : (∑ i ∈ s, w i.val^2) ≤ ∑' n : J, powKinMajorant L 2 n.val :=
      (Finset.sum_le_sum fun (i : J) _ => hm i.val).trans (M.sum_le_tsum s (fun i _ => pos i.val))
    apply mul_le_mul (Real.sqrt_le_sqrt wsum) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hs := (zsum.summable.subtype (· ∈ J)).sum_le_tsum s (fun _ _ => sq_nonneg _)
    have hJ := (tsum_comp_le_tsum_of_inj zsum.summable (fun _ => sq_nonneg _)
      (show Function.Injective (fun i : J => i.val) from Subtype.val_injective)).trans_eq zsum.tsum_eq
    exact (Real.sqrt_le_sqrt (hs.trans hJ)).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hs := summable_of_sum_le (fun n : J => norm_nonneg (coeff f n.val)) bound
  exact ⟨hs,hs.tsum_le_of_sum_le bound⟩

/-- If `(1 + T(κ)) f` is in `L²`, then `f` has a continuous representative, and its partial
Fourier sums converge uniformly with an error independent of `κ`. -/
theorem graph_fourier_representative {L : Lattice} {κ : BZ} {f : Cell → ℂ}
    (hf : MemLp f 2 μcell) (A : H)
    (graph : ∀ n, coeff A n = ((1+L.kin κ.val n : ℝ):ℂ)*coeff f n) :
    ∃ F : U, (F : Cell → ℂ) =ᵐ[μcell] f ∧ ∀ Q,
      ‖F - fourierSection Q f‖ ≤ fourierGraphTail L Q * ‖A‖ := by
  classical
  let T (n : Mode) := coeff f n • UnitAddTorus.mFourier n
  have tn n : ‖T n‖ = ‖coeff f n‖ := by simp [T,norm_smul,UnitAddTorus.mFourier_norm]
  have hn : Summable (fun n => ‖T n‖) := by
    simp only [tn]
    have h := (graph_sum A graph (univ : Set Mode)).1
    exact (Equiv.subtypeUnivEquiv (fun i : Mode => (Set.mem_univ i))).summable_iff.mp h
  let F := ∑' n, T n
  have hh := hn.of_norm.hasSum
  have hL := hh.mapL (ContinuousMap.toLp 2 μcell ℂ)
  have eq : ContinuousMap.toLp 2 μcell ℂ F = cellToLp hf := by
    apply hL.unique
    have Hf := (UnitAddTorus.mFourierBasis (d:=Fin 3)).hasSum_repr (cellToLp hf)
    refine Hf.congr_fun fun n => ?_
    dsimp only [T]
    rw [map_smul,←coeff_eq_repr hf n,UnitAddTorus.coe_mFourierBasis]
    rfl
  refine ⟨F, (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μcell F).symm.trans (eq ▸ hf.coeFn_toLp),?_⟩
  intro Q
  have tail := graph_sum A graph {i | i ∉ Q}
  have split := (hn.of_norm.sum_add_tsum_subtype_compl Q).trans hh.tsum_eq
  change (∑ i ∈ Q, T i) + (∑' i : {i // i ∉ Q}, T i.val) = F at split
  change ‖F-(∑ i ∈ Q,T i)‖ ≤ _
  rw [←split,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (hn.subtype (· ∉ Q))).trans
  simp only [tn]
  exact tail.2

end ThermalCrystals.PrescribedDensity

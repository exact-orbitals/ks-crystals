import ThermalCrystals.ContinuumTargetSpectralOrbitals
import ThermalCrystals.ContinuumTargetSpectralCompression

/-! Quantitative approximation of full spatial diagonals by finite positive
Fourier tests, for signed as well as positive occupation weights. -/

noncomputable section
open MeasureTheory Filter Topology
namespace ThermalCrystals.ContinuumTarget
open Uniqueness
local notation "U" => C(Cell,ℂ)
local notation "R" => C(Cell,ℝ)
local notation "H" => Lp ℂ 2 μcell
local instance : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance

/-- Canonical continuous version, independent of the graph bound used
in its construction. -/
def continuousOrbital {L : Lattice} {v : Cell → ℝ} {k} (E : Eigenbasis L v k) (i : ℕ) : U :=
  Classical.epsilon fun F : U => (F : Cell → ℂ) =ᵐ[μcell] E.φ i

private theorem orbital_unique {L : Lattice} {v : Cell → ℝ} {k} {E : Eigenbasis L v k} {i}
    {F : U} (hf : (F : Cell → ℂ) =ᵐ[μcell] E.φ i) : continuousOrbital E i = F := by
  have hg := Classical.epsilon_spec (p := fun G : U => (G : Cell → ℂ) =ᵐ[μcell] E.φ i) ⟨F,hf⟩
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq (μ:=μcell) (hg.trans hf.symm)
    (continuousOrbital E i).continuous F.continuous)

/-- The continuous band representatives and all Fourier projection errors
are bounded by the same polynomial in band energy. -/
theorem continuousOrbital_ball (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ B > (0:ℝ), ∀ {v : Cell → ℝ} (hv : MemLp v 2 μcell), lpNorm v 2 μcell ≤ W →
      ∀ κ : BZ, ∀ E : Eigenbasis L v κ.val, ∀ i,
        ((continuousOrbital E i : Cell → ℂ) =ᵐ[μcell] E.φ i) ∧
        ‖continuousOrbital E i‖ ≤ fourierGraphTail L ∅*(B*(1+|E.ε i|)) ∧
        ∀ Q, ‖continuousOrbital E i-fourierSection Q (E.φ i)‖ ≤
          fourierGraphTail L Q*(B*(1+|E.ε i|)) := by
  obtain ⟨B,hB,ball⟩ := eigenbasis_fourier_ball L hW
  refine ⟨B,hB,?_⟩
  intro v hv hb κ E i
  obtain ⟨F,he,hf⟩ := ball hv hb κ E i
  rw [orbital_unique he]
  exact ⟨he,by simpa [fourierSection] using hf ∅,hf⟩

def orbitalSquare (u : U) : R := ⟨fun x => ‖u x‖^2, u.continuous.norm.pow 2⟩

/-- Signed spectral orbital diagonal as a real continuous function. -/
def weightedFibre {L : Lattice} {v : Cell → ℝ} {κ} (E : Eigenbasis L v κ) (a : ℕ → ℝ) : R :=
  ∑' i, a i • orbitalSquare (continuousOrbital E i)

private theorem abs_square_sub (u v : ℂ) :
    |‖u‖^2-‖v‖^2| ≤ ‖u-v‖*(2*‖u‖+‖u-v‖) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := norm_sub_norm_le v u
  rw [norm_sub_rev] at h
  rw [mul_comm (‖u‖+‖v‖)]
  exact mul_le_mul (abs_norm_sub_norm_le u v) (by linarith) (by positivity) (norm_nonneg _)

private theorem square_series {q a : ℕ → ℝ} (F : ℕ → U) {b : ℝ} (hb : 0 ≤ b)
    (hq : ∀ i, 0 ≤ q i) (hf : ∀ i, ‖F i‖ ≤ b*q i)
    (hs : Summable fun i => |a i| * (q i)^2) :
    Summable (fun i => a i • orbitalSquare (F i)) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (hs.mul_left (b^2))
  rw [norm_smul,Real.norm_eq_abs]
  have hbound : ‖orbitalSquare (F i)‖ ≤ (b*q i)^2 := by
    apply (ContinuousMap.norm_le _ (sq_nonneg _)).mpr
    intro x
    change ‖‖F i x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (((F i).norm_coe_le_norm x).trans (hf i)) 2
  calc
    _ ≤ |a i| * (b*q i)^2 := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = _ := by ring

/-- Absolute convergence of a weighted continuous orbital field in the
uniform norm from the normalized orbital and occupation-moment bounds. -/
theorem weightedFibre_hasSum {L : Lattice} {v : Cell → ℝ} {κ} {E : Eigenbasis L v κ}
    {a q : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hq : ∀ i, 0 ≤ q i)
    (hf : ∀ i, ‖continuousOrbital E i‖ ≤ b*q i)
    (hs : Summable fun i => |a i| * (q i)^2) :
    HasSum (fun i => a i • orbitalSquare (continuousOrbital E i)) (weightedFibre E a) :=
  (square_series _ hb hq hf hs).hasSum

theorem continuousOrbital_ae {L : Lattice} {v : Cell → ℝ} (hv : MemLp v 2 μcell)
    {k : BZ} (E : Eigenbasis L v k.val) (i : ℕ) :
    (continuousOrbital E i : Cell → ℂ) =ᵐ[μcell] E.φ i :=
  ((continuousOrbital_ball L (lpNorm_nonneg (f:=v) (p:=2) (μ:=μcell))).choose_spec.2 hv le_rfl k E i).1

/-- The continuous full spectral diagonal is the exact orbital formula
almost everywhere, for the original continuum eigenfunctions. -/
theorem weightedFibre_ae {L : Lattice} {v : Cell → ℝ} {κ} {E : Eigenbasis L v κ}
    {a q : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hq : ∀ i, 0 ≤ q i)
    (hf : ∀ i, ‖continuousOrbital E i‖ ≤ b*q i)
    (he : ∀ i, (continuousOrbital E i : Cell → ℂ) =ᵐ[μcell] E.φ i)
    (hs : Summable fun i => |a i| * (q i)^2) :
    (weightedFibre E a : Cell → ℝ) =ᵐ[μcell] fun x => ∑' i, a i*‖E.φ i x‖^2 := by
  filter_upwards [ae_all_iff.mpr he] with x hx
  have h := (square_series (continuousOrbital E) hb hq hf hs).hasSum.mapL (ContinuousMap.evalCLM ℝ x)
  apply h.tsum_eq.symm.trans
  exact tsum_congr fun i => congrArg (fun z : ℂ => a i*‖z‖^2) (hx i)

/-- Error of a complete signed spectral diagonal, controlled by the graph
tail and the second absolute occupation moment. -/
theorem weightedFibre_compression_error {L : Lattice} {v : Cell → ℝ} {κ} {E : Eigenbasis L v κ}
    {a q : ℕ → ℝ} {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hq : ∀ i, 0 ≤ q i)
    (hf : ∀ i, ‖continuousOrbital E i‖ ≤ b*q i)
    (Q : Finset (Fin 3 → ℤ)) (err : ∀ i, ‖continuousOrbital E i-fourierSection Q (E.φ i)‖ ≤ t*q i)
    (hs : Summable fun i => |a i| * (q i)^2) (A : H →L[ℂ] H)
    (diag : ∀ i, A (hilbertBasis E i) = (a i:ℂ) • hilbertBasis E i) :
    ‖weightedFibre E a - compressedDiagonal Q (fun _ => 1) A‖ ≤
      (t*(2*b+t))*(∑' i, |a i| * (q i)^2) := by
  have c : 0 ≤ t*(2*b+t) := by positivity
  apply (ContinuousMap.norm_le _ (mul_nonneg c (tsum_nonneg fun _ => by positivity))).mpr
  intro x
  have hs₁ := (square_series (continuousOrbital E) hb hq hf hs).hasSum.mapL (ContinuousMap.evalCLM ℝ x)
  have hs₂ := compressed_diagonal_hasSum E Q (fun _ => 1) A diag x
  have hP i : (fourierSection Q (E.φ i)) x =
      ∑ m ∈ Q, (1:ℂ)*UnitAddTorus.mFourier m x*coeff (E.φ i) m := by
    simp [fourierSection,ContinuousMap.sum_apply,smul_eq_mul,mul_comm]
  change ‖weightedFibre E a x - compressedDiagonal Q (fun _ => 1) A x‖ ≤ _
  have hsub : HasSum (fun i => a i*‖continuousOrbital E i x‖^2 -
      a i*‖∑ m ∈ Q, (1:ℂ)*UnitAddTorus.mFourier m x*coeff (E.φ i) m‖^2)
      (weightedFibre E a x-compressedDiagonal Q (fun _ => 1) A x) := hs₁.sub hs₂
  rw [←hsub.tsum_eq,←tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hsub.summable.norm).trans
    (hsub.summable.norm.tsum_le_tsum (fun i => ?_) (hs.mul_left _))
  change ‖a i*‖continuousOrbital E i x‖^2 - a i*‖_‖^2‖ ≤ _
  rw [←hP,←mul_sub,Real.norm_eq_abs,abs_mul]
  have hd : ‖continuousOrbital E i x - fourierSection Q (E.φ i) x‖ ≤ t*q i :=
    ((continuousOrbital E i-fourierSection Q (E.φ i)).norm_coe_le_norm x).trans (err i)
  have hu := ((continuousOrbital E i).norm_coe_le_norm x).trans (hf i)
  have hdiff := (abs_square_sub _ _).trans (mul_le_mul hd
    (show 2*‖continuousOrbital E i x‖+‖continuousOrbital E i x-fourierSection Q (E.φ i) x‖ ≤
      (2*b+t)*q i by linarith only [hd,hu]) (by positivity) (mul_nonneg ht (hq i)))
  calc
    _ ≤ |a i| * ((t*q i)*((2*b+t)*q i)) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = _ := by ring

end ThermalCrystals.ContinuumTarget

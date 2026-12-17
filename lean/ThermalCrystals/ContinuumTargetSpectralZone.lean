import ThermalCrystals.ContinuumTargetSpectralFields

/-! Spatial versions and normalized Bloch integrals of the actual full
thermal particle and signed energy densities. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
open ForwardRegularity

abbrev densityFibre {L : Lattice} {v : Cell → ℝ} {k} (E : Eigenbasis L v k) (β μ : ℝ) :=
  weightedFibre E (fun i => fd β μ (E.ε i))

abbrev energyFibre {L : Lattice} {v : Cell → ℝ} {k} (E : Eigenbasis L v k) (β μ : ℝ) :=
  weightedFibre E (fun i => E.ε i * fd β μ (E.ε i))

/-- The two spatial representatives agree with the original orbital sums
in normalized Haar measure on the cell. -/
theorem fibre_fields_ae {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : Cell → ℝ} (hv : MemLp v 2 μcell)
    (k : BZ) (E : Eigenbasis L v k.val) :
    ((densityFibre E β μ : Cell → ℝ) =ᵐ[μcell] fibreDensity β μ E) ∧
    ((energyFibre E β μ : Cell → ℝ) =ᵐ[μcell] fun x => ∑' i, (E.ε i*fd β μ (E.ε i))*‖E.φ i x‖^2) := by
  obtain ⟨B,hB,ho⟩ := continuousOrbital_ball L (lpNorm_nonneg (f:=v) (p:=2) (μ:=μcell))
  have h := ho hv le_rfl k E
  let b := fourierGraphTail L ∅ * B
  have hb : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) hB.le
  let q i := 1+|E.ε i|
  have hq i : 0 ≤ q i := by dsimp [q]; positivity
  have hf i : ‖continuousOrbital E i‖ ≤ b*q i := by simpa [b,q,mul_assoc] using (h i).2.1
  constructor
  · apply weightedFibre_ae hb hq hf (fun i => (h i).1)
    simpa [q,abs_of_nonneg (fd_pos ..).le] using fd_polynomial_moment hβ μ hv k.property E 2
  · apply weightedFibre_ae hb hq hf (fun i => (h i).1)
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ (fd_polynomial_moment hβ μ hv k.property E 3)
    intro i
    dsimp only [q]
    rw [abs_mul,abs_of_nonneg (fd_pos ..).le,pow_succ _ 2]
    nlinarith only [mul_nonneg (fd_pos β μ (E.ε i)).le (sq_nonneg (1+|E.ε i|))]

/-- The two actual orbital expansions as norm-convergent sums of
continuous maps, allowing termwise application of bounded spatial tests. -/
theorem fibreOrbital_sums {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : Cell → ℝ} (hv : MemLp v 2 μcell)
    (k : BZ) (E : Eigenbasis L v k.val) :
    HasSum (fun i => fd β μ (E.ε i) • orbitalSquare (continuousOrbital E i)) (densityFibre E β μ) ∧
    HasSum (fun i => (E.ε i*fd β μ (E.ε i)) • orbitalSquare (continuousOrbital E i)) (energyFibre E β μ) := by
  obtain ⟨B,hB,ho⟩ := continuousOrbital_ball L (lpNorm_nonneg (f:=v) (p:=2) (μ:=μcell))
  have h := ho hv le_rfl k E
  let b := fourierGraphTail L ∅ * B
  have hb : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) hB.le
  let q i := 1+|E.ε i|
  have hq i : 0 ≤ q i := by dsimp [q]; positivity
  have hf i : ‖continuousOrbital E i‖ ≤ b*q i := by simpa [b,q,mul_assoc] using (h i).2.1
  constructor
  · apply weightedFibre_hasSum hb hq hf
    simpa [q,abs_of_nonneg (fd_pos ..).le] using fd_polynomial_moment hβ μ hv k.property E 2
  · apply weightedFibre_hasSum hb hq hf
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ (fd_polynomial_moment hβ μ hv k.property E 3)
    intro i
    dsimp only [q]
    rw [abs_mul,abs_of_nonneg (fd_pos ..).le,pow_succ _ 2]
    nlinarith only [mul_nonneg (fd_pos β μ (E.ε i)).le (sq_nonneg (1+|E.ε i|))]

/-- Complete cell-valued thermal densities are continuous on the zone for
every collection of eigenbases of the same local potential. -/
theorem continuous_fibre_fields {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : Cell → ℝ}
    (hv : MemLp v 2 μcell) (E : ∀ k : BZ, Eigenbasis L v k.val) :
    Continuous (fun k => densityFibre (E k) β μ) ∧ Continuous (fun k => energyFibre (E k) β μ) := by
  have seq (k : BZ) (ks : ℕ → BZ) (wk : Tendsto ks atTop (𝓝 k)) :=
    joint_fibre_fields (W:=lpNorm v 2 μcell) (μ:=μ) hβ lpNorm_nonneg (fun n => E (ks n)) (E k)
      (fun _ => (ofReal_lpNorm hv).ge) (ofReal_lpNorm hv).ge (fun _ _ => tendsto_const_nhds) wk
  exact ⟨continuous_iff_continuousAt.mpr fun k => tendsto_nhds_iff_seq_tendsto.mpr fun ks wk => (seq k ks wk).1,
    continuous_iff_continuousAt.mpr fun k => tendsto_nhds_iff_seq_tendsto.mpr fun ks wk => (seq k ks wk).2⟩

/-- The unweighted and energy-weighted full fibre diagonals share a uniform
supremum bound on each fixed potential ball at fixed positive temperature. -/
theorem fibre_fields_ball (L : Lattice) {β W : ℝ} (hβ : 0 < β) (μ : ℝ) (hW : 0 ≤ W) :
    ∃ K : ℝ, ∀ {v : Cell → ℝ} (hv : MemLp v 2 μcell), lpNorm v 2 μcell ≤ W →
      ∀ k : BZ, ∀ E : Eigenbasis L v k.val, ‖densityFibre E β μ‖ ≤ K ∧ ‖energyFibre E β μ‖ ≤ K := by
  obtain ⟨B,hB,ho⟩ := continuousOrbital_ball L hW
  obtain ⟨M,hM⟩ := fd_polynomial_moment_ball L hβ μ hW 3
  let b := fourierGraphTail L ∅ * B
  refine ⟨b^2*M,?_⟩
  intro v hv hw k E
  let q i := 1+|E.ε i|
  have p i : 1 ≤ q i := by dsimp [q]; linarith [abs_nonneg (E.ε i)]
  have h i : ‖continuousOrbital E i‖ ≤ b*q i := by simpa [b,q,mul_assoc] using (ho hv hw k E i).2.1
  have bound (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ fd β μ (E.ε i)*q i) : ‖weightedFibre E a‖ ≤ b^2*M := by
    let m i := b^2*(fd β μ (E.ε i)*(q i)^3)
    have hm := (fd_polynomial_moment hβ μ hv k.property E 3).mul_left (b^2)
    have hd i : ‖a i • orbitalSquare (continuousOrbital E i)‖ ≤ m i := by
      rw [norm_smul,Real.norm_eq_abs]
      have hs : ‖orbitalSquare (continuousOrbital E i)‖ ≤ (b*q i)^2 := by
        apply (ContinuousMap.norm_le _ (sq_nonneg _)).mpr
        intro x
        change ‖‖continuousOrbital E i x‖^2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (((continuousOrbital E i).norm_coe_le_norm x).trans (h i)) 2
      exact (mul_le_mul (ha i) hs (norm_nonneg _) (mul_nonneg (fd_pos ..).le (zero_le_one.trans (p i)))).trans_eq
        (by dsimp [m]; ring)
    have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd hm
    apply (norm_tsum_le_tsum_norm hn).trans
    exact ((hn.tsum_le_tsum hd hm).trans_eq (tsum_mul_left (a:=b^2))).trans
      (mul_le_mul_of_nonneg_left (hM v hv hw k E) (sq_nonneg _))
  constructor
  · exact bound _ fun i => by rw [abs_of_nonneg (fd_pos ..).le]; exact le_mul_of_one_le_right (fd_pos ..).le (p i)
  · apply bound
    intro i
    rw [abs_mul,abs_of_nonneg (fd_pos ..).le,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (fd_pos ..).le
    dsimp [q]
    linarith

end ThermalCrystals.ContinuumTarget

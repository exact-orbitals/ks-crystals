import ThermalCrystals.SectorKinetic
import ThermalCrystals.Uniqueness.Fatou

/-! Transfer of nonnegative short-range form bounds from finite physical-sector Fourier trials. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace ThermalCrystals.PhysicalBoundary

/-- The diagonal kinetic energies of the symmetric Fourier cutoffs converge
with the actual lattice symbol and all spin configurations. -/
theorem sectorKin_truncate_diag_tendsto (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (hu : sectorMemH1 S u) :
    Tendsto (fun k => (sectorKin S (sectorTruncate S k u) (sectorTruncate S k u)).re) atTop
      (𝓝 (sectorKin S u u).re) := by
  classical
  let f (s : SectorSpin N) (n : SectorFreq N) :=
    (sectorSymbol S n : ℂ) * (conj (sectorCoeff S u s n) * sectorCoeff S u s n)
  have proj (k) : sectorKin S (sectorTruncate S k u) (sectorTruncate S k u) =
      ∑ s, ∑ n ∈ sectorCutoff N k, f s n := by
    unfold sectorKin
    apply Finset.sum_congr rfl; intro s _
    rw [tsum_eq_sum (s := sectorCutoff N k) (fun n hn => by simp [sectorCoeff_truncate,hn])]
    apply Finset.sum_congr rfl; intro n hn; simp [f,sectorCoeff_truncate,hn]
  simp_rw [proj]
  have h := tendsto_finsetSum Finset.univ (fun s _ =>
    (sectorKin_summable S hu hu s).hasSum.comp (sectorCutoff_tendsto N))
  exact Complex.continuous_re.continuousAt.tendsto.comp h

/-- A nonnegative potential may be singular on collisions. A form estimate
and integrability on finite Fourier cutoffs imply both conclusions on the
physical H¹ vector with exactly the same constants. -/
theorem sector_nonneg_form_of_cutoffs (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (hu : sectorMemH1 S u) (W : SectorConfig N → ℝ) (hW : ∀ x, 0 ≤ W x) (a b : ℝ)
    (core : ∀ k, let v := sectorTruncate S k u
      Integrable (fun x => W x * ‖v x‖^2) (fermionConfigMeasure S N) ∧
      (∫ x, W x * ‖v x‖^2 ∂fermionConfigMeasure S N) ≤ a*(sectorKin S v v).re+b*‖v‖^2) :
    Integrable (fun x => W x * ‖u x‖^2) (fermionConfigMeasure S N) ∧
      (∫ x, W x * ‖u x‖^2 ∂fermionConfigMeasure S N) ≤ a*(sectorKin S u u).re+b*‖u‖^2 := by
  let v := fun k => sectorTruncate S k u
  let F := fun k (x : SectorConfig N) => W x * ‖v k x‖^2
  let M := a*(sectorKin S u u).re+b*‖u‖^2
  have hv := sectorTruncate_tendsto_L2 S u
  obtain ⟨φ,hφ,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hb : Tendsto (fun k => a*(sectorKin S (v k) (v k)).re+b*‖v k‖^2) atTop (𝓝 M) :=
    ((sectorKin_truncate_diag_tendsto S u hu).const_mul a).add ((hv.norm.pow 2).const_mul b)
  have approx (δ : ℝ) (hδ : 0 < δ) : Integrable (fun x => W x * ‖u x‖^2) (fermionConfigMeasure S N) ∧
      (∫ x, W x * ‖u x‖^2 ∂fermionConfigMeasure S N) ≤ M+δ := by
    obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 ((hb.comp hφ.tendsto_atTop).eventually_lt_const
      (show M < M+δ by linarith))
    let σ (k : ℕ) := φ (k+k₀)
    have tail : Tendsto (fun k : ℕ => k+k₀) atTop atTop := tendsto_add_atTop_nat k₀
    apply Uniqueness.integrable_nonneg_ae_limit_le _ (u := fun k => F (σ k))
    · exact fun k => (core _).1
    · exact fun k x => mul_nonneg (hW x) (sq_nonneg _)
    · filter_upwards [hlim] with x hx
      exact (((hx.comp tail).norm.pow 2).const_mul (W x))
    · exact fun k => (core (σ k)).2.trans (hk₀ (k+k₀) (by omega)).le
  exact ⟨(approx 1 zero_lt_one).1, le_of_forall_pos_le_add fun δ hδ => (approx δ hδ).2⟩

end ThermalCrystals.PhysicalBoundary

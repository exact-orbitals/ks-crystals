import ThermalCrystals.OperatorLayerEntropy
import ThermalCrystals.ProbeFree

/-! A temperature-uniform signed first-moment bound for the actual FD field.
Scalar Gibbs comparison to the empty slot and the uniform kinetic entropy
bound suffice for selecting an occupied window. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.FixedTargetCooling
open OperatorLayerEntropy

/-- The exact FD occupations in zero chemical gauge satisfy a signed
energy bound of order 1/β at fixed integrated kinetic budget. -/
theorem signed_energy_le_kinetic_div (L : Lattice) :
    ∃ C ≥ (0:ℝ), ∀ {v d : Cell → ℝ} {β : ℝ} (B : BlochFDRep L β 0 v d), 0 < β →
      ∀ (γ : (Fin 3 → ℝ) → DensityMatrix) (kin : ∀ k, (γ k).FiniteKinetic L k),
      (∀ᵐ k ∂volume.restrict BZ, ∀ i, (γ k).n i = fd β 0 ((B.E k).ε i)) →
      IntegrableOn (fun k => (γ k).kineticEnergy L k (kin k)) BZ →
      (∀ᵐ k ∂volume.restrict BZ, Summable fun i => fd β 0 ((B.E k).ε i) * (B.E k).ε i) →
      IntegrableOn (fun k => ∑' i, fd β 0 ((B.E k).ε i) * (B.E k).ε i) BZ →
      (∫ k in BZ, ∑' i, fd β 0 ((B.E k).ε i) * (B.E k).ε i) ≤
        ((∫ k in BZ, (γ k).kineticEnergy L k (kin k)) + C)/β := by
  obtain ⟨c,entropy⟩ := entropy_bound L (δ := 1) zero_lt_one
  let C := max c 0
  refine ⟨C,le_max_right _ _,?_⟩
  intro v d β B hβ γ kin law ki es ei
  let : IsFiniteMeasure (volume.restrict BZ) := ⟨by simp [volume_BZ]⟩
  have scalar (t : ℝ) : fd β 0 t * t ≤ fdEntropy (fd β 0 t)/β := by
    have h := fd_gibbs hβ (t := 0) (by norm_num) 0 t
    have hz : fdEntropy 0 = 0 := by simp [fdEntropy, Real.negMulLog]
    simp only [sub_zero,hz,mul_zero,zero_div] at h
    linarith
  have bound : ∀ᵐ k ∂volume.restrict BZ, (∑' i, fd β 0 ((B.E k).ε i)*(B.E k).ε i) ≤
      ((γ k).kineticEnergy L k (kin k)+C)/β := by
    filter_upwards [ae_restrict_mem measurableSet_BZ,law,es] with k hk hn hsum
    have ent := entropy_summable (γ k) L hk (kin k)
    have hocc : Summable (fun i => fdEntropy (fd β 0 ((B.E k).ε i))) := by
      simpa only [DensityMatrix.occupationEntropy,Pi.neg_apply,neg_neg,hn] using ent.neg
    have h := hsum.tsum_le_tsum (fun i => scalar ((B.E k).ε i)) (hocc.div_const β)
    rw [tsum_div_const] at h
    have he := entropy k hk (γ k) (kin k)
    change -(∑' i, -fdEntropy ((γ k).n i)) ≤ _ at he
    rw [tsum_neg,neg_neg,one_mul] at he
    simp_rw [hn] at he
    exact h.trans (div_le_div_of_nonneg_right
      (he.trans (add_le_add_right (le_max_left c 0) _)) hβ.le)
  have hh := integral_mono_ae ei ((ki.add (integrable_const C)).div_const β) bound
  change _ ≤ ∫ k in BZ, ((γ k).kineticEnergy L k (kin k) + C) / β at hh
  rw [integral_div,integral_add ki (integrable_const C),setIntegral_const,Measure.real,volume_BZ] at hh
  simpa using hh

end ThermalCrystals.FixedTargetCooling

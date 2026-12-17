import ThermalCrystals.FixedTargetCoolingZone
import ThermalCrystals.OperatorLayerMass

/-! The cooling mass outside the reciprocal end slabs. Fourier truncation
uses the spin cap on each retained character and the integrated kinetic
cost on its complement. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.FixedTargetCooling
open OperatorLayerMass OperatorLayerMajorization

/-- At any prescribed free-energy threshold the kinetic remainder has
coefficient 1/K, uniformly for every fibre in the continuum zone. -/
theorem fourier_trace_cutoff (L : Lattice) {K : ℝ} (hK : 0 < K) :
    ∃ A ≥ (0 : ℝ), ∀ κ ∈ BZ, ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ,
      γ.trace ≤ A + γ.kineticEnergy L κ hT / K := by
  classical
  obtain ⟨C,hC⟩ := card_kin_le L
  let a := 2 * (C * (1+K)^(3/2:ℝ))
  refine ⟨max a 0,le_max_right _ _,?_⟩
  intro κ hk γ hT
  obtain ⟨hfin,hcard⟩ := hC κ hk K hK.le
  let I := hfin.toFinset
  have hsize : (I.card : ℝ) ≤ C * (1+K)^(3/2:ℝ) := by
    simpa only [I,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ hfin] using hcard
  let low (n : Fin 3 → ℤ) := if n ∈ I then (2:ℝ) else 0
  let energy (n : Fin 3 → ℤ) := L.kin κ n * γ.modeOccupation n
  have hlow : Summable low := summable_of_ne_finset_zero (s := I) fun n hn => ite_eq_right hn
  have hE : Summable energy := kinetic_modes_summable γ L κ hT
  have hm n : γ.modeOccupation n ≤ low n + energy n / K := by
    by_cases hn : n ∈ I
    · have he : 0 ≤ energy n / K := div_nonneg
        (mul_nonneg (kin_nonneg L κ n) (γ.modeOccupation_nonneg n)) hK.le
      simpa [low,hn] using (modeOccupation_le_two γ n).trans (le_add_of_nonneg_right he)
    · have hkn : K ≤ L.kin κ n := by
        have hneg : ¬ L.kin κ n ≤ K := by simpa only [I,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hn
        exact (lt_of_not_ge hneg).le
      simp only [low,hn,ite_false,zero_add]
      exact (le_div_iff₀ hK).mpr ((mul_comm _ K).le.trans
        (mul_le_mul_of_nonneg_right hkn (γ.modeOccupation_nonneg _)))
  have bound := (mode_trace_summable γ).tsum_le_tsum hm (hlow.add (hE.div_const K))
  rw [mode_trace,hlow.tsum_add (hE.div_const K),tsum_div_const] at bound
  have total : ∑' n, energy n = γ.kineticEnergy L κ hT := (kineticEnergy_eq_modes γ L κ hT).symm
  have small : (∑' n, low n) = 2 * I.card := by
    rw [tsum_eq_sum (s := I) (fun n hn => ite_eq_right hn)]
    simp [mul_comm]
  rw [total,small] at bound
  exact bound.trans (add_le_add_left
    ((mul_le_mul_of_nonneg_left hsize (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_left a 0)) _)

/-- Uniform kinetic control and the spin cap bound the mass discarded at the
two opposite faces of the reduced zone. This only uses measurability and
integrability of the trace and kinetic energy of the given occupation field. -/
theorem discarded_trace_bound (L : Lattice) {K : ℝ} (hK : 0 < K) :
    ∃ A ≥ (0 : ℝ), ∀ {s : ℝ}, 0 ≤ s → s ≤ 1/2 →
      ∀ (γ : (Fin 3 → ℝ) → DensityMatrix) (hT : ∀ k, (γ k).FiniteKinetic L k),
      IntegrableOn (fun k => (γ k).trace) BZ →
      IntegrableOn (fun k => (γ k).kineticEnergy L k (hT k)) BZ →
      (∫ k in BZ \ interiorStrip s, (γ k).trace) ≤
        2*s*A + (∫ k in BZ, (γ k).kineticEnergy L k (hT k)) / K := by
  obtain ⟨A,hA,bound⟩ := fourier_trace_cutoff L hK
  refine ⟨A,hA,?_⟩
  intro s hs hs' γ hT traceInt energyInt
  let bad := BZ \ interiorStrip s
  have hab : bad ⊆ BZ := sdiff_subset
  have hmeas : MeasurableSet bad := measurableSet_BZ.diff
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hfin : volume bad < ∞ := (measure_mono hab).trans_lt (volume_BZ ▸ ENNReal.one_lt_top)
  let : IsFiniteMeasure (volume.restrict bad) := ⟨by simpa using hfin⟩
  let kin k := (γ k).kineticEnergy L k (hT k)
  have hi : IntegrableOn kin bad := energyInt.mono_set hab
  have hh := integral_mono_ae (traceInt.mono_set hab) ((integrable_const A).add (hi.div_const K))
    ((ae_restrict_mem hmeas).mono fun k hk => bound k (hab hk) (γ k) (hT k))
  change (∫ k in bad, (γ k).trace) ≤ ∫ k in bad, A + kin k / K at hh
  rw [integral_add (integrable_const A) (hi.div_const K),setIntegral_const,smul_eq_mul,
    integral_div] at hh
  have hv : volume.real bad = 2*s := discarded_zone_volume hs hs'
  rw [hv] at hh
  exact hh.trans (add_le_add_right (div_le_div_of_nonneg_right
    (setIntegral_mono_set energyInt (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      (Filter.Eventually.of_forall fun _ h => hab h)) hK.le) _)

/-- At fixed positive filling and bounded integrated kinetic energy one
strip, chosen before the occupation field, carries at least half the mass. -/
theorem uniform_retained_mass (L : Lattice) {N T : ℝ} (hN : 0 < N) (hT : 0 ≤ T) :
    ∃ s > (0:ℝ), s ≤ 1/2 ∧ ∀ (γ : (Fin 3 → ℝ) → DensityMatrix)
      (kin : ∀ k, (γ k).FiniteKinetic L k),
      IntegrableOn (fun k => (γ k).trace) BZ →
      IntegrableOn (fun k => (γ k).kineticEnergy L k (kin k)) BZ →
      (∫ k in BZ, (γ k).trace) = N →
      (∫ k in BZ, (γ k).kineticEnergy L k (kin k)) ≤ T →
      N/2 ≤ ∫ k in interiorStrip s, (γ k).trace := by
  let K := 4*(T+1)/N
  have hK : 0 < K := by dsimp [K]; positivity
  have hTK : T/K ≤ N/4 := (div_le_iff₀ hK).mpr (by dsimp [K]; field_simp; linarith)
  obtain ⟨A,hA,hcut⟩ := discarded_trace_bound L hK
  let s := min (1/4:ℝ) (N/(8*(A+1)))
  have hs : 0 < s := lt_min (by norm_num) (div_pos hN (by positivity))
  have hs' : s ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hsA : 2*s*A ≤ N/4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8*(A+1))).mp (min_le_right (1/4:ℝ) (N/(8*(A+1))))
    change s * (8*(A+1)) ≤ N at hh
    linarith only [hh,hs]
  refine ⟨s,hs,hs',?_⟩
  intro γ kin ht hk mass bound
  have hb := (hcut hs.le hs' γ kin ht hk).trans (add_le_add hsA
    ((div_le_div_of_nonneg_right bound hK.le).trans hTK))
  have hmeas : MeasurableSet (interiorStrip s) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hsum := integral_add_compl hmeas (μ := volume.restrict BZ) ht
  rw [Measure.restrict_restrict hmeas,
    inter_eq_left.mpr (interiorStrip_subset_zone hs.le),
    Measure.restrict_restrict hmeas.compl] at hsum
  have hset : (interiorStrip s)ᶜ ∩ BZ = BZ \ interiorStrip s := by ext; simp [and_comm]
  rw [hset,mass] at hsum
  linarith
end ThermalCrystals.FixedTargetCooling

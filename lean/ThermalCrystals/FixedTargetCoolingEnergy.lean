import ThermalCrystals.FixedTargetCoolingSpatial
import ThermalCrystals.FixedTargetCoolingGap
import ThermalCrystals.FixedTargetCoolingEntropy
import ThermalCrystals.PassageDensity

/-! Mass and energy estimates selecting a negative Γ window. All density
tests use the integrated continuum Bloch diagonal with its physical volume. -/

noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal
namespace ThermalCrystals.FixedTargetCooling
open Passage Uniqueness

/-- With a common Γ floor and bounds on the two occupied first moments, this
inequality forces the Γ energy below zero once the signed moment is small.
It applies in zero chemical gauge to the same continuum field. -/
theorem gamma_energy_of_occupied_mass {L : Lattice} {v g d : Cell → ℝ} {β e s R m : ℝ}
    (B : BlochFDRep L β 0 v d) (hm : 0 < m) (hs : 0 ≤ s)
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) e)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (floor : ∀ᵐ x ∂μcell, m ≤ g x)
    (hiB : ∀ k ∈ BZ, ∀ i, MemLp ((B.E k).φ i) ∞ μcell)
    (henergy : ∀ᵐ k ∂volume.restrict BZ, Summable fun i => fd β 0 ((B.E k).ε i) * (B.E k).ε i)
    (integrable : IntegrableOn (fun k => ∑' i, fd β 0 ((B.E k).ε i) * (B.E k).ε i) BZ) :
    (2*kinCoercConst L*s^2)*m^2 *
      (∫ k in interiorStrip s, ∫ x in {x | g x ≤ R}, fibreDensity β 0 (B.E k) x ∂μcell) ≤
      R^2*((∫ k in BZ, ∑' i, fd β 0 ((B.E k).ε i)*(B.E k).ε i) - e*(L.vol * ∫ x, d x ∂μcell)) := by
  let strip := interiorStrip s
  let A := {x | g x ≤ R}
  let D k := fibreDensity β 0 (B.E k)
  let M k := ∫ x, D k x ∂μcell
  let H k := ∑' i, fd β 0 ((B.E k).ε i)*(B.E k).ε i
  let C := (2*kinCoercConst L*s^2)*m^2
  have sub : strip ⊆ BZ := interiorStrip_subset_zone hs
  have bottom k (hk : k ∈ BZ) i := ground_floor_le_fibre hm hk (B.E k) i hg hgB floor (hiB k hk i)
  have mi : IntegrableOn M BZ := B.integrable.integral_prod_left
  have hi : IntegrableOn H BZ := integrable
  have gi : IntegrableOn (fun k => H k-e*M k) BZ := hi.sub (mi.const_mul _)
  have norm : (∫ k in BZ, M k) = L.vol*(∫ x, d x ∂μcell) := by simpa [M,D] using integrated_fibre_set B univ
  have mass := (integrable_fibre_set B A).integral_prod_left
  have ids : ∀ᵐ k ∂volume.restrict BZ, HasSum
      (fun i => fd β 0 ((B.E k).ε i) * ((B.E k).ε i-e)) (H k-e*M k) := by
    filter_upwards [ae_restrict_mem measurableSet_BZ,B.integrable.prod_right_ae,henergy]
      with k hk hd en
    have h := fibre_density_hasSum_mass (B.E k) β 0 (B.summable k hk) hd
    apply (en.hasSum.sub (h.mul_left e)).congr_fun
    intro i
    ring
  have point : ∀ᵐ k ∂volume.restrict strip, C*(∫ x in A, D k x ∂μcell) ≤ R^2*(H k-e*M k) := by
    have hstrip : MeasurableSet strip := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have mono := ae_mono (Measure.restrict_mono sub (le_rfl : volume ≤ volume))
    filter_upwards [ae_restrict_mem hstrip,mono ids,mono B.integrable.prod_right_ae] with k hk gap hD
    have h₁ := (fibre_set_sum (B.E k) (B.summable k (sub hk)) hD A).mul_left C
    have h₂ := gap.mul_left (R^2)
    rw [← h₁.tsum_eq,← h₂.tsum_eq]
    apply h₁.summable.tsum_le_tsum _ h₂.summable
    intro i
    have hb := retained_band_gap (R := R) hm hs hk (B.E k) i hg hgB floor (hiB _ (sub hk) _)
    have mul := mul_le_mul_of_nonneg_left hb (fd_pos β 0 ((B.E k).ε i)).le
    change C*(fd β 0 ((B.E k).ε i)*(∫ x in A, ‖(B.E k).φ i x‖^2 ∂μcell)) ≤ _
    dsimp only [C,A]
    linarith only [mul]
  have pos : 0 ≤ᵐ[volume.restrict BZ] (fun k => H k-e*M k) := by
    filter_upwards [ids,ae_restrict_mem measurableSet_BZ] with k h hk
    rw [← h.tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (fd_pos _ _ _).le (sub_nonneg.mpr (bottom k hk i))
  have hread := integral_mono_ae ((mass.mono_measure (Measure.restrict_mono sub le_rfl)).const_mul C)
    ((gi.mono_set sub).const_mul (R^2)) point
  rw [integral_const_mul,integral_const_mul] at hread
  have enlarge := setIntegral_mono_set gi pos (.of_forall fun _ h => sub h)
  rw [integral_sub hi (mi.const_mul _),integral_const_mul,norm] at enlarge
  exact hread.trans (mul_le_mul_of_nonneg_left enlarge (sq_nonneg _))

/-- Cooling-uniform occupied window, conditional only on the displayed
energy, floor and filling budgets of the exact prescribed-target inverses.
The temperature threshold follows from the spin-capped Gibbs entropy bound. -/
theorem uniform_negative_gamma_window (L : Lattice) {N T m M : ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ δ > (0 : ℝ), ∃ β₀ > (0 : ℝ), ∀ {v g d : Cell → ℝ} {β e : ℝ} (B : BlochFDRep L β 0 v d), β₀ ≤ β →
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) e →
      MemLp (fun x => (g x : ℂ)) ∞ μcell → (∀ᵐ x ∂μcell, m ≤ g x) →
      (∫ x, g x^2 ∂μcell) = 1 → Integrable d μcell → (∀ᵐ x ∂μcell, d x ≤ M) →
      L.vol * (∫ x, d x ∂μcell) = N →
      (∀ k ∈ BZ, ∀ i, MemLp ((B.E k).φ i) ∞ μcell) →
      ∀ (γ : (Fin 3 → ℝ) → DensityMatrix) (kin : ∀ k, (γ k).FiniteKinetic L k),
      (∀ᵐ k ∂volume.restrict BZ, ∃ hs : Summable fun i => fd β 0 ((B.E k).ε i),
        γ k = fdMatrix β 0 (B.E k) hs) →
      IntegrableOn (fun k => (γ k).kineticEnergy L k (kin k)) BZ →
      (∫ k in BZ, (γ k).kineticEnergy L k (kin k)) ≤ T →
      (∀ᵐ k ∂volume.restrict BZ, Summable fun i => fd β 0 ((B.E k).ε i) * (B.E k).ε i) →
      IntegrableOn (fun k => ∑' i, fd β 0 ((B.E k).ε i) * (B.E k).ε i) BZ → e + δ ≤ 0 := by
  obtain ⟨s,hs,hs',str⟩ := uniform_retained_mass L hN hT
  let R := 1+Real.sqrt (4*L.vol*M/N)
  have hR : 0 < R := by dsimp [R]; positivity
  have hquot : L.vol*M/R^2 ≤ N/4 := by
    have hpos : 0 ≤ 4*L.vol*M/N := by positivity [vol_pos L]
    have hh := Real.sq_sqrt hpos
    have z := Real.sqrt_nonneg (4*L.vol*M/N)
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    dsimp only [R]
    field_simp at hh
    nlinarith only [hh,hN,mul_nonneg hN.le z]
  let C := (2*kinCoercConst L*s^2)*m^2
  have hC : 0 < C := by dsimp [C]; positivity [kinCoercConst_pos L]
  let δ := C/(16*R^2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨c,hc₀,entropy⟩ := signed_energy_le_kinetic_div L
  let β₀ := 1+(T+c)/(δ*N)
  have hβ₀ : 0 < β₀ := by dsimp [β₀]; positivity
  refine ⟨δ,hδ,β₀,hβ₀,?_⟩
  intro v g d β e B cool he hgB floor hn hd ceiling mass bound γ kin law ki budget es ei
  have hβ := hβ₀.trans_le cool
  have occupations : ∀ᵐ k ∂volume.restrict BZ, ∀ i, (γ k).n i = fd β 0 ((B.E k).ε i) := by
    filter_upwards [law] with k h
    obtain ⟨_,hγ⟩ := h
    rw [hγ]
    exact fun _ => rfl
  have small := entropy B hβ γ kin occupations ki es ei
  have upper : ((∫ k in BZ, (γ k).kineticEnergy L k (kin k)) + c)/β ≤ δ*N := by
    apply (div_le_iff₀ hβ).mpr
    have w : (T+c)/(δ*N) ≤ β := by dsimp only [β₀] at cool; linarith only [cool]
    have hh := (div_le_iff₀ (mul_pos hδ hN)).mp w
    linarith only [hh,budget]
  replace small := small.trans upper
  have tr : (fun k => (γ k).trace) =ᵐ[volume.restrict BZ]
      fun k => ∫ x, fibreDensity β 0 (B.E k) x ∂μcell := by
    filter_upwards [law,ae_restrict_mem measurableSet_BZ,B.integrable.prod_right_ae] with k field hk hdens
    obtain ⟨hs,hγ⟩ := field
    rw [hγ]
    exact (fibre_density_hasSum_mass (B.E k) β 0 (B.summable k hk) hdens).tsum_eq
  have nt : (∫ k in BZ, (γ k).trace) = N := by
    rw [integral_congr_ae tr]
    rw [← mass]
    simpa using integrated_fibre_set B univ
  have keep := str γ kin (B.integrable.integral_prod_left.congr tr.symm) ki nt budget
  have sub := interiorStrip_subset_zone hs.le
  rw [integral_congr_ae (ae_mono (Measure.restrict_mono sub le_rfl) tr)] at keep
  have hg : MemLp g 2 μcell := by simpa using he.1.1.1.re
  have joint := retained_joint_mass B hs.le hg hn hd ceiling hM hR keep
  have gap := gamma_energy_of_occupied_mass (R := R) B hm hs.le he hgB floor bound es ei
  rw [mass] at gap
  have gain := (mul_le_mul_of_nonneg_left (show N/4 ≤ _ by linarith only [joint,hquot]) hC.le).trans gap
  have total := gain.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right small _) (sq_nonneg R))
  have hc : 16*R^2*δ = C := by dsimp [δ]; field_simp
  by_contra! h
  nlinarith only [total,congrArg (· * N) hc,mul_pos (mul_pos hN (sq_pos_of_pos hR)) h,
    mul_pos hδ (mul_pos hN (sq_pos_of_pos hR))]

end ThermalCrystals.FixedTargetCooling

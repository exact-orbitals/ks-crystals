import ThermalCrystals.Ground.OneHoleOccupiedGroundIMS
import ThermalCrystals.SharedCountCalibratedPoleCore
import ThermalCrystals.SharedCountHardyPoleCover

/-! # Local nuclear payment for an occupied tag

The truncated receiver pole is controlled by the existing finite crystal
cover and the one-slot shell Hardy bound. Only the selected particle's
gradient is charged, with coefficient one quarter, below the one-half
kinetic coefficient of the occupied form. -/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic

open private pc_norm_mass from ThermalCrystals.SharedCountCalibratedPoleCore

/-- On a section cut off in the selected particle, the receiver nuclear
pole costs at most one quarter of that slot's kinetic integral and a
uniform mass term. The zero shell is the region between the support of
the packet cutoff and the outer localization cutoff. -/
theorem oneHole_tag_nuclear_pole_hardy {Λ : Lattice} (M : NeutralMotif Λ)
    (R t : ℝ) (hR : 0 ≤ R) (ht : 0 < t) :
    ∃ C ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {N : ℕ} (z : Phys) (i : Fin N)
      (u : SpaceSpinL2 (Λ.supercell l hl) N), sectorMemH1 (Λ.supercell l hl) u →
      ∀ ε > (0 : ℝ),
      (∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) N,
        (x i).1 ∉ radialCoreBall (Λ.supercell l hl) z t → u x = 0) →
      (∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) N, ∀ y : Phys,
        (Λ.supercell l hl).lift id y = (x i).1 → t ≤ ‖y-z‖ → ‖y-z‖ ≤ t+ε →
        u x = 0 ∧ ∀ j, hardySectorGradient (Λ.supercell l hl) u i j x = 0) →
      let S := Λ.supercell l hl;
      let μ := fermionConfigMeasure S N;
      let f := fun x => nuclearTruncField M l hl R (x i).1 * ‖u x‖ ^ 2;
      Integrable f μ ∧ ∫ x, f x ∂μ ≤
        (1/4 : ℝ) * ∑ j, ‖hardySectorGradient S u i j‖ ^ 2 + C * ‖u‖ ^ 2 := by
  let _ := M.fintypeSite
  let Z : ℝ := ∑ s : M.Site, M.charge s
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun s _ => (M.charge_pos s).le
  have hZi (s : M.Site) : M.charge s ≤ Z :=
    Finset.single_le_sum (fun j _ => (M.charge_pos j).le) (Finset.mem_univ s)
  obtain ⟨ρ, hρ, hchart⟩ := supercell_chart_radius Λ
  obtain ⟨m, hm, hcover⟩ := nuclearPoleField_cover M (t+R)
  obtain ⟨C, hC, H⟩ := shell_pole_hardy ρ hρ m Z hm hZ
  refine ⟨C, hC, ?_⟩
  intro l hl N z i u hu ε hε hsupport hshell S μ f
  obtain ⟨J, hJ, hJbound⟩ := hcover l hl R t hR le_rfl z
  have hT (y : Phys) (hy : y ∈ closedBall z t) :
      nuclearTruncField M l hl R (S.lift id y) ≤
        ∑ k ∈ J, M.charge k.1 / ‖y-crystalNucleus M k‖ := hJbound y hy
  have hpole := H S u hu i z t ε ht hε (hchart l hl) hshell
    J (crystalNucleus M) (fun k => M.charge k.1) hJ
    (fun k _ => ⟨(M.charge_pos k.1).le, hZi k.1⟩) (nuclearTruncField M l hl R) hT
  let U := radialCoreBall S z t
  let gate (x : SectorConfig N) := U.indicator (fun _ => (1 : ℝ)) (x i).1
  have hgate : Measurable gate :=
    (measurable_const.indicator (measurableSet_radialCoreBall _ _ _)).comp
      (measurable_fst.comp (measurable_pi_apply i))
  have hgate01 (x : SectorConfig N) : 0 ≤ gate x ∧ gate x ≤ 1 := by
    simp only [gate, Set.indicator]
    split_ifs <;> norm_num
  have hfg (x : SectorConfig N) : 0 ≤ f x :=
    mul_nonneg (nuclearPoleField_nonneg M l hl R _) (sq_nonneg _)
  have heq : (∫⁻ x, ENNReal.ofReal
      (‖u x‖ ^ 2 * (gate x * nuclearTruncField M l hl R (x i).1)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hsupport] with x hx
    by_cases hx' : (x i).1 ∈ U
    · simp only [gate, indicator_of_mem hx', one_mul, f, mul_comm]
    · simp only [gate, indicator_of_notMem hx', hx hx', norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, mul_zero, f]
  change (∫⁻ x, ENNReal.ofReal
      (‖u x‖ ^ 2 * (gate x * nuclearTruncField M l hl R (x i).1)) ∂μ) ≤ _ at hpole
  rw [heq] at hpole
  have hi {w : SpaceSpinL2 S N} : Integrable (fun x => ‖w x‖ ^ 2) μ :=
    (Lp.memLp w).integrable_norm_pow (by norm_num)
  have hloc (w : SpaceSpinL2 S N) :
      ∫ x, gate x * ‖w x‖ ^ 2 ∂μ ≤ ‖w‖ ^ 2 := by
    have hwi : Integrable (fun x => gate x * ‖w x‖ ^ 2) μ := by
      refine (hi (w := w)).mono' (hgate.aestronglyMeasurable.mul (hi (w := w)).1)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgate01 x).1 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (hgate01 x).2
    rw [← pc_norm_mass w]
    exact integral_mono hwi hi (fun x => mul_le_of_le_one_left (sq_nonneg _) (hgate01 x).2)
  have hbound : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal ((1/4 : ℝ) * ∑ j, ‖hardySectorGradient S u i j‖ ^ 2 + C * ‖u‖ ^ 2) := by
    apply hpole.trans
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hloc _) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (hloc u) hC
  have hmeas : Measurable f :=
    ((measurable_nuclearPoleField M l hl R).comp (measurable_fst.comp (measurable_pi_apply i))).mul
      ((Lp.stronglyMeasurable u).measurable.norm.pow_const (2 : ℕ))
  have hfi : Integrable f μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hfg _)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfg)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound


/-- Occupied IMS with the physical truncated nuclear payment already
absorbed. One quarter of the selected Cartesian kinetic energy remains
after the subtraction of that slot from the full form. No antisymmetry of
the gate across the selected particle is needed. -/
theorem occupied_ims_pays_tagPole {Λ : Lattice} (M : NeutralMotif Λ)
    (R t : ℝ) (hR : 0 ≤ R) (ht : 0 < t) :
    ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl) (k : ℕ) (_hk : E.weight k ≠ 0)
      (z : Phys) (i : Fin (M.q*l^3)) {g : Rep (M.q*l^3)}
      (D : FirstDerivatives (Λ.supercell l hl) g) (ε : ℝ), 0 < ε →
      (∀ x, (x i).1 ∉ radialCoreBall (Λ.supercell l hl) z t → g x = 0) →
      (∀ (x : SectorConfig (M.q*l^3)) (y : Phys), (Λ.supercell l hl).lift id y = (x i).1 →
        t ≤ ‖y-z‖ → ‖y-z‖ ≤ t+ε → g x = 0 ∧ ∀ j, D.d i j x = 0) →
      let S := Λ.supercell l hl;
      let μ := fermionConfigMeasure S (M.q*l^3);
      let w := mult S g (E.cell.ψ k);
      let P := fun x => nuclearTruncField M l hl R (x i).1 * ‖w x‖ ^ 2;
      let T := ∑ j, ‖hardySectorGradient S w i j‖ ^ 2;
      Integrable P μ ∧
        ((formPair S (coulomb M l hl E.cell.green) w w).re - E.groundEnergy * ‖w‖ ^ 2 -
          (1/2 : ℝ) * T) + (∫ x, P x ∂μ) + (1/4 : ℝ) * T ≤
          (1/2 : ℝ) * ∑ j, ∑ d, ‖mult S (D.d j d) (E.cell.ψ k)‖ ^ 2 + C * ‖w‖ ^ 2 := by
  obtain ⟨C, hC, H⟩ := oneHole_tag_nuclear_pole_hardy M R t hR ht
  refine ⟨C, hC, ?_⟩
  intro l hl E k hk z i g D ε hε hout hs S μ w P T
  let u := E.cell.ψ k
  obtain ⟨hw, hgrad⟩ := D.mult_H1 u (E.cell.graph k).memH1
  have hval := mult_ae S g u
  have hd : ∀ᵐ x ∂μ, ∀ j, hardySectorGradient S w i j x =
      (D.d i j x : ℂ) * u x + (g x : ℂ) * hardySectorGradient S u i j x := by
    rw [ae_all_iff]
    intro j
    change ∀ᵐ x ∂μ, hardySectorGradient S (mult S g u) i j x = _
    rw [hgrad i j]
    filter_upwards [Lp.coeFn_add (mult S (D.d i j) u)
      (mult S g (hardySectorGradient S u i j)), mult_ae S (D.d i j) u,
      mult_ae S g (hardySectorGradient S u i j)] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  have hwsup : ∀ᵐ x ∂μ, (x i).1 ∉ radialCoreBall S z t → w x = 0 := by
    filter_upwards [hval] with x hx h
    change mult S g u x = 0
    rw [hx, hout x h]
    simp
  have hws : ∀ᵐ x ∂μ, ∀ y : Phys, S.lift id y = (x i).1 → t ≤ ‖y-z‖ → ‖y-z‖ ≤ t+ε →
      w x = 0 ∧ ∀ j, hardySectorGradient S w i j x = 0 := by
    filter_upwards [hval, hd] with x hx hdx y hy hyt hyε
    obtain ⟨hg, hD⟩ := hs x y hy hyt hyε
    refine ⟨?_, fun j => ?_⟩
    · change mult S g u x = 0
      rw [hx, hg]
      simp
    · rw [hdx j, hD j, hg]
      simp
  obtain ⟨hi, hp⟩ := H l hl z i w hw ε hε hwsup hws
  obtain ⟨_, hims⟩ := E.occupied_configuration_ims hk D
  change (∫ x, P x ∂μ) ≤ (1/4 : ℝ) * T + C * ‖w‖ ^ 2 at hp
  change (formPair S (coulomb M l hl E.cell.green) w w).re -
    E.groundEnergy * ‖w‖ ^ 2 = _ at hims
  exact ⟨hi, by linarith only [hims, hp]⟩

end ThermalCrystals.Ground

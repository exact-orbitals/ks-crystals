module

public import ThermalCrystals.Ground.ColumnDensityTransport
public import ThermalCrystals.Ground.LocalKineticEnergy
public import ThermalCrystals.Ground.LocalPairEnergy

/-! # Energy bounds on the support of a local rotation

The cost of a local rotation is bounded by the kinetic energy and by the local field energy, count
and pair energy of the electrons in a ball that contains its support. These increase with the ball,
so bounds on the ball of radius `2 D` suffice. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport


theorem twist_local_kinetic_mono {S : Lattice} {n : ℕ} (c : Phys) {R R' : ℝ} (hR : R ≤ R')
    (v : ColumnSpace S n) :
    columnKinetic S (torusBall S c R) v ≤ columnKinetic S (torusBall S c R') v := by
  have hU : torusBall S c R ⊆ torusBall S c R' :=
    LocalEnergy.torusBall_mono S (by simpa using hR)
  unfold columnKinetic localKinetic
  refine tsum_le_tsum fun k => Finset.sum_le_sum fun σ _ => lintegral_mono fun q => ?_
  refine Finset.sum_le_sum fun i _ => mul_le_mul' ?_ le_rfl
  by_cases h : (q i).1 ∈ torusBall S c R
  · rw [indicator_of_mem h, indicator_of_mem (hU h)]
  · rw [indicator_of_notMem h]
    exact bot_le

theorem twist_local_pair_energy_mono {S : Lattice} {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (c : Phys) (a : ℝ) {R R' : ℝ}
    (hR : R ≤ R') {n : ℕ} (q : Fin n → Cell × Fin 2) :
    localEnergy S G η c R a q ≤ localEnergy S G η c R' a q := by
  classical
  have hU : torusBall S c R ⊆ torusBall S c R' :=
    LocalEnergy.torusBall_mono S (by simpa using hR)
  have hF : localFieldEnergy S G η c (closedBall 0 (R + a)) q ≤
      localFieldEnergy S G η c (closedBall 0 (R' + a)) q :=
    smearChart_fieldEnergy_mono S hG η (electronCharges q) (toCoord S c) 0
      (add_le_add hR le_rfl)
  have hQ : localCountSq S c (closedBall 0 (R + a)) (5 * a) q ≤
      localCountSq S c (closedBall 0 (R' + a)) (5 * a) q :=
    localCountSq_mono c (add_le_add hR le_rfl) (5 * a) q
  have hP : localPairEnergy S η (torusBall S c R) q ≤ localPairEnergy S η (torusBall S c R') q := by
    unfold localPairEnergy
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with h h'
    · exact le_rfl
    · exact (h' (h.imp (fun hi => hU hi) (fun hj => hU hj))).elim
    · exact le_max_right _ _
    · exact le_rfl
  exact add_le_add (add_le_add hF hQ) hP

/-- The kinetic energy and the pair energy on the ball of radius `2 * D` bound those on the ball of
radius `3 * D / 2` that contains the support of the rotation and the smear. -/
theorem twist_local_energy_le {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (c : Phys) (a : ℝ) {R D TB LB : ℝ} (hR : R ≤ 2 * D)
    {n : ℕ} (v : ColumnSpace S n)
    (hk : columnKinetic S (torusBall S c (2 * D)) v ≤ ENNReal.ofReal TB)
    (hp : (∫⁻ q, ENNReal.ofReal (localEnergy S G η c (2 * D) a q) ∂columnLaw S v) ≤
      ENNReal.ofReal LB) :
    columnKinetic S (torusBall S c R) v ≤ ENNReal.ofReal TB ∧
    (∫⁻ q, ENNReal.ofReal (localEnergy S G η c R a q) ∂columnLaw S v) ≤ ENNReal.ofReal LB :=
  ⟨(twist_local_kinetic_mono c hR v).trans hk,
    (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (twist_local_pair_energy_mono hG η c a hR q)).trans hp⟩

/-- The distortion of the rotation at scale `ℓ` and time `t` is at most a constant times `t / ℓ`,
which gives the coefficient of `D ^ 3` in the energy increment. -/
theorem twist_kinetic_pair_scale {ε C Cp A P D t ℓ : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hε : ε ≤ 2 * C * (t / ℓ))
    (hCp : 0 ≤ Cp) (hA : 0 ≤ A) (hP : 0 ≤ P) (hD : 0 ≤ D) :
    (ε + ε ^ 2 / 2) * (A * D ^ 3) + Cp * ε * (P * D ^ 3) ≤
      (2 * C * (2 * A + Cp * P)) * (t / ℓ) * D ^ 3 := by
  have hεε : ε + ε ^ 2 / 2 ≤ 2 * ε := by
    nlinarith only [mul_nonneg hε₀ (sub_nonneg.mpr hε₁), hε₀]
  calc
    _ ≤ (2 * ε) * (A * D ^ 3) + Cp * ε * (P * D ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_right hεε (by positivity)) le_rfl
    _ = ε * ((2 * A + Cp * P) * D ^ 3) := by ring
    _ ≤ (2 * C * (t / ℓ)) * ((2 * A + Cp * P) * D ^ 3) :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    _ = _ := by ring

end ThermalCrystals.Ground.AveragedRotation

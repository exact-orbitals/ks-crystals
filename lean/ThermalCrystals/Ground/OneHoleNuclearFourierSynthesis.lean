import ThermalCrystals.Ground.OneHoleNuclearFourierMass
import ThermalCrystals.Ground.OneHoleNuclearG1Graph
import ThermalCrystals.Ground.OneHoleResidualAssembly

/-! # Isotropic 7/4 synthesis from a discounted high-mode estimate

With A = K^d, split at physical kinetic energy A^8. Below the split the
price A^14 falls on mass alone. Above the split the squared kinetic energy
is discounted by A². Only finite sets of physical modes are tested.
-/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground

open PhysicalBoundary TaggedHessian RadialCountGate
open private oneHoleNuclear_eventual_packet_injectivity
  from ThermalCrystals.Ground.OneHoleNuclearG1Graph

/-- The remaining high-mode price, before summing squared coefficients. -/
def oneHoleNuclear_highPrice (d j : ℕ) (lam : ℝ) : ℝ :=
  let A := weightedShellCap j ^ d
  if A ^ 8 < lam then lam ^ 2 / A ^ 2 else 0

private theorem selected_price_split {A lam : ℝ} (hA : 1 ≤ A) (hl : 0 ≤ lam) :
    (1 + 2 * lam) ^ (7 / 4 : ℝ) ≤
      9 * (A ^ 14 + (if A ^ 8 < lam then lam ^ 2 / A ^ 2 else 0)) := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have h8 : 1 ≤ A ^ 8 := one_le_pow₀ hA
  have aux (x : ℝ) (hx : 1 ≤ x) (he : lam ≤ x) :
      (1 + 2 * lam) ^ (7 / 4 : ℝ) ≤ 9 * x ^ (7 / 4 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity : 0 ≤ 1 + 2 * lam)
      (by linarith : 1 + 2 * lam ≤ 3 * x) (by norm_num : (0:ℝ) ≤ 7 / 4)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (zero_le_one.trans hx)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (zero_le_one.trans hx) _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (by norm_num : (7 / 4 : ℝ) ≤ 2)).trans_eq (by norm_num)
  split_ifs with h
  · refine (aux lam (h8.trans h.le) le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) (by norm_num)
    apply (le_div_iff₀ (by positivity : 0 < A ^ 2)).mpr
    have hq : A ^ 2 ≤ lam ^ (1 / 4 : ℝ) := by
      have h' := Real.rpow_le_rpow (by positivity : 0 ≤ A ^ 8) h.le
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast_mul ha.le 8] at h'
      norm_num at h'
      exact h'
    refine (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hl (7 / 4 : ℝ))).trans_eq ?_
    rw [← Real.rpow_add_of_nonneg hl (by norm_num) (by norm_num)]
    norm_num
  · refine (aux (A ^ 8) h8 (not_lt.mp h)).trans_eq ?_
    rw [← Real.rpow_natCast_mul ha.le 8]
    norm_num

variable {S : Lattice} {n m : ℕ}

private theorem selected_shell_split (S : Lattice) (d j : ℕ) (I : Finset (Fin 3 → ℤ))
    (g : (Fin 3 → ℤ) → ColumnSpace' S m) :
    S.vol * (∑ i ∈ I, physicalFourierWeight S i ^ (7 / 4 : ℝ) * ‖g i‖ ^ 2) ≤
      9 * (weightedShellCap j ^ (14 * d) * (S.vol * ∑ i ∈ I, ‖g i‖ ^ 2) +
        S.vol * ∑ i ∈ I, oneHoleNuclear_highPrice d j (S.kin 0 i) * ‖g i‖ ^ 2) := by
  have hv : 0 ≤ S.vol := abs_nonneg _
  have h (i : Fin 3 → ℤ) : physicalFourierWeight S i ^ (7 / 4 : ℝ) ≤
      9 * (weightedShellCap j ^ (14 * d) + oneHoleNuclear_highPrice d j (S.kin 0 i)) := by
    rw [Nat.mul_comm 14 d, pow_mul]
    exact selected_price_split (one_le_pow₀ (weightedShellCap_one_le j)) (kin_nonneg S 0 i)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h i)
    (sq_nonneg ‖g i‖)) hv).trans_eq ?_
  ring

/-- Finite high-mode cost for the very same physical shell, cutoff, spin
multiplicity and selection as in the requested Fourier bound. -/
def oneHoleNuclear_selected_high_cost (S : Lattice) (hn : n = m + 1)
    {r₀ b : ℝ} (hr₀ : 0 < r₀) (hb : 0 < b) (y : Phys) (v : ColumnSpace S n)
    (s : ℝ) (d : ℕ) (I : Finset (Fin 3 → ℤ)) : ℝ :=
  let χ := (physicalCountProfile S y hb).val
  ∑ j ∈ Finset.range (2 * (m + 2) + 2), S.vol * ∑ i ∈ I,
    oneHoleNuclear_highPrice d j (S.kin 0 i) *
      ‖oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ s j v) i‖ ^ 2

/-- No summability is assumed, even for a single shell. A bound on the
high modes for every finite test, together with one count moment, suffices. -/
theorem oneHoleNuclear_selected_fourier_of_high (hn : n = m + 1)
    {r₀ b : ℝ} (hr₀ : 0 < r₀) (hb : 0 < b) (hr : 2 * r₀ ≤ b)
    (hfit : 2 * b < greenInjectivityRadius S) (y : Phys) (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (d : ℕ) {B C : ℝ}
    (hmass : (∫ p, (1 + taggedCount (countWindow S y b) p.2.2) ^ (14 * d + 2) *
      ‖v p‖ ^ 2 ∂columnMeasure S n) ≤ B)
    (hhigh : ∀ I, oneHoleNuclear_selected_high_cost S hn hr₀ hb y v s d I ≤ C) :
    let g := oneHoleNuclear_selectedModes S hn hr₀ y v
    (Summable fun i => physicalFourierWeight S i ^ (7 / 4 : ℝ) * ‖g i‖ ^ 2) ∧
      physicalSpectatorSobolevNormSq S (7 / 4 : ℝ) g ≤
        9 * (5 * 16 ^ (14 * d) * B + C) := by
  intro g
  let χ := (physicalCountProfile S y hb).val
  let F := Finset.range (2 * (m + 2) + 2)
  let G j := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ s j v)
  let W i := physicalFourierWeight S i ^ (7 / 4 : ℝ)
  let L := 9 * (5 * 16 ^ (14 * d) * B + C)
  have hv : 0 < S.vol := abs_pos.mpr S.det_ne_zero
  have hw i : 0 ≤ W i := Real.rpow_nonneg (physicalFourierWeight_pos S i).le _
  have hχ : ∀ θ ∈ radialCoreBall S y (2 * r₀), χ θ = 1 := by
    intro θ hθ
    apply countProfile_plateau S y hb hfit
    exact Set.image_mono (Metric.closedBall_subset_closedBall (by linarith : 2 * r₀ ≤ 2 * (b / 2))) hθ
  have hR (i) : ‖g i‖ ^ 2 ≤ ∑ j ∈ F, ‖G j i‖ ^ 2 :=
    oneHoleNuclear_selected_sq_le_shells hn hr₀ y v χ
      (fun x => (countProfile_le_window S y hb hfit x).1) hχ hs i
  have bound (I : Finset (Fin 3 → ℤ)) :
      (∑ i ∈ I, W i * ‖g i‖ ^ 2) ≤ L / S.vol := by
    apply (le_div_iff₀ hv).mpr
    rw [mul_comm]
    calc
      _ ≤ S.vol * (∑ i ∈ I, W i * ∑ j ∈ F, ‖G j i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hR i) (hw i)) hv.le
      _ = ∑ j ∈ F, S.vol * ∑ i ∈ I, W i * ‖G j i‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ j ∈ F, 9 * (weightedShellCap j ^ (14 * d) * (S.vol * ∑ i ∈ I, ‖G j i‖ ^ 2) +
          S.vol * ∑ i ∈ I, oneHoleNuclear_highPrice d j (S.kin 0 i) * ‖G j i‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => selected_shell_split S d j I (G j)
      _ ≤ L := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hhigh I)) (by norm_num : (0 : ℝ) ≤ 9)
        exact (oneHoleNuclear_fourier_shell_mass hn hr₀ hb hr hfit y v hsym hs (14 * d) F I).trans
          (mul_le_mul_of_nonneg_left hmass (by positivity))
  have hn0 i := mul_nonneg (hw i) (sq_nonneg ‖g i‖)
  refine ⟨summable_of_sum_le hn0 bound, ?_⟩
  have total := (le_div_iff₀ hv).mp (Real.tsum_le_of_sum_le hn0 bound)
  rw [mul_comm] at total
  exact total

/-- Uniform selected 7/4 readout. The radius, shell discount, high-mode
constant and threshold are independent of the state and observation site.
One fixed shift per chart works for all finite mode tests. -/
theorem oneHoleNuclear_uniform_selected_fourier
    (hCount : oneHole_uniform_trace_count_moments_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀) (k : ℕ)
    {b C : ℝ} (hb : 0 < b) (hr : 2 * r₀ ≤ b) (d L : ℕ) (hC : 0 ≤ C)
    (hhigh : ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (hn : spectators M l = (spectators M l - 1) + 1)
        (a : Fin (2 * k + 1)) (p : (_ : M.Site) × (Fin 3 → ℤ)),
        let S := Λ.supercell l hl
        let y := crystalNucleus M p
        let z := oneHoleMaskedTrace E c Z δ k a
        greenProjection S c ≠ greenProjection S y →
        ∃ s ∈ Icc (0 : ℝ) 1, ∀ I,
          oneHoleNuclear_selected_high_cost S hn hr₀ hb y z s d I ≤ C) :
    ∃ (F : ℝ) (L₀ : ℕ), 0 ≤ F ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
        ∀ (E : GroundCell M l hl) (hn : spectators M l = (spectators M l - 1) + 1)
          (a : Fin (2 * k + 1)) (p : (_ : M.Site) × (Fin 3 → ℤ)),
          let S := Λ.supercell l hl
          let y := crystalNucleus M p
          let z := oneHoleMaskedTrace E c Z δ k a
          let g := UnitAddTorus.mFourierCoeff
            (fun θ => (s3aNuclearCutoff S hr₀ y θ : ℂ) • singleSelection S hn z θ)
          greenProjection S c ≠ greenProjection S y →
            (Summable fun i => physicalFourierWeight S i ^ (7 / 4 : ℝ) * ‖g i‖ ^ 2) ∧
              physicalSpectatorSobolevNormSq S (7 / 4 : ℝ) g ≤ F := by
  obtain ⟨B, LB, hB, hmass⟩ := hCount M c ρ_c Z δ hc hδ k (2 * b) (by positivity) (7 * d + 1)
  obtain ⟨LF, hfit⟩ := oneHoleNuclear_eventual_packet_injectivity Λ (2 * b)
  refine ⟨9 * (5 * 16 ^ (14 * d) * B + C), max L (max LB LF), by positivity, ?_⟩
  intro l hl hL E hn a p S y z g hne
  obtain ⟨s, hs, hprice⟩ := hhigh l hl (le_of_max_le_left hL) E hn a p hne
  have hB' := hmass l hl (le_of_max_le_left (le_of_max_le_right hL)) E a y
  change (∫ p, (1 + taggedCount (countWindow S y b) p.2.2) ^ (2 * (7 * d + 1)) *
    ‖z p‖ ^ 2 ∂columnMeasure S (spectators M l)) ≤ B at hB'
  rw [show 2 * (7 * d + 1) = 14 * d + 2 by omega] at hB'
  exact oneHoleNuclear_selected_fourier_of_high hn hr₀ hb hr
    (hfit l hl (le_of_max_le_right (le_of_max_le_right hL))) y z
    (columnSpectatorSymm_oneHoleMaskedTrace E c Z δ k a) hs d hB' hprice

end ThermalCrystals.Ground

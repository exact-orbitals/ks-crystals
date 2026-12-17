import ThermalCrystals.Ground.OneHoleNuclearFourierSynthesis

/-! # Payment of the finite high-frequency tests by a polynomial shell bound

The same bank on shell j is used for every mode. The input bound already
sums occupied levels and both spin coordinates in the selected fibre norm.
No summation in j and no extra factor of the number of spectators are assumed.
-/

noncomputable section
open Set
namespace ThermalCrystals.Ground
open PhysicalBoundary TaggedHessian RadialCountGate

private theorem cap_tail (C : ℝ) (r : ℕ) :
    (∑ j ∈ Finset.range r, C / weightedShellCap j) + 2 * (C / weightedShellCap r) = C / 2 := by
  induction r with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, weightedShellCap, pow_zero]; ring
  | succ r ih =>
    have step : C / weightedShellCap (r + 1) = C / weightedShellCap r / 2 := by
      simp only [div_div, weightedShellCap, pow_succ, mul_assoc]
    rw [Finset.sum_range_succ, step]
    linarith only [ih]

private theorem shell_growth_price {L : Lattice} {m p d : ℕ} (hd : p + 1 ≤ 2 * d)
    (j : ℕ) (I : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ColumnSpace' L m)
    {C : ℝ} (hC : 0 ≤ C)
    (pay : L.vol * (∑ i ∈ I, (L.kin 0 i) ^ 2 * ‖g i‖ ^ 2) ≤ C * weightedShellCap j ^ p) :
    L.vol * (∑ i ∈ I, oneHoleNuclear_highPrice d j (L.kin 0 i) * ‖g i‖ ^ 2) ≤
      C / weightedShellCap j := by
  let K := weightedShellCap j
  have hk : 1 ≤ K := weightedShellCap_one_le j
  have hk0 : 0 < K := zero_lt_one.trans_le hk
  have hv : 0 ≤ L.vol := abs_nonneg _
  have hpow : K ^ p * K ≤ (K ^ d) ^ 2 := by
    rw [← pow_succ, ← pow_mul, Nat.mul_comm d 2]
    exact pow_le_pow_right₀ hk hd
  have hmode (i : Fin 3 → ℤ) :
      oneHoleNuclear_highPrice d j (L.kin 0 i) * ‖g i‖ ^ 2 ≤
        ((L.kin 0 i) ^ 2 * ‖g i‖ ^ 2) / (K ^ d) ^ 2 := by
    unfold oneHoleNuclear_highPrice
    dsimp only
    split_ifs
    · exact (div_mul_eq_mul_div₀ _ _ _).le
    · rw [zero_mul]
      positivity
  calc
    _ ≤ L.vol * ∑ i ∈ I, ((L.kin 0 i) ^ 2 * ‖g i‖ ^ 2) / (K ^ d) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hmode i) hv
    _ ≤ C * K ^ p / (K ^ d) ^ 2 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right pay (sq_nonneg _)
    _ ≤ C / K := by
      rw [div_le_div_iff₀ (by positivity : 0 < (K ^ d) ^ 2) hk0, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow hC

/-- In particular a cubic price on the kinetic square permits d = 2.
At that discount the earlier low-mode step uses count order 30. -/
theorem oneHoleNuclear_high_of_shell_growth {S : Lattice} {n m p d : ℕ} (hn : n = m + 1)
    {r₀ b C : ℝ} (hr₀ : 0 < r₀) (hb : 0 < b) (y : Phys) (v : ColumnSpace S n)
    (hd : p + 1 ≤ 2 * d) (hC : 0 ≤ C) (I : Finset (Fin 3 → ℤ))
    (pay : ∀ j ∈ Finset.range (2 * (m + 2) + 2),
      let χ := (physicalCountProfile S y hb).val
      let g := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ 0 j v)
      S.vol * (∑ i ∈ I, (S.kin 0 i) ^ 2 * ‖g i‖ ^ 2) ≤ C * weightedShellCap j ^ p) :
    oneHoleNuclear_selected_high_cost S hn hr₀ hb y v 0 d I ≤ C / 2 := by
  let r := 2 * (m + 2) + 2
  let χ := (physicalCountProfile S y hb).val
  let g j := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ 0 j v)
  refine le_trans (b := ∑ j ∈ Finset.range r, C / weightedShellCap j) ?_ ?_
  · exact Finset.sum_le_sum fun j hj => shell_growth_price hd j I (g j) hC (pay j hj)
  · have h := div_nonneg hC (zero_le_one.trans (weightedShellCap_one_le r))
    linarith only [h, cap_tail C r]

/-- The pre-cell budget is on a single physical shell and every finite
mode test. The shift is zero throughout, also in the reconstruction. -/
theorem oneHoleNuclear_uniform_fourier_of_cubic
    (hCount : oneHole_uniform_trace_count_moments_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀) (k : ℕ)
    {b C : ℝ} (hb : 0 < b) (hr : 2 * r₀ ≤ b) (L : ℕ) (hC : 0 ≤ C)
    (hpay : ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (hn : spectators M l = (spectators M l - 1) + 1)
        (a : Fin (2 * k + 1)) (p : (_ : M.Site) × (Fin 3 → ℤ)),
        let S := Λ.supercell l hl
        let y := crystalNucleus M p
        let z := oneHoleMaskedTrace E c Z δ k a
        greenProjection S c ≠ greenProjection S y →
        ∀ j ∈ Finset.range (2 * ((spectators M l - 1) + 2) + 2),
          let χ := (physicalCountProfile S y hb).val
          let g := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ 0 j z)
          ∀ I : Finset (Fin 3 → ℤ),
            S.vol * (∑ i ∈ I, (S.kin 0 i) ^ 2 * ‖g i‖ ^ 2) ≤ C * weightedShellCap j ^ 3) :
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
  refine oneHoleNuclear_uniform_selected_fourier hCount M c ρ_c Z δ r₀ hc hδ hr₀ k
    hb hr 2 L (div_nonneg hC (by norm_num : (0 : ℝ) ≤ 2)) ?_
  intro l hl hL E hn a p S y z hne
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun I => ?_⟩
  exact oneHoleNuclear_high_of_shell_growth hn hr₀ hb y z
    (by norm_num : (3 : ℕ) + 1 ≤ 2 * 2) hC I (fun j hj => hpay l hl hL E hn a p hne j hj I)

end ThermalCrystals.Ground

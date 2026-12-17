import ThermalCrystals.WeightedShellAnchors
import ThermalCrystals.WeightedShellMoment

/-! # The adaptive anchor kinetic residual

Choose one physical bank for both short-range and kinetic estimates. Sum
the actual Fourier-mode replacements by Parseval, average over the
disjoint anchors and sum over cubes. The remaining dyadic price is paid
by a pure moment of the original Gibbs column.
-/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary
open WardShell TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

/-- An integer power paying both the packed-anchor kinetic and density
prices, including cube multiplicity and the Kᵐ weight. At m = 1 it is 13. -/
def weightedShellDegree (m : ℕ) := max (4*m+9) (5*m+8)

def weightedShellCap (j : ℕ) : ℝ := 4*2^j

theorem weightedShellCap_one_le (j : ℕ) : 1 ≤ weightedShellCap j := by
  unfold weightedShellCap
  have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)
  linarith

theorem weightedShellSpacing_bounds {K h₀ : ℝ} (hK : 1 ≤ K) (hh₀ : 0 < h₀) (m : ℕ) :
    0 < weightedShellSpacing h₀ K m ∧ weightedShellSpacing h₀ K m ≤ h₀ := by
  have hr : 1 ≤ Real.sqrt (K^m) := by simpa using Real.sqrt_le_sqrt (one_le_pow₀ hK (n := m))
  have pos := div_pos hh₀ (zero_lt_one.trans_le hr)
  exact ⟨div_pos pos (zero_lt_one.trans_le hK),
    (div_le_self pos.le hK).trans (div_le_self hh₀.le hr)⟩

/-- The same normalized bank supplies the replacement modes, their kinetic
prices and the averaged spatial density. -/
structure WeightedShellBanks (S : Lattice) (y : Phys) (R h₀ A : ℝ) (m : ℕ) where
  cube : ∀ (j : ℕ) (c : Index) (s : Fin 2),
    let h := weightedShellSpacing h₀ (weightedShellCap j) m
    WeightedCubeAnchors S s (y+center h c) h (8*2^j)
  kinetic : ∀ j c s i,
    let K := weightedShellCap j
    let h := weightedShellSpacing h₀ K m
    let Q := cube j c s
    K^m * ((labels R h).card : ℝ) * ‖probeKinOp S (Q.g i) (Q.domain i)‖^2 ≤ A*K^(weightedShellDegree m)
  density : ∀ j c s, ∀ᵐ t ∂spaceSpinMeasure S,
    let K := weightedShellCap j
    let h := weightedShellSpacing h₀ K m
    K^m * ((labels R h).card : ℝ) * K^3 *
      (((8*2^j:ℕ):ℝ)⁻¹ * ∑ i, ‖(cube j c s).g i t‖^2) ≤ A*K^(weightedShellDegree m)

/-- One price constant works for every centre, cell, shell and exponent. -/
theorem weighted_shell_banks_exist {R h₀ : ℝ} (hR : 0 ≤ R) (hh₀ : 0 < h₀) :
    ∃ A ≥ (0:ℝ), ∀ (S : Lattice) (y : Phys) (m : ℕ), 4*h₀ < greenInjectivityRadius S →
      Nonempty (WeightedShellBanks S y R h₀ A m) := by
  obtain ⟨A,hA,family⟩ := weighted_shell_anchor_prices hR hh₀
  refine ⟨A,hA,?_⟩
  intro S y m fit
  choose bank kin dens using fun j c s => family S s y j m c fit
  have d0 : (4*(m:ℝ)+9) ≤ (weightedShellDegree m : ℝ) := by
    exact_mod_cast (le_max_left (4*m+9) (5*m+8))
  have d1 : (5*(m:ℝ)+8) ≤ (weightedShellDegree m : ℝ) := by
    exact_mod_cast (le_max_right (4*m+9) (5*m+8))
  have ek : (m:ℝ)+7*(m+2)/2+4/3 ≤ (weightedShellDegree m : ℝ) := by
    cases m with
    | zero => norm_num [weightedShellDegree]
    | succ n => push_cast at d1 ⊢; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ed : (m:ℝ)+3+3*(m+2) ≤ (weightedShellDegree m : ℝ) := by linarith
  have bd (j) {e : ℝ} (he : e ≤ weightedShellDegree m) :
      A*(weightedShellCap j)^e ≤ A*(weightedShellCap j)^(weightedShellDegree m) := by
    rw [← Real.rpow_natCast (weightedShellCap j)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (weightedShellCap_one_le j) he) hA
  exact ⟨⟨bank, fun j c s i => (kin j c s i).trans (bd j ek),
    fun j c s => (dens j c s).mono fun _ ht => ht.trans (bd j ed)⟩⟩

/-- On one shell, the anchor kinetic work of a Gibbs column is the
anchor-average of the squared replacement kets, summed over Fourier
modes and cubes. The Kᵐ price is already included. -/
def WeightedShellBanks.kineticWork {S : Lattice} {y : Phys} {R h₀ A : ℝ} {m N : ℕ}
    (Q : WeightedShellBanks S y R h₀ A m) (j : ℕ) (v : FermionSpace S N) : ℝ :=
  let K := weightedShellCap j
  let h := weightedShellSpacing h₀ K m
  ∑ c ∈ labels R h, K^m * ((((8*2^j : ℕ)) : ℝ)⁻¹ * ∑ k, ∑' e : Fin 2 × (Fin 3 → ℤ),
    ‖taggedReplacement S (cutoffPlaneWave S (shellCubeCutoff S (toCell (toCoord S y)) h c) e.1 e.2)
      (probeKinOp S ((Q.cube j c e.1).g k) ((Q.cube j c e.1).domain k)) N v‖^2)

private theorem sum_le_of_card_mul {ι : Type*} (F : Finset ι) (f : ι → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (bd : ∀ c ∈ F, (F.card : ℝ)*f c ≤ T) : ∑ c ∈ F, f c ≤ T := by
  by_cases empty : F = ∅
  · simpa [empty] using hT
  have pos : (0:ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  have le := Finset.sum_le_sum bd
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at le
  exact (mul_le_mul_iff_right₀ pos).mp le

/-- Parseval and the fixed macroscopic patch bound all modes in one
adaptive bank. This estimate applies to the shell-gated column itself. -/
theorem WeightedShellBanks.kineticWork_le {S : Lattice} {y : Phys} {R h₀ A : ℝ} {m N : ℕ}
    (Q : WeightedShellBanks S y R h₀ A m) (hh₀ : 0 < h₀) (hA : 0 ≤ A) (hN : 1 ≤ N)
    {a : ℝ} (ha : 0 < a) (cover : 3*(R+3*h₀) ≤ a) (fit : 2*a < greenInjectivityRadius S)
    (j : ℕ) (v : FermionSpace S N) :
    Q.kineticWork j v ≤ A*(weightedShellCap j)^(weightedShellDegree m) *
      WardPilot.moment S (countWindow S y a) 1 v.val := by
  let K := weightedShellCap j
  let h := weightedShellSpacing h₀ K m
  let L := labels R h
  let T := A*K^(weightedShellDegree m)
  let mass := WardPilot.moment S (countWindow S y a) 1 v.val
  have hmass : 0 ≤ mass := moment_nonneg _ _ _
  have hk := weightedShellCap_one_le j
  have pk : 0 < K := zero_lt_one.trans_le hk
  have hT : 0 ≤ T := mul_nonneg hA (pow_nonneg pk.le _)
  apply sum_le_of_card_mul L _ (mul_nonneg hT hmass)
  intro c hc
  let w := K^m * (L.card : ℝ)
  have pw : 0 < w := mul_pos (pow_pos pk _) (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c,hc⟩))
  let θ := shellCubeCutoff S (toCell (toCoord S y)) h c
  let g := fun (k : Fin (8*2^j)) (s : Fin 2) => probeKinOp S ((Q.cube j c s).g k) ((Q.cube j c s).domain k)
  have hd (k s) : ‖g k s‖^2 ≤ T/w := (le_div_iff₀ pw).mpr (by
    rw [mul_comm _ w]; exact Q.kinetic j c s k)
  have hs := weightedShellSpacing_bounds hk hh₀ m
  have hm := shell_cube_tag_mass S y ha hs.1 hs.2 cover fit hc v
  have avg := average_le (by positivity : 0 < 8*2^j) (fun k => ∑' e : Fin 2 × (Fin 3 → ℤ),
      ‖taggedReplacement S (cutoffPlaneWave S θ e.1 e.2) (g k e.1) N v‖^2)
    (fun k => (kinetic_modes hN θ (g k) (hd k) v).2.trans
      (mul_le_mul_of_nonneg_left hm (div_nonneg hT pw.le)))
  calc
    _ = w * ((((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, ∑' e : Fin 2 × (Fin 3 → ℤ),
        ‖taggedReplacement S (cutoffPlaneWave S θ e.1 e.2) (g k e.1) N v‖^2) := by
      dsimp only [w]; ring
    _ ≤ w*(T/w*mass) := mul_le_mul_of_nonneg_left avg pw.le
    _ = _ := by field_simp [pw.ne']

/-- Finite Gibbs truncations of the full anchor kinetic residual are paid
by the pure count moment on the fixed physical window. -/
theorem weighted_gibbs_anchor_kinetic {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (y : Phys) {R h₀ A a : ℝ} (hh₀ : 0 < h₀) (hA : 0 ≤ A) (ha : 0 < a)
    (cover : 3*(R+3*h₀) ≤ a) (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl))
    (m J : ℕ) (F : Finset ℕ) (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) :
    let S := Λ.supercell l hl
    let χ := physicalCountProfile S y ha
    let d := weightedShellDegree m
    ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
      ∑ j ∈ F, Q.kineticWork j (physicalShell S (M.q*l^3) χ.val j (B.fermionKet t)) ≤
      (A*(5*8^d)) * ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        WardPilot.moment S (countWindow S y a) (d+1) (B.ψ t) := by
  intro S χ d
  have hN : 1 ≤ M.q*l^3 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  let v := fun j => physicalShell S (M.q*l^3) χ.val j (B.fermionKet t)
  have per := Finset.sum_le_sum (s := F) fun j _ => Q.kineticWork_le hh₀ hA hN ha cover fit j (v j)
  have sum : ∑ j ∈ F, Q.kineticWork j (v j) ≤
      A * ∑ j ∈ F, (weightedShellCap j)^d * WardPilot.moment S (countWindow S y a) 1 (v j).val := by
    rw [Finset.mul_sum]
    simpa only [mul_assoc] using per
  have price := shell_moment_price_sum S y ha fit d F (B.fermionKet t)
  have total := sum.trans (mul_le_mul_of_nonneg_left price hA)
  exact (mul_le_mul_of_nonneg_left total (canonicalGibbs_pos B.levels t).le).trans_eq (by
    let P := WardPilot.moment S (countWindow S y a) (d+1) (B.ψ t)
    change canonicalGibbs B.levels t * (A * (5*8^d * P)) = (A*(5*8^d)) * (canonicalGibbs B.levels t * P)
    ring)

end ThermalCrystals.PhysicalBoundary

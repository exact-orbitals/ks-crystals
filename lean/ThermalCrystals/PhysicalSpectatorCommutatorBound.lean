import ThermalCrystals.PhysicalSpectatorRemovalLocal

/-! # The spectator kinetic commutator of the quartic collar damping

For the damping `J = exp(−ε F)`, `F = Σ_i c(x_i)⁴`, the kinetic commutator
`[K, J] z` is the physical correction vector of the damping jet. Its first
and second derivatives are

  `d_{ij} = −ε e^{−εF} 4c³ ∂_j c`,
  `dd_{ij} = ε² e^{−εF} (4c³ ∂_j c)² − ε e^{−εF} (12 c² (∂_j c)² + 4 c³ ∂_j² c)`,

all evaluated at `x_i`. With `0 ≤ c ≤ 1`, bounded derivatives, `c = 0` off a
set `V`, and `t e^{−t} ≤ 1`, the commutator obeys the pointwise bound

  `|[K,J] z|² ≤ (A²ε² + B²ε n_V) |z|² + 96 D₁² ε Σ_i 1_V(x_i) Σ_j |∂_{ij} z|²`,

uniformly in the electron number and the supercell
(`correction_pointwise_bound`). The removal inequality `OneModeRemovalLocal`
and the local Gibbs budget `gibbs_local_cell_budget` then give
`CollarSpectatorCommutatorBound`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal ContDiff

namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary GateKinetic

/-! ## The scalar estimate -/

private theorem t_exp_le (t : ℝ) : t * Real.exp (-t) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
  linarith [Real.add_one_le_exp t]

/-- The pointwise algebra of the damping commutator. -/
theorem damping_algebra {N : ℕ} {ε D₁ D₂ : ℝ} (hε : 0 ≤ ε) (hD₂ : 0 ≤ D₂)
    (h : Fin N → ℝ) (p q : Fin N → Fin 3 → ℝ) (v : Fin N → ℝ)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (hp : ∀ i j, |p i j| ≤ D₁) (hq : ∀ i j, |q i j| ≤ D₂)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (hv0 : ∀ i, v i = 0 → h i = 0) (z : ℂ) (w : Fin N → Fin 3 → ℂ) :
    let E := Real.exp (-ε * ∑ k, h k ^ 4)
    let d := fun (i : Fin N) (j : Fin 3) => (-ε * E * (4 * h i ^ 3 * p i j) : ℝ)
    let dd := fun (i : Fin N) (j : Fin 3) => (ε ^ 2 * E * (4 * h i ^ 3 * p i j) ^ 2 +
      (-ε * E) * (12 * h i ^ 2 * p i j ^ 2 + 4 * h i ^ 3 * q i j) : ℝ)
    ‖(-(1/2) : ℂ) * ∑ i, ∑ j, ((dd i j : ℂ) * z + 2 * ((d i j : ℂ) * w i j))‖ ^ 2 ≤
      ((48 * D₁ ^ 2) ^ 2 * ε ^ 2 + (36 * D₁ ^ 2 + 12 * D₂) ^ 2 * ε * ∑ i, v i) * ‖z‖ ^ 2 +
        96 * D₁ ^ 2 * ε * ∑ i, v i * ∑ j, ‖w i j‖ ^ 2 := by
  intro E d dd
  set F := ∑ k, h k ^ 4 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun k _ => by positivity
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have key : ε * F * E ≤ 1 := by
    have := t_exp_le (ε * F)
    simpa [E, neg_mul] using this
  set A := 48 * D₁ ^ 2
  set B := 36 * D₁ ^ 2 + 12 * D₂
  set nV := ∑ i, v i
  have hv2 (i : Fin N) : v i ^ 2 = v i := by rcases hv i with h' | h' <;> simp [h']
  have hvh (i : Fin N) : v i * h i ^ 2 = h i ^ 2 := by
    rcases hv i with h' | h'
    · simp [h', hv0 i h']
    · simp [h']
  have h4 (i : Fin N) : h i ^ 6 ≤ h i ^ 4 := by
    have := hh i
    have : h i ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg (hh i).1 4]
  have h3 (i : Fin N) : h i ^ 3 ≤ h i ^ 2 := by
    have := hh i
    nlinarith [pow_nonneg (hh i).1 2]
  have p2 (i : Fin N) (j : Fin 3) : p i j ^ 2 ≤ D₁ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp i j) 2
  -- the second-order coefficient
  have ddb (i : Fin N) (j : Fin 3) :
      |dd i j| ≤ ε ^ 2 * E * (16 * D₁ ^ 2 * h i ^ 4) + ε * E * ((12 * D₁ ^ 2 + 4 * D₂) * h i ^ 2) := by
    have hi := hh i
    have t1 : 0 ≤ ε ^ 2 * E * (4 * h i ^ 3 * p i j) ^ 2 := by positivity
    have t1' : ε ^ 2 * E * (4 * h i ^ 3 * p i j) ^ 2 ≤ ε ^ 2 * E * (16 * D₁ ^ 2 * h i ^ 4) := by
      have : (4 * h i ^ 3 * p i j) ^ 2 ≤ 16 * D₁ ^ 2 * h i ^ 4 := by
        have e : (4 * h i ^ 3 * p i j) ^ 2 = 16 * h i ^ 6 * p i j ^ 2 := by ring
        rw [e]
        nlinarith [h4 i, p2 i j, sq_nonneg (p i j), pow_nonneg hi.1 6, pow_nonneg hi.1 4]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have t2 : |12 * h i ^ 2 * p i j ^ 2 + 4 * h i ^ 3 * q i j| ≤ (12 * D₁ ^ 2 + 4 * D₂) * h i ^ 2 := by
      have hq' := abs_le.mp (hq i j)
      have h30 : 0 ≤ h i ^ 3 := pow_nonneg hi.1 3
      have h20 : 0 ≤ h i ^ 2 := pow_nonneg hi.1 2
      rw [abs_le]
      constructor <;> nlinarith [p2 i j, h3 i, sq_nonneg (p i j), mul_le_mul_of_nonneg_left (h3 i) hD₂]
    calc |dd i j| ≤ |ε ^ 2 * E * (4 * h i ^ 3 * p i j) ^ 2| +
          |(-ε * E) * (12 * h i ^ 2 * p i j ^ 2 + 4 * h i ^ 3 * q i j)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg t1, abs_mul, abs_of_nonpos (by nlinarith)]
        have := mul_le_mul_of_nonneg_left t2 (mul_nonneg hε hE0.le)
        linarith
  have sumdd : |∑ i, ∑ j, dd i j| ≤ A * ε ^ 2 * E * F + B * ε * E * ∑ i, h i ^ 2 := by
    calc |∑ i, ∑ j, dd i j| ≤ ∑ i, ∑ j, |dd i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j : Fin 3, (ε ^ 2 * E * (16 * D₁ ^ 2 * h i ^ 4) + ε * E * ((12 * D₁ ^ 2 + 4 * D₂) * h i ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ddb i j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hF, A, B,
          Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        ring
  have cs : (∑ i, h i ^ 2) ^ 2 ≤ nV * F := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun i => h i ^ 2)
    simp only [hvh, hv2, ← pow_mul] at this
    simpa [nV, hF] using this
  have nV0 : 0 ≤ nV := Finset.sum_nonneg fun i _ => by rcases hv i with h' | h' <;> simp [h']
  have sq_dd : (∑ i, ∑ j, dd i j) ^ 2 ≤ 2 * (A ^ 2 * ε ^ 2) + 2 * (B ^ 2 * ε * nV) := by
    have hx : (A * ε ^ 2 * E * F) ^ 2 ≤ A ^ 2 * ε ^ 2 := by
      have e : (A * ε ^ 2 * E * F) ^ 2 = A ^ 2 * ε ^ 2 * (ε * F * E) ^ 2 := by ring
      rw [e]
      have : (ε * F * E) ^ 2 ≤ 1 := by nlinarith [mul_nonneg (mul_nonneg hε hF0) hE0.le]
      nlinarith [sq_nonneg (A * ε)]
    have hy : (B * ε * E * ∑ i, h i ^ 2) ^ 2 ≤ B ^ 2 * ε * nV := by
      have e : (B * ε * E * ∑ i, h i ^ 2) ^ 2 = B ^ 2 * ε ^ 2 * E ^ 2 * (∑ i, h i ^ 2) ^ 2 := by ring
      rw [e]
      calc _ ≤ B ^ 2 * ε ^ 2 * E ^ 2 * (nV * F) := by gcongr
        _ = B ^ 2 * ε * nV * ((ε * F * E) * E) := by ring
        _ ≤ B ^ 2 * ε * nV * (1 * 1) := by gcongr
        _ = _ := by ring
    have ab := abs_le.mp sumdd
    have hpos : 0 ≤ A * ε ^ 2 * E * F + B * ε * E * ∑ i, h i ^ 2 := le_trans (abs_nonneg _) sumdd
    calc (∑ i, ∑ j, dd i j) ^ 2 ≤ (A * ε ^ 2 * E * F + B * ε * E * ∑ i, h i ^ 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) sumdd 2
      _ ≤ 2 * (A * ε ^ 2 * E * F) ^ 2 + 2 * (B * ε * E * ∑ i, h i ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (A * ε ^ 2 * E * F - B * ε * E * ∑ i, h i ^ 2)]
      _ ≤ _ := by linarith
  -- the first-order coefficient
  have sq_d : ∑ i, ∑ j, d i j ^ 2 ≤ 48 * D₁ ^ 2 * ε := by
    calc ∑ i, ∑ j, d i j ^ 2 ≤ ∑ i, ∑ j : Fin 3, 16 * D₁ ^ 2 * ε ^ 2 * E ^ 2 * h i ^ 4 := by
          gcongr with i _ j _
          have e : d i j ^ 2 = 16 * ε ^ 2 * E ^ 2 * (h i ^ 6 * p i j ^ 2) := by simp only [d]; ring
          rw [e]
          have : h i ^ 6 * p i j ^ 2 ≤ D₁ ^ 2 * h i ^ 4 := by
            nlinarith [h4 i, p2 i j, sq_nonneg (p i j), pow_nonneg (hh i).1 6, pow_nonneg (hh i).1 4]
          nlinarith [sq_nonneg (ε * E)]
      _ = 48 * D₁ ^ 2 * ε * ((ε * F * E) * E) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hF,
            Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; push_cast; ring
      _ ≤ 48 * D₁ ^ 2 * ε * (1 * 1) := by gcongr
      _ = _ := by ring
  have dv (i : Fin N) (j : Fin 3) : d i j = v i * d i j := by
    rcases hv i with h' | h'
    · simp [h', d, hv0 i h']
    · simp [h']
  -- assemble
  have split : (-(1/2) : ℂ) * ∑ i, ∑ j, ((dd i j : ℂ) * z + 2 * ((d i j : ℂ) * w i j)) =
      (-(1/2) : ℂ) * (((∑ i, ∑ j, dd i j : ℝ) : ℂ) * z) +
        (-(1 : ℂ)) * ∑ i, ∑ j, (d i j : ℂ) * w i j := by
    simp only [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [split]
  have n1 : ‖(-(1/2) : ℂ) * (((∑ i, ∑ j, dd i j : ℝ) : ℂ) * z)‖ ^ 2 =
      (1/4) * (∑ i, ∑ j, dd i j) ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    norm_num
    ring
  have n2 : ‖∑ i, ∑ j, (d i j : ℂ) * w i j‖ ^ 2 ≤ (48 * D₁ ^ 2 * ε) * ∑ i, v i * ∑ j, ‖w i j‖ ^ 2 := by
    have tri : ‖∑ i, ∑ j, (d i j : ℂ) * w i j‖ ≤ ∑ i, ∑ j, |d i j| * (v i * ‖w i j‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases hv i with h' | h'
      · have : d i j = 0 := by rw [dv, h', zero_mul]
        simp [this]
      · simp [h']
    have cs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin 3))
      (fun a => |d a.1 a.2|) (fun a => v a.1 * ‖w a.1 a.2‖)
    simp only [Fintype.sum_prod_type, sq_abs, mul_pow, hv2] at cs2
    calc _ ≤ (∑ i, ∑ j, |d i j| * (v i * ‖w i j‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) tri 2
      _ ≤ _ := cs2
      _ ≤ (48 * D₁ ^ 2 * ε) * ∑ i, ∑ j, v i * ‖w i j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right sq_d (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
              mul_nonneg (by rcases hv i with h' | h' <;> simp [h']) (sq_nonneg _))
      _ = _ := by simp only [Finset.mul_sum]
  calc _ ≤ 2 * ‖(-(1/2) : ℂ) * (((∑ i, ∑ j, dd i j : ℝ) : ℂ) * z)‖ ^ 2 +
        2 * ‖(-(1 : ℂ)) * ∑ i, ∑ j, (d i j : ℂ) * w i j‖ ^ 2 := by
        have := norm_add_le (-(1/2) * (((∑ i, ∑ j, dd i j : ℝ) : ℂ) * z))
          ((-(1 : ℂ)) * ∑ i, ∑ j, (d i j : ℂ) * w i j)
        nlinarith [norm_nonneg ((-(1/2) : ℂ) * (((∑ i, ∑ j, dd i j : ℝ) : ℂ) * z)),
          norm_nonneg ((-(1 : ℂ)) * ∑ i, ∑ j, (d i j : ℂ) * w i j),
          norm_nonneg ((-(1/2) : ℂ) * (((∑ i, ∑ j, dd i j : ℝ) : ℂ) * z) +
            (-(1 : ℂ)) * ∑ i, ∑ j, (d i j : ℂ) * w i j),
          sq_nonneg (‖(-(1/2) : ℂ) * (((∑ i, ∑ j, dd i j : ℝ) : ℂ) * z)‖ -
            ‖(-(1 : ℂ)) * ∑ i, ∑ j, (d i j : ℂ) * w i j‖)]
    _ ≤ 2 * ((1/4) * (2 * (A ^ 2 * ε ^ 2) + 2 * (B ^ 2 * ε * nV)) * ‖z‖ ^ 2) +
        2 * ((48 * D₁ ^ 2 * ε) * ∑ i, v i * ∑ j, ‖w i j‖ ^ 2) := by
        rw [n1, norm_mul, norm_neg, norm_one, one_mul]
        gcongr
    _ = _ := by ring

/-! ## The jet of the damping and the pointwise commutator -/

section Jet
variable {S : Lattice}

private theorem deriv_damp (ε : ℝ) :
    deriv (fun t : ℝ => Real.exp (-ε * t)) = fun t => -ε * Real.exp (-ε * t) := by
  funext t
  have h := ((hasDerivAt_id t).const_mul (-ε)).exp
  simp only [id, mul_one] at h
  rw [h.deriv]
  ring

private theorem deriv_deriv_damp (ε : ℝ) :
    deriv (deriv fun t : ℝ => Real.exp (-ε * t)) = fun t => ε ^ 2 * Real.exp (-ε * t) := by
  rw [deriv_damp]
  funext t
  have h := (((hasDerivAt_id t).const_mul (-ε)).exp).const_mul (-ε)
  simp only [id, mul_one] at h
  rw [h.deriv]
  ring

theorem damping_d_value (ε : ℝ) (g : WardPilot.Profile S) {N : ℕ} (x : SectorConfig N)
    (i : Fin N) (j : Fin 3) :
    (periodicDampingDerivatives (n := N) ε g).d i j x =
      -ε * Real.exp (-ε * ∑ k, g.val (x k).1 ^ 4) * (4 * g.val (x i).1 ^ 3 * g.d j (x i).1) := by
  let a := g.val (x i).1
  let b := g.d j (x i).1
  show deriv (fun t : ℝ => Real.exp (-ε * t)) (RadialCountGate.profileCount _ x) *
    ((b * a + a * b) * (a * a) + (a * a) * (b * a + a * b)) = _
  rw [deriv_damp]
  change -ε * periodicDamping (n := N) ε g x * _ = _
  rw [periodicDamping_value]
  ring

theorem damping_dd_value (ε : ℝ) (g : WardPilot.Profile S) {N : ℕ} (x : SectorConfig N)
    (i : Fin N) (j : Fin 3) :
    (periodicDampingDerivatives (n := N) ε g).dd i j x =
      ε ^ 2 * Real.exp (-ε * ∑ k, g.val (x k).1 ^ 4) * (4 * g.val (x i).1 ^ 3 * g.d j (x i).1) ^ 2 +
        (-ε * Real.exp (-ε * ∑ k, g.val (x k).1 ^ 4)) *
          (12 * g.val (x i).1 ^ 2 * g.d j (x i).1 ^ 2 + 4 * g.val (x i).1 ^ 3 * g.dd j (x i).1) := by
  let a := g.val (x i).1
  let b := g.d j (x i).1
  let c := g.dd j (x i).1
  show deriv (deriv fun t : ℝ => Real.exp (-ε * t)) (RadialCountGate.profileCount _ x) *
      ((b * a + a * b) * (a * a) + (a * a) * (b * a + a * b)) *
      ((b * a + a * b) * (a * a) + (a * a) * (b * a + a * b)) +
    deriv (fun t : ℝ => Real.exp (-ε * t)) (RadialCountGate.profileCount _ x) *
      ((((c * a + b * b) + (b * b + a * c)) * (a * a) + (b * a + a * b) * (b * a + a * b)) +
        ((b * a + a * b) * (b * a + a * b) + (a * a) * ((c * a + b * b) + (b * b + a * c)))) = _
  rw [deriv_deriv_damp, deriv_damp]
  change ε ^ 2 * periodicDamping (n := N) ε g x * _ * _ + -ε * periodicDamping (n := N) ε g x * _ = _
  rw [periodicDamping_value]
  ring

theorem dampingCorrection_ae {N : ℕ} {g : Rep N} (G : Derivatives S g) (z : SpaceSpinL2 S N) :
    ⇑(correction S G z) =ᵐ[fermionConfigMeasure S N] fun x => (-(1/2) : ℂ) *
      ∑ i, ∑ j, ((G.dd i j x : ℂ) * z x + 2 * ((G.d i j x : ℂ) * WardPilot.first S z i j x)) := by
  let T := fun (i : Fin N) (j : Fin 3) =>
    mult S (G.dd i j) z + (2:ℂ) • mult S (G.d i j) (WardPilot.first S z i j)
  have each : ∀ᵐ x ∂fermionConfigMeasure S N, ∀ i j, T i j x =
      (G.dd i j x : ℂ) * z x + 2 * ((G.d i j x : ℂ) * WardPilot.first S z i j x) := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    filter_upwards [Lp.coeFn_add (mult S (G.dd i j) z) ((2:ℂ) • mult S (G.d i j) (WardPilot.first S z i j)),
      mult_ae S (G.dd i j) z, Lp.coeFn_smul (2:ℂ) (mult S (G.d i j) (WardPilot.first S z i j)),
      mult_ae S (G.d i j) (WardPilot.first S z i j)] with x h₁ h₂ h₃ h₄
    simp only [T, h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul, h₄]
  have inner : ∀ᵐ x ∂fermionConfigMeasure S N, ∀ i, (∑ j, T i j) x = ∑ j, T i j x := by
    rw [eventually_all]; intro i
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (T i)] with x hx
    rw [hx, Finset.sum_apply]
  filter_upwards [Lp.coeFn_smul (-(1/2) : ℂ) (∑ i, ∑ j, T i j),
    Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, T i j), inner, each] with x h₁ h₂ h₃ h₄
  change ((-(1/2) : ℂ) • ∑ i, ∑ j, T i j) x = _
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, Finset.sum_apply]
  simp only [h₃, h₄]

end Jet

/-! ## The commutator of one ket -/

section State
variable {S : Lattice}

/-- The squared commutator of the damping at one ket is bounded by its norm,
its local count and its local kinetic energy on the support `V` of the profile. -/
theorem correction_local_bound (g : WardPilot.Profile S) {ε D₁ D₂ : ℝ} (hε : 0 ≤ ε) (hD₂ : 0 ≤ D₂)
    {V : Set Cell} (hV : MeasurableSet V) (hval : ∀ θ, 0 ≤ g.val θ ∧ g.val θ ≤ 1)
    (hd : ∀ j θ, |g.d j θ| ≤ D₁) (hdd : ∀ j θ, |g.dd j θ| ≤ D₂) (hout : ∀ θ ∉ V, g.val θ = 0)
    {N : ℕ} (z : SpaceSpinL2 S N) :
    ENNReal.ofReal (‖correction S (periodicDampingDerivatives (n := N) ε g) z‖ ^ 2) ≤
      ENNReal.ofReal ((48 * D₁ ^ 2) ^ 2 * ε ^ 2) * ENNReal.ofReal (‖z‖ ^ 2) +
      ENNReal.ofReal ((36 * D₁ ^ 2 + 12 * D₂) ^ 2 * ε) *
        (∫⁻ x, (∑ i, ENNReal.ofReal (V.indicator 1 (x i).1)) * ENNReal.ofReal (‖z x‖ ^ 2)
          ∂fermionConfigMeasure S N) +
      ENNReal.ofReal (96 * D₁ ^ 2 * ε) *
        (∫⁻ x, ∑ i, ENNReal.ofReal (V.indicator 1 (x i).1) *
          ∑ k, ENNReal.ofReal (‖hardySectorGradient S z i k x‖ ^ 2) ∂fermionConfigMeasure S N) := by
  set C₁ := (48 * D₁ ^ 2) ^ 2 * ε ^ 2
  set C₂ := (36 * D₁ ^ 2 + 12 * D₂) ^ 2 * ε
  set C₃ := 96 * D₁ ^ 2 * ε
  have C₂0 : 0 ≤ C₂ := by positivity
  have C₃0 : 0 ≤ C₃ := by positivity
  let v : Cell → ℝ := V.indicator 1
  have v01 (θ : Cell) : v θ = 0 ∨ v θ = 1 := by
    by_cases h : θ ∈ V <;> simp [v, h]
  have v0 (θ : Cell) : 0 ≤ v θ := by rcases v01 θ with h | h <;> simp [h]
  have vm : Measurable v := measurable_one.indicator hV
  let n : SectorConfig N → ℝ≥0∞ := fun x => ∑ i, ENNReal.ofReal (v (x i).1)
  let F₁ : SectorConfig N → ℝ≥0∞ := fun x => ENNReal.ofReal (‖z x‖ ^ 2)
  let F₂ : SectorConfig N → ℝ≥0∞ := fun x => n x * ENNReal.ofReal (‖z x‖ ^ 2)
  let F₃ : SectorConfig N → ℝ≥0∞ := fun x => ∑ i, ENNReal.ofReal (v (x i).1) *
    ∑ k, ENNReal.ofReal (‖hardySectorGradient S z i k x‖ ^ 2)
  have aez : AEMeasurable F₁ (fermionConfigMeasure S N) :=
    ((Lp.aestronglyMeasurable z).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have aen : AEMeasurable n (fermionConfigMeasure S N) :=
    (Finset.measurable_fun_sum _ fun i _ => ENNReal.measurable_ofReal.comp
      (vm.comp (measurable_fst.comp (measurable_pi_apply i)))).aemeasurable
  rw [← lintegral_norm_sq_eq, ← lintegral_norm_sq_eq]
  calc _ ≤ ∫⁻ x, ENNReal.ofReal C₁ * F₁ x + ENNReal.ofReal C₂ * F₂ x + ENNReal.ofReal C₃ * F₃ x
        ∂fermionConfigMeasure S N := by
        apply lintegral_mono_ae
        filter_upwards [dampingCorrection_ae (periodicDampingDerivatives (n := N) ε g) z] with x hx
        rw [hx]
        simp only [damping_d_value, damping_dd_value, wardFirst_eq_hardySectorGradient]
        have alg := damping_algebra hε hD₂ (fun k => g.val (x k).1) (fun k j => g.d j (x k).1)
          (fun k j => g.dd j (x k).1) (fun k => v (x k).1) (fun k => hval _) (fun k j => hd j _)
          (fun k j => hdd j _) (fun k => v01 _)
          (fun k hk => hout _ fun hm => by simp [v, hm] at hk) (z x)
          (fun k j => hardySectorGradient S z k j x)
        refine (ENNReal.ofReal_le_ofReal alg).trans ?_
        have sv : 0 ≤ ∑ i, v (x i).1 := Finset.sum_nonneg fun i _ => v0 _
        have sw : 0 ≤ ∑ i, v (x i).1 * ∑ j, ‖hardySectorGradient S z i j x‖ ^ 2 :=
          Finset.sum_nonneg fun i _ => mul_nonneg (v0 _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
        rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C₃0,
          ENNReal.ofReal_mul (mul_nonneg C₂0 sv) , ENNReal.ofReal_mul C₂0,
          ENNReal.ofReal_sum_of_nonneg (fun i _ => v0 _),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (v0 _) (Finset.sum_nonneg fun j _ => sq_nonneg _))]
        simp only [F₁, F₂, F₃, n, mul_assoc]
        gcongr with i
        rw [ENNReal.ofReal_mul (v0 _), ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
    _ = _ := by
        have a₁ : AEMeasurable (fun x => ENNReal.ofReal C₁ * F₁ x) (fermionConfigMeasure S N) :=
          aez.const_mul _
        have a₂ : AEMeasurable (fun x => ENNReal.ofReal C₁ * F₁ x + ENNReal.ofReal C₂ * F₂ x)
            (fermionConfigMeasure S N) := a₁.add ((aen.mul aez).const_mul _)
        rw [lintegral_add_left' a₂, lintegral_add_left' a₁, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The squared spectator commutator at the removal of a mode from one
fermionic ket, bounded by the local count and kinetic energy of the ket. -/
theorem dampingCommutatorSq_local (g : WardPilot.Profile S) {ε D₁ D₂ : ℝ} (hε : 0 ≤ ε) (hD₂ : 0 ≤ D₂)
    {V : Set Cell} (hV : MeasurableSet V) (hval : ∀ θ, 0 ≤ g.val θ ∧ g.val θ ≤ 1)
    (hd : ∀ j θ, |g.d j θ| ≤ D₁) (hdd : ∀ j θ, |g.dd j θ| ≤ D₂) (hout : ∀ θ ∉ V, g.val θ = 0)
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    {N : ℕ} (ψ : FermionSpace S N) (hψ : sectorMemH1 S ψ.val) (hψ1 : ‖ψ‖ ≤ 1) :
    ENNReal.ofReal (dampingCommutatorSq S u hu ε g ψ) ≤
      ENNReal.ofReal ((48 * D₁ ^ 2) ^ 2 * ε ^ 2) +
      ENNReal.ofReal ((36 * D₁ ^ 2 + 12 * D₂) ^ 2 * ε) *
        (∫⁻ x, (∑ i, ENNReal.ofReal (V.indicator 1 (x i).1)) * ENNReal.ofReal (‖ψ.val x‖ ^ 2)
          ∂fermionConfigMeasure S N) +
      ENNReal.ofReal (96 * D₁ ^ 2 * ε) *
        (∫⁻ x, ∑ i, ENNReal.ofReal (V.indicator 1 (x i).1) *
          ∑ k, ENNReal.ofReal (‖hardySectorGradient S ψ.val i k x‖ ^ 2) ∂fermionConfigMeasure S N) := by
  cases N with
  | zero => simp [dampingCommutatorSq]
  | succ n =>
    change ENNReal.ofReal (‖correction S (periodicDampingDerivatives (n := n) ε g)
      (annihilate S n u hu ψ).val‖ ^ 2) ≤ _
    refine (correction_local_bound g hε hD₂ hV hval hd hdd hout _).trans ?_
    obtain ⟨_, rem⟩ := oneModeRemovalLocal S n u hu ψ hψ
    obtain ⟨count, kin⟩ := rem (V.indicator 1) (measurable_one.indicator hV)
      (fun θ => Set.indicator_nonneg (fun _ _ => zero_le_one) θ)
    have norm1 : ENNReal.ofReal (‖(annihilate S n u hu ψ).val‖ ^ 2) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      have h1 : ‖annihilate S n u hu ψ‖ ≤ 1 :=
        ((annihilate S n u hu).le_opNorm ψ).trans
          ((mul_le_mul (annihilate_norm_le S n u hu) hψ1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      exact pow_le_one₀ (norm_nonneg _) h1
    gcongr
    calc _ ≤ ENNReal.ofReal ((48 * D₁ ^ 2) ^ 2 * ε ^ 2) * 1 := by gcongr
      _ = _ := mul_one _

end State

end ThermalCrystals.PhysicalSpectator

namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator BlobBudget GateKinetic

/-- Uniform jet bounds of the outer collar profile on every supertorus in
which the collar fits: the value lies in `[0,1]` and vanishes off the
projected ball of radius `4R`, and the first and second diagonal derivatives
are bounded by constants of the Euclidean bump alone. -/
theorem residualCollarProfile_bounds {R : ℝ} (hR : 0 < R) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ ∀ S : Lattice, 2 * (2 * R) < greenInjectivityRadius S →
      (∀ θ, 0 ≤ (residualCollarProfile S hR).val θ ∧ (residualCollarProfile S hR).val θ ≤ 1) ∧
      (∀ j θ, |(residualCollarProfile S hR).d j θ| ≤ D₁) ∧
      (∀ j θ, |(residualCollarProfile S hR).dd j θ| ≤ D₂) ∧
      (∀ θ ∉ greenProjection S '' closedBall 0 (2 * (2 * R)), (residualCollarProfile S hR).val θ = 0) := by
  let hR2 := mul_pos two_pos hR
  let f : Phys → ℝ := collarBump hR2
  have hf : ContDiff ℝ ∞ f := (collarBump hR2).contDiff
  have hc : HasCompactSupport f := (collarBump hR2).hasCompactSupport
  let e (j : Fin 3) : Phys := EuclideanSpace.single j 1
  let f₁ (j : Fin 3) : Phys → ℝ := fun x => fderiv ℝ f x (e j)
  let f₂ (j : Fin 3) : Phys → ℝ := fun x => fderiv ℝ (f₁ j) x (e j)
  have c₁ (j : Fin 3) : ContDiff ℝ ∞ (f₁ j) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have c₂ (j : Fin 3) : ContDiff ℝ ∞ (f₂ j) :=
    ((c₁ j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have k₁ (j : Fin 3) : HasCompactSupport (f₁ j) := hc.fderiv_apply ℝ _
  have k₂ (j : Fin 3) : HasCompactSupport (f₂ j) := (k₁ j).fderiv_apply ℝ _
  choose B₁ hB₁ using fun j => (c₁ j).continuous.bounded_above_of_compact_support (k₁ j)
  choose B₂ hB₂ using fun j => (c₂ j).continuous.bounded_above_of_compact_support (k₂ j)
  have s₁ (j : Fin 3) : tsupport (f₁ j) ⊆ closedBall 0 (2 * (2 * R)) :=
    (tsupport_fderiv_apply_subset ℝ _).trans (collarBump_support hR2)
  have s₂ (j : Fin 3) : tsupport (f₂ j) ⊆ closedBall 0 (2 * (2 * R)) :=
    (tsupport_fderiv_apply_subset ℝ _).trans (s₁ j)
  have le (B : Fin 3 → ℝ) (j : Fin 3) : B j ≤ ∑ k, |B k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j))
  refine ⟨∑ k, |B₁ k|, ∑ k, |B₂ k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun S fit => ?_⟩
  obtain ⟨_, L, _, left, _⟩ := windowGate_lift S 0 (by positivity : 0 ≤ 2 * (2 * R)) fit
  obtain ⟨v01, _, out⟩ := collarField_spec S hR2 fit
  have bound (F : Phys → ℝ) (hF : tsupport F ⊆ closedBall 0 (2 * (2 * R))) (B : ℝ)
      (hB : ∀ x, ‖F x‖ ≤ B) (θ : Cell) : |periodizedSmear S F θ| ≤ B := by
    rw [chart_periodized S L left hF θ]
    by_cases h : θ ∈ greenProjection S '' closedBall 0 (2 * (2 * R))
    · rw [indicator_of_mem h]; exact hB _
    · rw [indicator_of_notMem h, abs_zero]; exact (norm_nonneg (F 0)).trans (hB 0)
  refine ⟨v01, fun j θ => (bound (f₁ j) (s₁ j) _ (hB₁ j) θ).trans (le B₁ j),
    fun j θ => (bound (f₂ j) (s₂ j) _ (hB₂ j) θ).trans (le B₂ j), out⟩

/-- **The spectator kinetic commutator of the quartic collar damping is
bounded uniformly in the supercell.** The inputs are those of
`physical_mean_kinetic`; the fermionic removal inequality
(`oneModeRemovalLocal`) and the local Gibbs budget
(`gibbs_local_cell_budget`) carry the local count and kinetic energy of the
removed kets to those of the Gibbs state. -/
theorem collarSpectatorCommutatorBound_of_weyl {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson) (hW : HarmonicWeylLaw) :
    CollarSpectatorCommutatorBound Λ M β := by
  intro R hR ε hε0 _
  have hε : 0 ≤ ε := hε0.le
  obtain ⟨D₁, D₂, hD₁, hD₂, geo⟩ := residualCollarProfile_bounds hR
  obtain ⟨C, hC, budget⟩ := gibbs_local_cell_budget M hβ hN hP hW (R := 2 * (2 * R)) (by positivity)
  set C₁ := (48 * D₁ ^ 2) ^ 2 * ε ^ 2
  set C₂ := (36 * D₁ ^ 2 + 12 * D₂) ^ 2 * ε
  set C₃ := 96 * D₁ ^ 2 * ε
  set K := C₁ + C₂ * C + C₃ * C
  have K0 : 0 ≤ K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  have r0 : 0 < greenInjectivityRadius Λ := (greenInjectivityRadius_spec Λ).1
  have large : ∀ᶠ l : ℕ in atTop, 2 * (2 * R) < (l : ℝ) * greenInjectivityRadius Λ :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const r0).eventually_gt_atTop _
  filter_upwards [large] with l hlarge hl B s u hu _ _ _
  let S := Λ.supercell l hl
  have fit : 2 * (2 * R) < greenInjectivityRadius S := by
    rw [window_supercell_injectivity Λ l hl]; exact hlarge
  obtain ⟨hval, hd, hdd, hout⟩ := geo S fit
  let V := greenProjection S '' closedBall 0 (2 * (2 * R))
  have hV : MeasurableSet V := measurableSet_radialCoreBall S 0 _
  let g := residualCollarProfile S hR
  let p := canonicalGibbs B.levels
  have p0 (j : ℕ) : 0 ≤ p j := (canonicalGibbs_pos _ j).le
  let dsq := fun j => dampingCommutatorSq S u hu ε g (B.fermionKet j)
  have dsq0 (j : ℕ) : 0 ≤ dsq j := by
    simp only [dsq]
    generalize B.fermionKet j = ψ
    generalize M.q * l ^ 3 = N at ψ
    cases N <;> simp [dampingCommutatorSq]
  let vV : Cell → ℝ := V.indicator 1
  have vm : Measurable vV := measurable_one.indicator hV
  let cnt := fun j => ∫⁻ x, (∑ i, ENNReal.ofReal (vV (x i).1)) * ENNReal.ofReal (‖B.ψ j x‖ ^ 2)
    ∂fermionConfigMeasure S (M.q * l ^ 3)
  let kin := fun j => ∫⁻ x, ∑ i, ENNReal.ofReal (vV (x i).1) *
    ∑ k, ENNReal.ofReal (‖hardySectorGradient S (B.ψ j) i k x‖ ^ 2) ∂fermionConfigMeasure S (M.q * l ^ 3)
  have each (j : ℕ) : ENNReal.ofReal (dsq j) ≤
      ENNReal.ofReal C₁ + ENNReal.ofReal C₂ * cnt j + ENNReal.ofReal C₃ * kin j :=
    dampingCommutatorSq_local g hε hD₂ hV hval hd hdd hout u hu (B.fermionKet j) (B.graph j).memH1
      (B.ortho.1 j).le
  obtain ⟨kb, cb⟩ := budget l hl B vV 1 one_pos vm
    (fun θ => ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) θ,
      Set.indicator_le_self' (fun _ _ => zero_le_one) θ⟩)
    (fun θ hθ => Set.indicator_of_notMem hθ _)
  have hcnt : ∑' j, ENNReal.ofReal (p j) * cnt j =
      ∫⁻ q, ∑ i, ENNReal.ofReal (vV (q i).1) ∂B.configurationLaw := by
    rw [GibbsCell.configurationLaw, lintegral_sum_measure]
    refine tsum_congr fun j => ?_
    have gm : Measurable fun q : SectorConfig (M.q * l ^ 3) => ∑ i, ENNReal.ofReal (vV (q i).1) :=
      Finset.measurable_sum _ fun i _ => (vm.comp (measurable_fst.comp
        (measurable_pi_apply i))).ennreal_ofReal
    rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀
      ((Lp.aestronglyMeasurable (B.ψ j)).norm.aemeasurable.pow_const 2).ennreal_ofReal gm.aemeasurable]
    simp only [cnt, Pi.mul_apply, mul_comm (ENNReal.ofReal (‖B.ψ j _‖ ^ 2))]
    rfl
  have hkin : ∑' j, ENNReal.ofReal (p j) * kin j = B.kineticPairing fun q i => ENNReal.ofReal (vV (q i).1) :=
    rfl
  have total : ∑' j, ENNReal.ofReal (p j * dsq j) ≤ ENNReal.ofReal K := by
    calc ∑' j, ENNReal.ofReal (p j * dsq j)
        ≤ ∑' j, (ENNReal.ofReal (p j) * ENNReal.ofReal C₁ + ENNReal.ofReal C₂ * (ENNReal.ofReal (p j) * cnt j) +
            ENNReal.ofReal C₃ * (ENNReal.ofReal (p j) * kin j)) := by
          refine tsum_le_tsum fun j => ?_
          rw [ENNReal.ofReal_mul (p0 j)]
          calc _ ≤ ENNReal.ofReal (p j) * (ENNReal.ofReal C₁ + ENNReal.ofReal C₂ * cnt j +
                ENNReal.ofReal C₃ * kin j) := by gcongr; exact each j
            _ = _ := by ring
      _ = (∑' j, ENNReal.ofReal (p j)) * ENNReal.ofReal C₁ +
            ENNReal.ofReal C₂ * (∑' j, ENNReal.ofReal (p j) * cnt j) +
            ENNReal.ofReal C₃ * (∑' j, ENNReal.ofReal (p j) * kin j) := by
          rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left]
      _ ≤ 1 * ENNReal.ofReal C₁ + ENNReal.ofReal C₂ * ENNReal.ofReal (C * 1) +
            ENNReal.ofReal C₃ * ENNReal.ofReal (C * 1) := by
          rw [hcnt, hkin, ← ENNReal.ofReal_tsum_of_nonneg p0 (canonicalGibbs_summable _),
            canonicalGibbs_sum_one, ENNReal.ofReal_one]
          gcongr
      _ = ENNReal.ofReal K := by
          rw [one_mul, mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have nn (j : ℕ) : 0 ≤ p j * dsq j := mul_nonneg (p0 j) (dsq0 j)
  have ne : ∑' j, ENNReal.ofReal (p j * dsq j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top total
  have summ : Summable fun j => p j * dsq j := by
    simpa [ENNReal.toReal_ofReal (nn _)] using ENNReal.summable_toReal ne
  refine ⟨summ, ?_⟩
  rw [Real.sq_sqrt K0]
  rw [← ENNReal.ofReal_tsum_of_nonneg nn summ] at total
  exact (ENNReal.ofReal_le_ofReal_iff K0).mp total

theorem eventualSpectatorReadouts_of_coulomb {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (hGN : SpectatorInterpolation) (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson)
    (hW : HarmonicWeylLaw) (coul : CollarCoulombCommutatorBound Λ M β) : EventualSpectatorReadouts Λ M β :=
  eventualSpectatorReadouts_of_commutators M hβ hGN (collarSpectatorCommutatorBound_of_weyl M hβ hN hP hW) coul

end ThermalCrystals.PhysicalBoundary

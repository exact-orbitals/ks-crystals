import ThermalCrystals.SharedTaggedHessianShellResidual
import ThermalCrystals.SharedTaggedHessianKineticCosts
import ThermalCrystals.SharedTaggedHessianGateCost

/-! # The cutoff commutator residual term

The cutoff commutator term `kin·A(θe, g) - A(K(θe), g)` of the anchor
transfer residual, summed over plane-wave modes, is the particle number
times the squared first-order cutoff commutator of the shell-gated column
(`cutoff_kinetic_sum`). On the plateau of the count profile the gate does
not differentiate, so the shell sum of these commutators is paid by the
count-weighted kinetic energy and the count moment. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

/-- `cutoff_kinetic_sum` for any positive particle number, with the sign of
the residual term. -/
theorem cutoff_commutator_modes {S : Lattice} {N : ℕ} (hN : 1 ≤ N) (θ : WardPilot.Profile S)
    (g : Fin 2 → Mode S) (unit : ∀ s, ‖g s‖ = 1) (u : FermionSpace S N) (hu : sectorMemH2 S u.val) :
    let T (p : Fin 2 × (Fin 3 → ℤ)) :=
      ((S.kin 0 p.2 : ℝ) : ℂ) • taggedReplacement S (cutoffPlaneWave S θ.val p.1 p.2) (g p.1) N u -
        taggedReplacement S (probeKinOp S (cutoffPlaneWave S θ.val p.1 p.2) (clipped_mode_graph S θ p.1 p.2))
          (g p.1) N u
    Summable (fun p => ‖T p‖^2) ∧
      ∑' p, ‖T p‖^2 ≤ (N:ℝ) * ‖correction S (SharedWard.tagCutJet ⟨0, hN⟩ θ) u.val‖^2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  intro T
  have h := cutoff_kinetic_sum S θ g unit u hu
  have eq (p : Fin 2 × (Fin 3 → ℤ)) : ‖T p‖^2 = ‖taggedReplacement S (probeKinOp S
      (cutoffPlaneWave S θ.val p.1 p.2) (clipped_mode_graph S θ p.1 p.2)) (g p.1) (n+1) u -
      (S.kin 0 p.2 : ℂ) • (taggedReplacement S (cutoffPlaneWave S θ.val p.1 p.2) (g p.1) (n+1) u)‖^2 := by
    rw [← norm_neg]; congr 2; simp only [T, neg_sub]
  simp only [eq]
  push_cast
  exact h

theorem cut_sq_integrable {S : Lattice} {N : ℕ} (f : C(Cell,ℝ)) (i0 : Fin N) (w : SpaceSpinL2 S N) :
    Integrable (fun q : SectorConfig N => f (q i0).1 ^ 2 * ‖w q‖^2) (fermionConfigMeasure S N) := by
  have hx : Integrable (fun q => ‖w q‖^2) (fermionConfigMeasure S N) := (Lp.memLp _).norm.integrable_sq
  have meas : Measurable (fun q : SectorConfig N => f (q i0).1 ^ 2) :=
    (f.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i0))).pow_const 2
  exact hx.bdd_mul meas.aestronglyMeasurable (c := ‖f‖^2) (.of_forall fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (q i0).1) 2)

theorem gate_continuous {N : ℕ} (χ : C(Cell,ℝ)) (j : ℕ) :
    Continuous (fun q : SectorConfig N => shellGate j (∑ k, χ (q k).1) ^ 2) :=
  ((shellGate_smooth j).continuous.comp (continuous_finsetSum _ fun k _ =>
    χ.continuous.comp (continuous_fst.comp (continuous_apply k)))).pow 2

theorem gate_sq_le_one (j : ℕ) (m : ℝ) : shellGate j m ^ 2 ≤ 1 :=
  pow_le_one₀ (shellGate_nonneg j m) (shellProfile_range _).2

theorem gated_integrable {S : Lattice} {N : ℕ} (χ : C(Cell,ℝ)) (j : ℕ) {X : SectorConfig N → ℝ}
    (hX : Integrable X (fermionConfigMeasure S N)) :
    Integrable (fun q => shellGate j (∑ k, χ (q k).1) ^ 2 * X q) (fermionConfigMeasure S N) :=
  hX.bdd_mul (gate_continuous χ j).aestronglyMeasurable (c := 1) (.of_forall fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact gate_sq_le_one j _)

theorem half_six_sq (z w : Fin 3 → ℂ) :
    ‖(-(1/2:ℂ)) * ∑ a, (z a + 2 * w a)‖^2 ≤ (3/2) * ∑ a, (‖z a‖^2 + 4 * ‖w a‖^2) := by
  have h1 : ‖∑ a, (z a + 2 * w a)‖ ≤ ∑ a, (‖z a‖ + 2 * ‖w a‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul]; norm_num
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_mul, mul_pow, show ‖(-(1/2:ℂ))‖ = 1/2 by norm_num]
  simp only [Fin.sum_univ_three] at h2 ⊢
  nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖), sq_nonneg (‖z 0‖ - ‖z 2‖), sq_nonneg (‖z 1‖ - ‖z 2‖),
    sq_nonneg (‖z 0‖ - 2*‖w 0‖), sq_nonneg (‖z 0‖ - 2*‖w 1‖), sq_nonneg (‖z 0‖ - 2*‖w 2‖),
    sq_nonneg (‖z 1‖ - 2*‖w 0‖), sq_nonneg (‖z 1‖ - 2*‖w 1‖), sq_nonneg (‖z 1‖ - 2*‖w 2‖),
    sq_nonneg (‖z 2‖ - 2*‖w 0‖), sq_nonneg (‖z 2‖ - 2*‖w 1‖), sq_nonneg (‖z 2‖ - 2*‖w 2‖),
    sq_nonneg (‖w 0‖ - ‖w 1‖), sq_nonneg (‖w 0‖ - ‖w 2‖), sq_nonneg (‖w 1‖ - ‖w 2‖)]

/-- The squared cutoff commutator of a shell-gated column: on the plateau of
the count profile only the cutoff differentiates. -/
theorem shell_correction_le {S : Lattice} {N : ℕ} (hN : 1 ≤ N) (χ θ : WardPilot.Profile S)
    (plateau : ∀ a y, (χ.d a y = 0 ∧ χ.dd a y = 0) ∨ (θ.val y = 0 ∧ θ.d a y = 0)) (j : ℕ)
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    ‖correction S (SharedWard.tagCutJet ⟨0, hN⟩ θ)
        (mult S (mapRep (shellGate j) (shellGate_smooth j).continuous (profileCount (N := N) χ.val)) u)‖^2 ≤
      (3/2) * ∑ a, ∫ q, shellGate j (∑ k, χ.val (q k).1) ^ 2 *
        (θ.dd a (q ⟨0, hN⟩).1 ^ 2 * ‖u q‖^2 + 4 * (θ.d a (q ⟨0, hN⟩).1 ^ 2 *
          ‖WardPilot.first S u ⟨0, hN⟩ a q‖^2)) ∂fermionConfigMeasure S N := by
  let i0 : Fin N := ⟨0, hN⟩
  let μ := fermionConfigMeasure S N
  let G := mapRep (shellGate j) (shellGate_smooth j).continuous (profileCount (N := N) χ.val)
  let Gj := scalarJet (profileCountJet (N := N) χ) (shellGate_smooth j)
  let v := mult S G u
  have hc := correction_ae S (SharedWard.tagCutJet i0 θ) v
  have hv := mult_ae S G u
  have hf (a : Fin 3) := (directional_product S Gj u hu i0 a).1
  have hfa : ∀ᵐ q ∂μ, ∀ a, WardPilot.first S v i0 a q =
      (Gj.d i0 a q : ℂ) * u q + (G q : ℂ) * WardPilot.first S u i0 a q := by
    rw [ae_all_iff]; intro a
    filter_upwards [Lp.coeFn_add (mult S (Gj.d i0 a) u) (mult S G (WardPilot.first S u i0 a)),
      mult_ae S (Gj.d i0 a) u, mult_ae S G (WardPilot.first S u i0 a)] with q h1 h2 h3
    change WardPilot.first S (mult S G u) i0 a q = _
    rw [hf a, h1, Pi.add_apply, h2, h3]
  have point : ∀ᵐ q ∂μ, ‖correction S (SharedWard.tagCutJet i0 θ) v q‖^2 ≤
      (3/2) * ∑ a, shellGate j (∑ k, χ.val (q k).1) ^ 2 *
        (θ.dd a (q i0).1 ^ 2 * ‖u q‖^2 + 4 * (θ.d a (q i0).1 ^ 2 * ‖WardPilot.first S u i0 a q‖^2)) := by
    filter_upwards [hc, hv, hfa] with q h1 h2 h3
    rw [h1]
    have red : (∑ i, ∑ a, (((SharedWard.tagCutJet i0 θ).dd i a q : ℂ) * v q +
        2 * ((SharedWard.tagCutJet i0 θ).d i a q : ℂ) * WardPilot.first S v i a q)) =
        ∑ a, ((θ.dd a (q i0).1 : ℂ) * v q + 2 * ((θ.d a (q i0).1 : ℂ) * WardPilot.first S v i0 a q)) := by
      rw [Finset.sum_eq_single i0]
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp [SharedWard.tagCutJet, SharedWard.tagCut]; ring
      · intro i _ hi
        have : i0 ≠ i := fun h => hi h.symm
        simp [SharedWard.tagCutJet, this]
      · simp
    rw [red]
    refine (half_six_sq _ _).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have gv : (G q : ℝ) = shellGate j (∑ k, χ.val (q k).1) := by
      simp [G, mapRep, profileCount_value]
    have cross : θ.d a (q i0).1 * Gj.d i0 a q = 0 := by
      have : Gj.d i0 a q = deriv (shellGate j) (profileCount χ.val q) * χ.d a (q i0).1 := rfl
      rw [this]
      rcases plateau a (q i0).1 with h | h
      · rw [h.1]; ring
      · rw [h.2]; ring
    rw [h2, h3 a]
    have e : (θ.d a (q i0).1 : ℂ) * ((Gj.d i0 a q : ℂ) * u q + (G q : ℂ) * WardPilot.first S u i0 a q) =
        ((θ.d a (q i0).1 * G q : ℝ) : ℂ) * WardPilot.first S u i0 a q := by
      have : ((θ.d a (q i0).1 : ℂ) * (Gj.d i0 a q : ℂ)) = 0 := by exact_mod_cast cross
      push_cast; linear_combination u q * this
    rw [e, show (θ.dd a (q i0).1 : ℂ) * ((G q : ℂ) * u q) = ((θ.dd a (q i0).1 * G q : ℝ) : ℂ) * u q by
      push_cast; ring]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, gv]
    ring
  have iX (a : Fin 3) : Integrable (fun q => θ.dd a (q i0).1 ^ 2 * ‖u q‖^2 +
      4 * (θ.d a (q i0).1 ^ 2 * ‖WardPilot.first S u i0 a q‖^2)) μ :=
    (cut_sq_integrable (θ.dd a) i0 u).add ((cut_sq_integrable (θ.d a) i0 _).const_mul 4)
  have iR (a : Fin 3) := gated_integrable (S := S) χ.val j (iX a)
  calc ‖correction S (SharedWard.tagCutJet i0 θ) v‖^2
      = ∫ q, ‖correction S (SharedWard.tagCutJet i0 θ) v q‖^2 ∂μ := (TaggedHessian.squared_norm_integral _).symm
    _ ≤ ∫ q, (3/2) * ∑ a, shellGate j (∑ k, χ.val (q k).1) ^ 2 *
        (θ.dd a (q i0).1 ^ 2 * ‖u q‖^2 + 4 * (θ.d a (q i0).1 ^ 2 * ‖WardPilot.first S u i0 a q‖^2)) ∂μ :=
        integral_mono_ae (Lp.memLp _).norm.integrable_sq
          ((integrable_finsetSum _ fun a _ => iR a).const_mul _) point
    _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ => iR a]

/-- The shell sum of the squared cutoff commutators of one physical column,
times the particle number, is paid by the count moment and the
count-weighted kinetic energy. -/
theorem column_shell_corrections {S : Lattice} {N : ℕ} (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (alt : u ∈ FermionSpace S N) (hN : 1 ≤ N) (χ θ : WardPilot.Profile S)
    (χr : ∀ x, χ.val x ∈ Icc (0:ℝ) 1)
    (plateau : ∀ a y, (χ.d a y = 0 ∧ χ.dd a y = 0) ∨ (θ.val y = 0 ∧ θ.d a y = 0))
    {Bθ : ℝ} (U : Set Cell) (hU : MeasurableSet U)
    (dθ : ∀ a x, θ.d a x ^ 2 ≤ Bθ^2 * χ.val x) (ddθ : ∀ a x, θ.dd a x ^ 2 ≤ Bθ^2 * U.indicator 1 x)
    (k : ℕ) :
    (N:ℝ) * ∑ j ∈ Finset.range (2*N+2), ‖correction S (SharedWard.tagCutJet ⟨0, hN⟩ θ)
        (mult S (mapRep (shellGate j) (shellGate_smooth j).continuous (profileCount (N := N) χ.val)) u)‖^2 ≤
      (15/2) * (3 * Bθ^2 * WardPilot.moment S U (2*(k+2)+1) u +
        4 * (Bθ^2 * WardPilot.weightedKinetic S χ.val χ.val k u)) := by
  let i0 : Fin N := ⟨0, hN⟩
  let μ := fermionConfigMeasure S N
  let F := Finset.range (2*N+2)
  let X (a : Fin 3) (q : SectorConfig N) := θ.dd a (q i0).1 ^ 2 * ‖u q‖^2 +
    4 * (θ.d a (q i0).1 ^ 2 * ‖WardPilot.first S u i0 a q‖^2)
  have iX (a : Fin 3) : Integrable (X a) μ :=
    (cut_sq_integrable (θ.dd a) i0 u).add ((cut_sq_integrable (θ.d a) i0 _).const_mul 4)
  have each (j : ℕ) := shell_correction_le hN χ θ plateau j u hu
  have step : (∑ j ∈ F, ‖correction S (SharedWard.tagCutJet i0 θ)
      (mult S (mapRep (shellGate j) (shellGate_smooth j).continuous (profileCount (N := N) χ.val)) u)‖^2) ≤
      (15/2) * ∑ a, ∫ q, X a q ∂μ := by
    refine (Finset.sum_le_sum fun j _ => each j).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, show (15/2:ℝ) = (3/2) * 5 by norm_num, mul_assoc, Finset.mul_sum _ _ (5:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← integral_finsetSum _ fun j _ => gated_integrable (S := S) χ.val j (iX a), ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun j _ => gated_integrable (S := S) χ.val j (iX a))
      ((iX a).const_mul 5) fun q => ?_
    have hm : 0 ≤ ∑ k, χ.val (q k).1 := Finset.sum_nonneg fun k _ => (χr _).1
    have hx : 0 ≤ X a q := by dsimp only [X]; positivity
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (shell_overlap hm F) hx
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have perm : (N:ℝ) * ∑ a, ∫ q, X a q ∂μ =
      (∑ a, ∑ i, ∫ q, θ.dd a (q i).1 ^ 2 * ‖u q‖^2 ∂μ) +
        4 * ∑ a, ∑ i, ∫ q, θ.d a (q i).1 ^ 2 * ‖WardPilot.first S u i a q‖^2 ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_window_perm (fun i k => mass_window_perm u alt (fun x => θ.dd a x ^ 2) i k) i0,
      sum_window_perm (fun i k => first_window_perm u hu.memH1 alt a (fun x => θ.d a x ^ 2) i k) i0,
      integral_add (cut_sq_integrable (θ.dd a) i0 u) ((cut_sq_integrable (θ.d a) i0 _).const_mul 4),
      integral_const_mul]
    ring
  have hk := kinetic_cost_le u θ χ.val χ.val (fun x => (χr x).1) (fun x => (χr x).1) k (sq_nonneg Bθ) dθ
  have hm := mass_cost_le u θ U hU (2*(k+2)+1) (by omega) (sq_nonneg Bθ) ddθ
  calc (N:ℝ) * _ ≤ (N:ℝ) * ((15/2) * ∑ a, ∫ q, X a q ∂μ) := mul_le_mul_of_nonneg_left step hN0
    _ = (15/2) * ((N:ℝ) * ∑ a, ∫ q, X a q ∂μ) := by ring
    _ ≤ _ := by
        rw [perm]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith

theorem physicalShell_val {S : Lattice} {N : ℕ} (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S N) :
    (physicalShell S N χ j u).val =
      mult S (mapRep (shellGate j) (shellGate_smooth j).continuous (profileCount (N := N) χ)) u.val := by
  apply Lp.ext
  have hs := countMultiplier_ae S χ
    ⟨shellGate j, shellProfile_smooth.continuous.comp (continuous_const.add continuous_id |>.div_const _)⟩ u
  filter_upwards [hs, mult_ae S (mapRep (shellGate j) (shellGate_smooth j).continuous (profileCount (N := N) χ)) u.val]
    with q h₁ h₂
  change (physicalShell S N χ j u).val q = ((shellGate j (∑ i, χ (q i).1) : ℝ) : ℂ) * u.val q at h₁
  rw [h₁, h₂]
  simp [mapRep, profileCount_value]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

open ShellAnchorData in
/-- **The cutoff commutator term is paid (discharge of one residual term).**
For every anchor data, the anchor-averaged cutoff commutator residual,
summed over modes and count shells, is at most `30 Bθ²` times the window
cost, with no constant term. -/
theorem ShellAnchorData.cutoff_term_bound {B : GibbsCell M β l hl} {y : Phys} {a : ℝ} {ha : 0 < a} {J : ℕ}
    (D : ShellAnchorData B y ha J) (fit : 2*a < greenInjectivityRadius S) {Bθ : ℝ} (hBθ : 0 ≤ Bθ)
    (bound : ∀ (x : Phys) (j : Fin 3), |axisDeriv (ballCount y (a/4)) j x| ≤ Bθ ∧
      |axisDeriv (axisDeriv (ballCount y (a/4)) j) j x| ≤ Bθ) (k : ℕ) :
    ShellSumBound N (D.termMode 1) 0 (30 * Bθ^2) (windowCost B y ha J k) := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (by positivity))
  let θ := physicalCountProfile S y (div_pos ha four_pos)
  let χ := physicalCountProfile S y ha
  obtain ⟨χr, plateau, dθ, ddθ, _⟩ := window_geometry S y ha fit hBθ bound
  let p := canonicalGibbs B.levels
  let v (j t : ℕ) := physicalShell S N χ.val j (B.fermionKet t)
  have hv (j t : ℕ) : sectorMemH2 S (v j t).val :=
    (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) (B.fermionKet t) (B.graph t)).choose
  let corr (j t : ℕ) := ‖correction S (SharedWard.tagCutJet ⟨0, hN⟩ θ) (v j t).val‖^2
  have modes (j : ℕ) (kk : Fin (8*2^j)) (t : ℕ) := cutoff_commutator_modes hN θ (fun s => D.g j s kk)
    (fun s => (D.anchors j s kk).1) (v j t) (hv j t)
  have sm (j : ℕ) (kk : Fin (8*2^j)) (t : ℕ) : Summable (fun e => ‖D.term 1 j e kk t‖^2) := (modes j kk t).1
  have tb (j : ℕ) (kk : Fin (8*2^j)) (t : ℕ) : ∑' e, ‖D.term 1 j e kk t‖^2 ≤ ((N:ℕ):ℝ) * corr j t := (modes j kk t).2
  let c (j : ℕ) : ℝ := ((8*2^j : ℕ) : ℝ)⁻¹
  let Y (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) := c j * ∑ kk, ∑ t ∈ Finset.range J, p t * ‖D.term 1 j e kk t‖^2
  have sY (j : ℕ) : Summable (Y j) :=
    (summable_sum fun kk _ => summable_sum fun t _ => (sm j kk t).mul_left (p t)).mul_left (c j)
  have le (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : D.termMode 1 j e ≤ Y j e := by
    unfold termMode
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun kk _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _))
  have sT (j : ℕ) : Summable (D.termMode 1 j) :=
    Summable.of_nonneg_of_le (fun e => termMode_nonneg D 1 j e) (le j) (sY j)
  have tY (j : ℕ) : ∑' e, Y j e ≤ ∑ t ∈ Finset.range J, p t * (((N:ℕ):ℝ) * corr j t) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum fun kk _ => summable_sum fun t _ => (sm j kk t).mul_left (p t)]
    have inner (kk : Fin (8*2^j)) : ∑' e, ∑ t ∈ Finset.range J, p t * ‖D.term 1 j e kk t‖^2 ≤
        ∑ t ∈ Finset.range J, p t * (((N:ℕ):ℝ) * corr j t) := by
      rw [Summable.tsum_finsetSum fun t _ => (sm j kk t).mul_left (p t)]
      exact Finset.sum_le_sum fun t _ => by
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (tb j kk t) (canonicalGibbs_pos _ _).le
    calc c j * ∑ kk, ∑' e, ∑ t ∈ Finset.range J, p t * ‖D.term 1 j e kk t‖^2
        ≤ c j * ∑ _kk : Fin (8*2^j), ∑ t ∈ Finset.range J, p t * (((N:ℕ):ℝ) * corr j t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kk _ => inner kk) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          have : c j * ((8*2^j : ℕ) : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
          rw [this, one_mul]
  refine ⟨sT, ?_⟩
  have col (t : ℕ) := column_shell_corrections (B.ψ t) (B.graph t) (B.donorKets_fermionic t) hN χ θ χr plateau
    (countWindow S y a) (measurableSet_radialCoreBall S y (2*a)) dθ ddθ k
  calc (∑ j ∈ Finset.range (2*N+2), ∑' e, D.termMode 1 j e)
      ≤ ∑ j ∈ Finset.range (2*N+2), ∑ t ∈ Finset.range J, p t * (((N:ℕ):ℝ) * corr j t) :=
        Finset.sum_le_sum fun j _ => (Summable.tsum_le_tsum (le j) (sT j) (sY j)).trans (tY j)
    _ = ∑ t ∈ Finset.range J, p t * (((N:ℕ):ℝ) * ∑ j ∈ Finset.range (2*N+2), corr j t) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ t ∈ Finset.range J, p t * (30 * Bθ^2 *
          (WardPilot.weightedKinetic S χ.val χ.val k (B.ψ t) +
            WardPilot.moment S (countWindow S y a) (2*(k+2)+1) (B.ψ t))) := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (canonicalGibbs_pos _ _).le
        have h := col t
        have e : (∑ j ∈ Finset.range (2*N+2), corr j t) = ∑ j ∈ Finset.range (2*N+2),
            ‖correction S (SharedWard.tagCutJet ⟨0, hN⟩ θ) (mult S (mapRep (shellGate j)
              (shellGate_smooth j).continuous (profileCount χ.val : GateKinetic.Rep (M.q*l^3))) (B.ψ t))‖^2 :=
          Finset.sum_congr rfl fun j _ => by simp only [corr, v, physicalShell_val]; rfl
        rw [e]
        have w1 := weightedKinetic_nonneg (B.ψ t) χ.val χ.val (fun x => (χr x).1) (fun x => (χr x).1) k
        have w2 := moment_nonneg (countWindow S y a) (2*(k+2)+1) (B.ψ t)
        have b1 := mul_nonneg (sq_nonneg Bθ) w1
        have b2 := mul_nonneg (sq_nonneg Bθ) w2
        nlinarith
    _ = 0 + 30 * Bθ^2 * windowCost B y ha J k := by
        unfold windowCost; rw [zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring

theorem ShellAnchorData.ShellSumBound.mono {n : ℕ} {F : ℕ → Fin 2 × (Fin 3 → ℤ) → ℝ} {A C W A' C' : ℝ}
    (h : ShellAnchorData.ShellSumBound n F A C W) (hA : A ≤ A') (hC : C ≤ C') (hW : 0 ≤ W) :
    ShellAnchorData.ShellSumBound n F A' C' W :=
  ⟨h.1, h.2.trans (by nlinarith)⟩

end ThermalCrystals.PhysicalBoundary

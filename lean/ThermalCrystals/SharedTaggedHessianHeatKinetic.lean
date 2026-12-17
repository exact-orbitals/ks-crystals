import ThermalCrystals.SharedTaggedHessianAnchorTerms
import ThermalCrystals.SharedTaggedHessianHeat

/-! # The reverse heat and anchor kinetic shell-anchor terms

* `reverseHeatTerm`: the reverse KMS heat of the gated replacement is at most
  `‖θe‖²` times the shell-gated Gibbs mass (`gatedReplacement_reverse`); the
  cutoff plane wave has mass at most `m/vol`, so the mode sum is the
  canonical reverse heat sum `tagged_reverse_heat_sum`, and the count shells
  overlap at most five times. The bound is a constant, for every cost.
* `anchorKineticTerm_of_dom`: the anchor-kinetic residual, summed over
  modes, is at most the anchor kinetic price `P·4^j` times the tagged cutoff
  mass of the shell column (`localized_replacement_sum`). On the shell `j`
  the count is at least `2^j/2 - 1`, so the dyadic price is paid by the third
  power of the window count. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

/-! ## Shell gates -/

section Shell
variable {S : Lattice} {n : ℕ}

theorem shell_sq_ae (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S n) :
    ∀ᵐ q ∂fermionConfigMeasure S n,
      ‖(physicalShell S n χ j u).val q‖^2 = shellGate j (∑ i, χ (q i).1) ^ 2 * ‖u.val q‖^2 := by
  filter_upwards [countMultiplier_ae S χ
    ⟨shellGate j, shellProfile_smooth.continuous.comp (continuous_const.add continuous_id |>.div_const _)⟩ u]
    with q h
  change (physicalShell S n χ j u).val q = ((shellGate j (∑ i, χ (q i).1) : ℝ) : ℂ) * u.val q at h
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem shell_norm_sq (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S n) :
    ‖physicalShell S n χ j u‖^2 =
      ∫ q, shellGate j (∑ i, χ (q i).1) ^ 2 * ‖u.val q‖^2 ∂fermionConfigMeasure S n := by
  rw [show ‖physicalShell S n χ j u‖ = ‖(physicalShell S n χ j u).val‖ from rfl,
    ← TaggedHessian.squared_norm_integral]
  exact integral_congr_ae (shell_sq_ae χ j u)

theorem shell_norm_le (χ : C(Cell,ℝ)) (j : ℕ) (u : FermionSpace S n) :
    ‖physicalShell S n χ j u‖^2 ≤ ‖u‖^2 := by
  rw [shell_norm_sq, show ‖u‖ = ‖u.val‖ from rfl, ← TaggedHessian.squared_norm_integral]
  refine integral_mono_of_nonneg (.of_forall fun q => by positivity) (Lp.memLp _).norm.integrable_sq
    (.of_forall fun q => ?_)
  exact mul_le_of_le_one_left (sq_nonneg _) (gate_sq_le_one j _)

theorem shell_norm_sum (χ : C(Cell,ℝ)) (hχ : ∀ x, 0 ≤ χ x) (F : Finset ℕ) (u : FermionSpace S n) :
    ∑ j ∈ F, ‖physicalShell S n χ j u‖^2 ≤ 5 * ‖u‖^2 := by
  simp only [shell_norm_sq]
  have hi := (Lp.memLp u.val).norm.integrable_sq
  rw [← integral_finsetSum _ fun j _ => gated_integrable (S := S) χ j hi, show ‖u‖ = ‖u.val‖ from rfl,
    ← TaggedHessian.squared_norm_integral, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ => gated_integrable (S := S) χ j hi) (hi.const_mul 5)
    fun q => ?_
  dsimp only
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (shell_overlap (Finset.sum_nonneg fun i _ => hχ _) F) (sq_nonneg _)

/-- On the padded shell `j` the dyadic size `2^j` is at most twice one plus
the count, so the dyadic price `4^j` is paid by `(1+count)²`. -/
theorem dyadic_gate_sum {m : ℝ} (hm : 0 ≤ m) (F : Finset ℕ) :
    ∑ j ∈ F, (4:ℝ)^j * shellGate j m ^ 2 ≤ 20 * (1+m)^2 := by
  have each (j : ℕ) : (4:ℝ)^j * shellGate j m ^ 2 ≤ 4*(1+m)^2 * shellGate j m ^ 2 := by
    by_cases hp : padded j m
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h1 := hp.1
      have h2 : (2:ℝ)^j ≤ 2*(1+m) := by linarith
      calc (4:ℝ)^j = ((2:ℝ)^j)^2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (2*(1+m))^2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = 4*(1+m)^2 := by ring
    · rw [shellGate_off hp]; simp
  calc _ ≤ ∑ j ∈ F, 4*(1+m)^2 * shellGate j m ^ 2 := Finset.sum_le_sum fun j _ => each j
    _ = 4*(1+m)^2 * ∑ j ∈ F, shellGate j m ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4*(1+m)^2 * 5 := mul_le_mul_of_nonneg_left (shell_overlap hm F) (by positivity)
    _ = _ := by ring

/-- The mode sum of a localized replacement with a fixed anchor pair is at
most the anchor bound times the tagged cutoff mass of the column. -/
theorem kinetic_modes (hN : 1 ≤ n) (θ : C(Cell,ℝ)) (g : Fin 2 → Mode S) {D : ℝ}
    (bd : ∀ s, ‖g s‖^2 ≤ D) (v : FermionSpace S n) :
    Summable (fun p : Fin 2 × (Fin 3 → ℤ) =>
        ‖taggedReplacement S (cutoffPlaneWave S θ p.1 p.2) (g p.1) n v‖^2) ∧
      ∑' p : Fin 2 × (Fin 3 → ℤ), ‖taggedReplacement S (cutoffPlaneWave S θ p.1 p.2) (g p.1) n v‖^2 ≤
        D * ∫ q, (∑ i, θ (q i).1 ^ 2) * ‖v.val q‖^2 ∂fermionConfigMeasure S n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  obtain ⟨sm, le⟩ := localized_replacement_sum S θ g bd v
  have ta : ‖timesAmplitude S n (θ.comp ⟨Prod.fst, continuous_fst⟩) v.val‖^2 =
      ∫ q, θ (q 0).1 ^ 2 * ‖v.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
    rw [← TaggedHessian.squared_norm_integral]
    refine integral_congr_ae ?_
    filter_upwards [timesAmplitude_ae S n (θ.comp ⟨Prod.fst, continuous_fst⟩) v.val] with q hq
    rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  have perm := sum_window_perm (fun i k => mass_window_perm v.val v.prop (fun x => θ x ^ 2) i k) 0
  have key : ((n:ℝ)+1) * ‖timesAmplitude S n (θ.comp ⟨Prod.fst, continuous_fst⟩) v.val‖^2 =
      ∫ q, (∑ i, θ (q i).1 ^ 2) * ‖v.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
    rw [ta]
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => cut_sq_integrable θ i v.val, perm]
    push_cast; ring
  exact ⟨sm, le.trans_eq (congrArg (D * ·) key)⟩

theorem tagSum_integrable (θ : C(Cell,ℝ)) (w : SpaceSpinL2 S n) :
    Integrable (fun q => (∑ i, θ (q i).1 ^ 2) * ‖w q‖^2) (fermionConfigMeasure S n) := by
  simp only [Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => cut_sq_integrable θ i w

end Shell

/-! ## Uniform mass of the cutoff plane waves -/

theorem cutoff_mode_mass (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (s : Fin 2) (p : Fin 3 → ℤ) :
    ‖cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val s p‖^2 ≤
      (2 * ∫ x, ballCount (0:Phys) (a/4) x) / S.vol := by
  refine (cutoffPlaneWave_mass S _ s p).trans (div_le_div_of_nonneg_right ?_ (vol_pos S).le)
  set θ := physicalCountProfile S y (div_pos ha four_pos)
  have fit4 : 2*(a/4) < greenInjectivityRadius S := by linarith
  have r (x : Cell) := (countProfile_le_window S y (div_pos ha four_pos) fit4 x).1
  have e1 : (∫ x : Cell × Fin 2, θ.val x.1 ^ 2 ∂spaceSpinMeasure S) =
      (∫ x, θ.val x ^ 2 ∂cellMeasure S) * 2 := by
    have := integral_prod_mul (μ := cellMeasure S) (ν := (Measure.count : Measure (Fin 2)))
      (fun x => θ.val x ^ 2) (fun _ => (1:ℝ))
    simp only [mul_one] at this
    rw [this]; simp
  have int : Integrable θ.val (cellMeasure S) :=
    Integrable.of_bound θ.val.continuous.aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_of_nonneg (r x).1]; exact (r x).2)
  have hc : HasCompactSupport (ballCount y (a/4)) :=
    (isCompact_closedBall y (2*(a/4))).of_isClosed_subset (isClosed_tsupport _)
      (ballCount_support y (div_pos ha four_pos))
  have e2 : (∫ x, θ.val x ∂cellMeasure S) = ∫ x, ballCount (0:Phys) (a/4) x := by
    have e : (∫ x, θ.val x ∂cellMeasure S) = ∫ x, periodizedSmear S (ballCount y (a/4)) x ∂cellMeasure S := rfl
    rw [e, periodizedSmear_mass S (ballCount_smooth y (a/4)) hc, ballCount_translate]
    exact integral_sub_right_eq_self (fun x => ballCount 0 (a/4) x) y
  have le : (∫ x, θ.val x ^ 2 ∂cellMeasure S) ≤ ∫ x, θ.val x ∂cellMeasure S :=
    integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) int
      (.of_forall fun x => by nlinarith [(r x).1, (r x).2])
  rw [e1]; linarith

theorem fin_two_tsum {ι : Type*} (g : ι → ℝ) (hg : ∀ p, 0 ≤ g p) (sg : Summable g) :
    Summable (fun e : Fin 2 × ι => g e.2) ∧ ∑' e : Fin 2 × ι, g e.2 = 2 * ∑' p, g p := by
  have hs : Summable (fun e : Fin 2 × ι => g e.2) :=
    (summable_prod_of_nonneg (fun e => hg e.2)).mpr ⟨fun _ => sg, Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' (fun _ => sg), tsum_fintype, Fin.sum_univ_two]
  ring

theorem average_le {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) {b : ℝ} (h : ∀ k, X k ≤ b) :
    ((n:ℝ))⁻¹ * ∑ k, X k ≤ b := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc ((n:ℝ))⁻¹ * ∑ k, X k ≤ ((n:ℝ))⁻¹ * ∑ _k : Fin n, b :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h k) (by positivity)
    _ = b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn'.ne', one_mul]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-! ## The reverse heat term -/

/-- The reverse heat of one gated replacement is at most the mass of the
probe times the shell-gated Gibbs mass. -/
theorem GibbsCell.heat_column_le (B : GibbsCell M β l hl) (f g : Mode S) (unit : ‖g‖ = 1)
    (χ : C(Cell,ℝ)) (j : ℕ)
    (sf : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → f t = 0)
    (sg : ∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → g t = 0) {K : ℝ} (mf : ‖f‖^2 ≤ K) :
    (∑' t, canonicalGibbs B.levels t *
      ‖(gatedReplacement S N f g χ ⟨shellGate j, (shellGate_smooth j).continuous⟩).adjoint (B.ψ t)‖^2) ≤
      K * ∑' t, canonicalGibbs B.levels t * ‖physicalShell S N χ j (B.fermionKet t)‖^2 := by
  let p := canonicalGibbs B.levels
  have hp (t : ℕ) : 0 ≤ p t := (canonicalGibbs_pos _ _).le
  have unitψ (t : ℕ) : ‖B.fermionKet t‖ = 1 := B.ortho.1 t
  have sG : Summable (fun t => p t * ‖physicalShell S N χ j (B.fermionKet t)‖^2) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (hp t) (sq_nonneg _))
      (fun t => by
        have := shell_norm_le χ j (B.fermionKet t)
        rw [unitψ t, one_pow] at this
        exact mul_le_of_le_one_right (hp t) this)
      (canonicalGibbs_summable B.levels)
  have bound (t : ℕ) : p t *
      ‖(gatedReplacement S N f g χ ⟨shellGate j, (shellGate_smooth j).continuous⟩).adjoint (B.ψ t)‖^2 ≤
      K * (p t * ‖physicalShell S N χ j (B.fermionKet t)‖^2) := by
    have h := gatedReplacement_reverse S f g unit χ ⟨shellGate j, (shellGate_smooth j).continuous⟩ sf sg
      (B.fermionKet t)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at h2
    have hK : 0 ≤ ‖physicalShell S N χ j (B.fermionKet t)‖^2 := sq_nonneg _
    calc p t * ‖(gatedReplacement S N f g χ ⟨shellGate j, (shellGate_smooth j).continuous⟩).adjoint
          (B.ψ t)‖^2 ≤ p t * (‖f‖^2 * ‖physicalShell S N χ j (B.fermionKet t)‖^2) :=
          mul_le_mul_of_nonneg_left h2 (hp t)
      _ ≤ p t * (K * ‖physicalShell S N χ j (B.fermionKet t)‖^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mf hK) (hp t)
      _ = _ := by ring
  have sR := sG.mul_left K
  have sL := Summable.of_nonneg_of_le (fun t => mul_nonneg (hp t) (sq_nonneg _)) bound sR
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum bound sL sR

open ShellAnchorData in
/-- **The reverse heat term is a constant (discharge).** For every cost
functional and every anchor choice, the anchor-averaged reverse KMS heat,
summed over modes and count shells, is at most a constant depending only on
the window radius and `β`. -/
theorem reverseHeatTerm (W : ShellCost Λ M β) (k : ℕ) : ReverseHeatTerm Λ M β W k := by
  refine ⟨1, one_pos, fun a ha _ => ?_⟩
  by_cases hb : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, .of_forall fun l hl B => absurd (B.temperature ▸ B.levels.beta_pos) hb⟩
  obtain ⟨Ch, hCh, heat⟩ := tagged_reverse_heat_sum Λ hb
  let m0 := 2 * ∫ x, ballCount (0:Phys) (a/4) x
  have hm0 : 0 ≤ m0 := mul_nonneg zero_le_two (integral_nonneg fun x => (ballCount_range _ _ _).1)
  let c := 2 / (Real.exp 1 * β)
  have hc : 0 ≤ c := by positivity
  refine ⟨2 * c * Ch * m0 * 5, 0, le_rfl, ?_⟩
  filter_upwards [eventually_fit Λ (show 0 < 2*a by positivity)] with l hfit hl B y J D
  have fit := hfit hl
  let p := canonicalGibbs B.levels
  have hp (t : ℕ) : 0 ≤ p t := (canonicalGibbs_pos _ _).le
  let θ := physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)
  let χ := physicalCountProfile (Λ.supercell l hl) y ha
  have χr (x : Cell) := (countProfile_le_window (Λ.supercell l hl) y ha fit x).1
  let Wj (j : ℕ) := ∑' t, p t * ‖physicalShell (Λ.supercell l hl) (M.q*l^3) χ.val j (B.fermionKet t)‖^2
  have unitψ (t : ℕ) : ‖B.fermionKet t‖ = 1 := B.ortho.1 t
  have sW (j : ℕ) : Summable (fun t => p t * ‖physicalShell (Λ.supercell l hl) (M.q*l^3) χ.val j (B.fermionKet t)‖^2) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (hp t) (sq_nonneg _))
      (fun t => by
        have := shell_norm_le χ.val j (B.fermionKet t)
        rw [unitψ t, one_pow] at this
        exact mul_le_of_le_one_right (hp t) this)
      (canonicalGibbs_summable B.levels)
  have hW (j : ℕ) : 0 ≤ Wj j := tsum_nonneg fun t => mul_nonneg (hp t) (sq_nonneg _)
  have hv := vol_pos (Λ.supercell l hl)
  let H (j : ℕ) (q : Fin 3 → ℤ) := (Λ.supercell l hl).kin 0 q *
    Real.exp (-β * (Λ.supercell l hl).kin 0 q / 4) * (m0 * Wj j / (Λ.supercell l hl).vol)
  have hH (j : ℕ) (q : Fin 3 → ℤ) : 0 ≤ H j q := by
    have := kin_nonneg (Λ.supercell l hl) 0 q
    have := hW j
    dsimp only [H]; positivity
  have mode (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : D.heatMode j e ≤ c * H j e.2 := by
    unfold ShellAnchorData.heatMode
    split_ifs with hk
    · refine average_le (by positivity) _ fun kk => ?_
      have sf : ∀ᵐ x ∂spaceSpinMeasure (Λ.supercell l hl), χ.val x.1 ≠ 1 →
          cutoffPlaneWave (Λ.supercell l hl) θ.val e.1 e.2 x = 0 := by
        filter_upwards [cutoffPlaneWave_ae (Λ.supercell l hl) θ.val e.1 e.2] with x hx hne
        rw [hx]
        have : θ.val x.1 = 0 := by
          by_contra h
          exact hne ((cutoff_le_profile (Λ.supercell l hl) y ha fit x.1).2 h)
        simp [this]
      have sg : ∀ᵐ x ∂spaceSpinMeasure (Λ.supercell l hl), χ.val x.1 ≠ 1 → D.g j e.1 kk x = 0 := by
        filter_upwards [(D.anchors j e.1 kk).2.2.2.2] with x hx hne
        apply hx
        intro hmem
        exact hne (countProfile_plateau (Λ.supercell l hl) y ha fit x.1 ((D.anchors j e.1 kk).2.2.2.1 hmem))
      have T := B.heat_column_le _ _ (D.anchors j e.1 kk).1 χ.val j sf sg
        (cutoff_mode_mass (Λ.supercell l hl) y ha fit e.1 e.2)
      have key := mul_le_mul_of_nonneg_left T (show 0 ≤ 2 / (Real.exp 1 * β) *
        ((Λ.supercell l hl).kin 0 e.2 * Real.exp (-β * (Λ.supercell l hl).kin 0 e.2 / 4)) by
          have := kin_nonneg (Λ.supercell l hl) 0 e.2; positivity)
      refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
      · ring
      · dsimp only [c, H, Wj, m0]; ring
    · exact mul_nonneg hc (hH j e.2)
  have hnn (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : 0 ≤ D.heatMode j e := by
    unfold ShellAnchorData.heatMode
    split_ifs
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun kk _ => ?_)
      exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two
        (tsum_nonneg fun t => mul_nonneg (hp t) (sq_nonneg _))) (by positivity))
        (kin_nonneg _ _ _)) (Real.exp_pos _).le
    · exact le_rfl
  have per (j : ℕ) := heat l hl (m0 * Wj j) (mul_nonneg hm0 (hW j))
    (fun _ => m0 * Wj j / (Λ.supercell l hl).vol)
    (fun _ => div_nonneg (mul_nonneg hm0 (hW j)) hv.le) (fun _ => le_rfl)
  have sH (j : ℕ) : Summable (H j) := (per j).1
  have bH (j : ℕ) : ∑' q, H j q ≤ Ch * (m0 * Wj j) := (per j).2
  have f2 (j : ℕ) := fin_two_tsum (H j) (hH j) (sH j)
  have sM (j : ℕ) : Summable (D.heatMode j) :=
    Summable.of_nonneg_of_le (hnn j) (mode j) ((f2 j).1.mul_left c)
  refine ⟨sM, ?_⟩
  have each (j : ℕ) : ∑' e, D.heatMode j e ≤ 2 * c * Ch * m0 * Wj j := by
    calc ∑' e, D.heatMode j e ≤ ∑' e : Fin 2 × (Fin 3 → ℤ), c * H j e.2 :=
          Summable.tsum_le_tsum (mode j) (sM j) ((f2 j).1.mul_left c)
      _ = c * (2 * ∑' q, H j q) := by rw [tsum_mul_left, (f2 j).2]
      _ ≤ c * (2 * (Ch * (m0 * Wj j))) := by gcongr; exact bH j
      _ = _ := by ring
  have mass : ∑ j ∈ Finset.range (2*(M.q*l^3)+2), Wj j ≤ 5 := by
    rw [← Summable.tsum_finsetSum fun j _ => sW j]
    calc ∑' t, ∑ j ∈ Finset.range (2*(M.q*l^3)+2),
          p t * ‖physicalShell (Λ.supercell l hl) (M.q*l^3) χ.val j (B.fermionKet t)‖^2 ≤ ∑' t, 5 * p t := by
          refine Summable.tsum_le_tsum (fun t => ?_) (summable_sum fun j _ => sW j)
            ((canonicalGibbs_summable B.levels).mul_left 5)
          rw [← Finset.mul_sum]
          have := shell_norm_sum χ.val (fun x => (χr x).1) (Finset.range (2*(M.q*l^3)+2)) (B.fermionKet t)
          rw [unitψ t, one_pow, mul_one] at this
          nlinarith [hp t]
      _ = 5 := by rw [tsum_mul_left, canonicalGibbs_sum_one, mul_one]
  calc ∑ j ∈ Finset.range (2*(M.q*l^3)+2), ∑' e, D.heatMode j e
      ≤ ∑ j ∈ Finset.range (2*(M.q*l^3)+2), 2 * c * Ch * m0 * Wj j := Finset.sum_le_sum fun j _ => each j
    _ = 2 * c * Ch * m0 * ∑ j ∈ Finset.range (2*(M.q*l^3)+2), Wj j := by rw [Finset.mul_sum]
    _ ≤ 2 * c * Ch * m0 * 5 := mul_le_mul_of_nonneg_left mass (by positivity)
    _ = _ := by ring

/-! ## The anchor kinetic term -/

open ShellAnchorData in
/-- **The anchor kinetic term is paid by the count moment (discharge).** For
every cost functional that dominates the Gibbs-averaged count moment of the
window of radius `a`, the anchor-kinetic residual of every admissible anchor
choice, summed over modes and count shells, is at most `20·max P 0` times the
cost. -/
theorem anchorKineticTerm_of_dom (W : ShellCost Λ M β) (k : ℕ)
    (dom : ∀ a (ha : 0 < a), ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y a) (2*(k+2)+1) (B.ψ t) ≤
          W l hl B y a ha J k) :
    AnchorKineticTerm Λ M β W k := by
  refine ⟨1, one_pos, fun a ha _ P => ⟨0, 20 * max P 0, by positivity, ?_⟩⟩
  filter_upwards [dom a ha, eventually_fit Λ (show 0 < 2*a by positivity)] with l hdom hfit hl B y J D hD
  have fit := hfit hl
  have fit4 : 2*(a/4) < greenInjectivityRadius (Λ.supercell l hl) := by linarith
  have hN : 1 ≤ M.q*l^3 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (by positivity))
  let θ := physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)
  let χ := physicalCountProfile (Λ.supercell l hl) y ha
  let p := canonicalGibbs B.levels
  have hp (t : ℕ) : 0 ≤ p t := (canonicalGibbs_pos _ _).le
  let P' := max P 0
  have hP' : 0 ≤ P' := le_max_right _ _
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  let v (j t : ℕ) := physicalShell (Λ.supercell l hl) (M.q*l^3) χ.val j (B.fermionKet t)
  let I (j t : ℕ) := ∫ q, (∑ i, θ.val (q i).1 ^ 2) * ‖(v j t).val q‖^2 ∂μ
  have hI (j t : ℕ) : 0 ≤ I j t := integral_nonneg fun q =>
    mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
  have modes (j : ℕ) (kk : Fin (8*2^j)) (t : ℕ) := kinetic_modes hN θ.val
    (fun s => probeKinOp (Λ.supercell l hl) (D.g j s kk) (D.hg j s kk)) (D := P' * 4^j)
    (fun s => (hD.1 j s kk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (v j t)
  have sm (j : ℕ) (kk : Fin (8*2^j)) (t : ℕ) : Summable (fun e => ‖D.term 0 j e kk t‖^2) := (modes j kk t).1
  have tb (j : ℕ) (kk : Fin (8*2^j)) (t : ℕ) : ∑' e, ‖D.term 0 j e kk t‖^2 ≤ P' * 4^j * I j t :=
    (modes j kk t).2
  let c (j : ℕ) : ℝ := ((8*2^j : ℕ) : ℝ)⁻¹
  let Y (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) := c j * ∑ kk, ∑ t ∈ Finset.range J, p t * ‖D.term 0 j e kk t‖^2
  have sY (j : ℕ) : Summable (Y j) :=
    (summable_sum fun kk _ => summable_sum fun t _ => (sm j kk t).mul_left (p t)).mul_left (c j)
  have le (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : D.termMode 0 j e ≤ Y j e := by
    unfold termMode
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun kk _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg (hp t) (sq_nonneg _))
  have sT (j : ℕ) : Summable (D.termMode 0 j) :=
    Summable.of_nonneg_of_le (fun e => termMode_nonneg D 0 j e) (le j) (sY j)
  have tY (j : ℕ) : ∑' e, Y j e ≤ ∑ t ∈ Finset.range J, p t * (P' * 4^j * I j t) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum fun kk _ => summable_sum fun t _ => (sm j kk t).mul_left (p t)]
    have inner (kk : Fin (8*2^j)) : ∑' e, ∑ t ∈ Finset.range J, p t * ‖D.term 0 j e kk t‖^2 ≤
        ∑ t ∈ Finset.range J, p t * (P' * 4^j * I j t) := by
      rw [Summable.tsum_finsetSum fun t _ => (sm j kk t).mul_left (p t)]
      exact Finset.sum_le_sum fun t _ => by
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (tb j kk t) (hp t)
    exact average_le (by positivity) _ inner
  let F := Finset.range (2*(M.q*l^3)+2)
  have col (t : ℕ) : ∑ j ∈ F, (4:ℝ)^j * I j t ≤
      20 * WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y a) (2*(k+2)+1) (B.ψ t) := by
    have hint (j : ℕ) : Integrable (fun q => (∑ i, θ.val (q i).1 ^ 2) * ‖(v j t).val q‖^2) μ :=
      tagSum_integrable θ.val _
    have e1 : ∑ j ∈ F, (4:ℝ)^j * I j t =
        ∫ q, ∑ j ∈ F, (4:ℝ)^j * ((∑ i, θ.val (q i).1 ^ 2) * ‖(v j t).val q‖^2) ∂μ := by
      rw [integral_finsetSum _ fun j _ => (hint j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [e1]
    unfold WardPilot.moment
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun j _ => (hint j).const_mul _)
      ((moment_integrable' (measurableSet_radialCoreBall _ y (2*a)) _ _).const_mul 20) ?_
    have hall : ∀ᵐ q ∂μ, ∀ j, ‖(v j t).val q‖^2 =
        shellGate j (∑ i, χ.val (q i).1) ^ 2 * ‖(B.fermionKet t).val q‖^2 :=
      ae_all_iff.mpr fun j => shell_sq_ae χ.val j (B.fermionKet t)
    filter_upwards [hall] with q hq
    simp only [hq]
    set cnt := ∑ i, χ.val (q i).1
    set U := ‖(B.fermionKet t).val q‖^2
    set Pt := WardPilot.patchN (countWindow (Λ.supercell l hl) y a) q
    have hU : 0 ≤ U := sq_nonneg _
    have hc0 : 0 ≤ cnt := Finset.sum_nonneg fun i _ => (countProfile_le_window _ y ha fit _).1.1
    have hθ : ∑ i, θ.val (q i).1 ^ 2 ≤ cnt := Finset.sum_le_sum fun i _ => by
      have r := (countProfile_le_window _ y (div_pos ha four_pos) fit4 (q i).1).1
      have := (cutoff_le_profile _ y ha fit (q i).1).1
      nlinarith [r.1, r.2]
    have hcP : cnt ≤ Pt := by
      simp only [Pt, cnt]
      rw [patchN_eq]
      exact Finset.sum_le_sum fun i _ => (countProfile_le_window _ y ha fit _).2
    have hd := dyadic_gate_sum hc0 F
    have hG : 0 ≤ ∑ j ∈ F, (4:ℝ)^j * shellGate j cnt ^ 2 := Finset.sum_nonneg fun j _ => by positivity
    have pow3 : cnt * (1+cnt)^2 ≤ (1+Pt)^(2*(k+2)+1) := by
      calc cnt * (1+cnt)^2 ≤ (1+cnt)^3 := by nlinarith
        _ ≤ (1+Pt)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ ≤ (1+Pt)^(2*(k+2)+1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc ∑ j ∈ F, (4:ℝ)^j * ((∑ i, θ.val (q i).1 ^ 2) * (shellGate j cnt ^ 2 * U))
        = (∑ i, θ.val (q i).1 ^ 2) * U * ∑ j ∈ F, (4:ℝ)^j * shellGate j cnt ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ cnt * U * (20 * (1+cnt)^2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hθ hU) hd hG (by positivity)
      _ = 20 * (cnt * (1+cnt)^2) * U := by ring
      _ ≤ 20 * (1+Pt)^(2*(k+2)+1) * U := by gcongr
      _ = 20 * ((1+Pt)^(2*(k+2)+1) * U) := by ring
  refine ⟨sT, ?_⟩
  have hMo (t : ℕ) : 0 ≤ WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y a)
      (2*(k+2)+1) (B.ψ t) := moment_nonneg _ _ _
  calc ∑ j ∈ F, ∑' e, D.termMode 0 j e
      ≤ ∑ j ∈ F, ∑ t ∈ Finset.range J, p t * (P' * 4^j * I j t) :=
        Finset.sum_le_sum fun j _ => (Summable.tsum_le_tsum (le j) (sT j) (sY j)).trans (tY j)
    _ = ∑ t ∈ Finset.range J, p t * (P' * ∑ j ∈ F, (4:ℝ)^j * I j t) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ t ∈ Finset.range J, p t * (P' * (20 * WardPilot.moment (Λ.supercell l hl)
          (countWindow (Λ.supercell l hl) y a) (2*(k+2)+1) (B.ψ t))) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (col t) hP') (hp t)
    _ = 20 * P' * ∑ t ∈ Finset.range J, p t * WardPilot.moment (Λ.supercell l hl)
          (countWindow (Λ.supercell l hl) y a) (2*(k+2)+1) (B.ψ t) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ 0 + 20 * P' * W l hl B y a ha J k := by
        rw [zero_add]; exact mul_le_mul_of_nonneg_left (hdom hl B y J) (by positivity)

/-- The narrow cost dominates the count moment of the window. -/
theorem narrowCost_dom (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y a) (2*(k+2)+1) (B.ψ t) ≤
          narrowCost l hl B y a ha J k := by
  filter_upwards [eventually_fit Λ (show 0 < 2*a by positivity)] with l hfit hl B y J
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (canonicalGibbs_pos _ _).le
  have r (x : Cell) := (countProfile_le_window (Λ.supercell l hl) y ha (hfit hl) x).1.1
  linarith [weightedKinetic_nonneg (B.ψ t) _ _ r r k]

/-- The wide cost dominates the count moment of the window. -/
theorem wideCost_dom (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y a) (2*(k+2)+1) (B.ψ t) ≤
          wideCost l hl B y a ha J k := by
  filter_upwards [narrowCost_dom k a ha, eventually_fit Λ (show 0 < 2*(2*a) by positivity)]
    with l hn hfit hl B y J
  exact (hn hl B y J).trans (windowCost_le_wide B y ha (hfit hl) J k)

theorem anchorKineticTerm_wide (k : ℕ) : AnchorKineticTerm Λ M β wideCost k :=
  anchorKineticTerm_of_dom _ k fun a ha => wideCost_dom k a ha

end ThermalCrystals.PhysicalBoundary

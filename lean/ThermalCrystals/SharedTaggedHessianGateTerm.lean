import ThermalCrystals.SharedTaggedHessianWideTransfer

/-! # The gate error shell-anchor term

The gate error of the count shell `j` is the kinetic commutator
`ΔGⱼ - GⱼΔ = correction(Gⱼ)`, with first derivative `Gⱼ'(c)·∇χ(xᵢ)` and
diagonal second derivative `Gⱼ''(c)|∇χ(xᵢ)|² + Gⱼ'(c)Δχ(xᵢ)` at the count
`c = Σᵢ χ(xᵢ)`. Summed over modes, the gate residual is the tagged cutoff
mass `∫ Σᵢ θ(xᵢ)² |correction|²` (`localized_replacement_sum`).

Pointwise, Cauchy–Schwarz over the active tags (`count_gate_cost`) gives
`n_W · Σ_{xᵢ ∈ W} |∇ᵢu|²` and `n_W² |u|²`, with `W` the support window of `χ`
and `n_W` its tag count; the cutoff mass `Σθ²` is at most the count, which
cancels the `2^{-j}` of the gate derivatives on the padded shells.

**Obstruction for the narrow cost.** The factor `n_W` counts every tag in
the support window of radius `2a`, also those where `χ` is small. It is not
dominated by the count weight `(1+Σχ)^(k+2)` of the narrow cost, and the
cross terms `Σᵢ ∇χ(xᵢ)·∇ᵢu` can be coherent: for a column that moves `n` tags
of the annulus `a < |x-y| < 2a` together, `|Σᵢ∇χ(xᵢ)·∇ᵢu|²` is of order
`n · Σᵢ χ(xᵢ)|∇ᵢu|²` while `Σχ` stays of order one. So no bound of the gate
term by `windowCost` (count profile of radius `a`) follows from these
estimates. With the profile of radius `2a`, which is one on the whole
support window, `n_W ≤ Σ χ₂ₐ` and `1_W(xᵢ) ≤ χ₂ₐ(xᵢ)`, so the gate term is
paid by `wideCost`. `taggedShellTransfer_of_wideTerms` shows that the wide
cost still gives the unchanged `TaggedShellTransfer`. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Classical
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

/-! ## Pointwise gate cost -/

theorem indicator_sum_filter {n : ℕ} (W : Set Cell) (q : SectorConfig n) (f : Fin n × Fin 3 → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin 3 => (q p.1).1 ∈ W), f p =
      ∑ i, ∑ a, W.indicator 1 (q i).1 * f (i, a) := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (q i).1 ∈ W
  · simp [h]
  · simp [h]

theorem indicator_sum_three {n : ℕ} (W : Set Cell) (q : SectorConfig n) (c : ℝ) :
    ∑ i, ∑ _a : Fin 3, W.indicator 1 (q i).1 * c = 3 * c * ∑ i, W.indicator (1 : Cell → ℝ) (q i).1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- The pointwise gate cost on the support window `W` of the profile. -/
theorem gate_point {n : ℕ} (W : Set Cell) (q : SectorConfig n) (d dd : Fin n → Fin 3 → ℝ) {B : ℝ}
    (hd : ∀ i a, |d i a| ≤ B ∧ |dd i a| ≤ B) (out : ∀ i a, (q i).1 ∉ W → d i a = 0 ∧ dd i a = 0)
    (s s₂ : ℝ) (uq : ℂ) (w : Fin n → Fin 3 → ℂ) :
    ‖(-(1/2:ℂ)) * ∑ i, ∑ a, ((((s₂ * d i a * d i a + s * dd i a : ℝ)) : ℂ) * uq +
        2 * ((s * d i a : ℝ) : ℂ) * w i a)‖^2 ≤
      (1/2) * (3 * (∑ i, W.indicator 1 (q i).1) * (|s₂| * B^2 + |s| * B))^2 * ‖uq‖^2 +
      2 * s^2 * (3 * B^2 * ∑ i, W.indicator 1 (q i).1) *
        (∑ i, ∑ a, W.indicator 1 (q i).1 * ‖w i a‖^2) := by
  classical
  have h := count_gate_cost (Finset.univ.filter fun p : Fin n × Fin 3 => (q p.1).1 ∈ W)
    (fun p => d p.1 p.2) (fun p => dd p.1 p.2) s s₂ uq (fun p => w p.1 p.2)
    (fun p hp => (out p.1 p.2 (by simpa using hp)).1)
  dsimp only at h
  have eL : (∑ i, ∑ a, ((((s₂ * d i a * d i a + s * dd i a : ℝ)) : ℂ) * uq +
        2 * ((s * d i a : ℝ) : ℂ) * w i a)) =
      ∑ p : Fin n × Fin 3, ((((s₂ * d p.1 p.2 * d p.1 p.2 + s * dd p.1 p.2 : ℝ)) : ℂ) * uq +
        2 * (s:ℂ) * (d p.1 p.2 : ℂ) * w p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    push_cast; ring
  rw [eL]
  refine h.trans ?_
  have ind0 (i : Fin n) : 0 ≤ W.indicator (1 : Cell → ℝ) (q i).1 :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have scal : |∑ p : Fin n × Fin 3, (s₂ * d p.1 p.2 * d p.1 p.2 + s * dd p.1 p.2)| ≤
      3 * (∑ i, W.indicator 1 (q i).1) * (|s₂| * B^2 + |s| * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_prod_type]
    calc ∑ i, ∑ a, |s₂ * d (i, a).1 (i, a).2 * d (i, a).1 (i, a).2 + s * dd (i, a).1 (i, a).2|
        ≤ ∑ i, ∑ _a : Fin 3, W.indicator 1 (q i).1 * (|s₂| * B^2 + |s| * B) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
          by_cases hw : (q i).1 ∈ W
          · rw [Set.indicator_of_mem hw, Pi.one_apply, one_mul]
            have h1 := (hd i a).1
            have h2 := (hd i a).2
            calc |s₂ * d i a * d i a + s * dd i a| ≤ |s₂| * |d i a|^2 + |s| * |dd i a| := by
                  refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul, abs_mul]; ring
              _ ≤ |s₂| * B^2 + |s| * B := by gcongr
          · obtain ⟨z1, z2⟩ := out i a hw
            rw [z1, z2, Set.indicator_of_notMem hw]; simp
      _ = _ := by rw [indicator_sum_three]; ring
  have scal2 : (∑ p : Fin n × Fin 3, (s₂ * d p.1 p.2 * d p.1 p.2 + s * dd p.1 p.2))^2 ≤
      (3 * (∑ i, W.indicator 1 (q i).1) * (|s₂| * B^2 + |s| * B))^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) scal 2
  have dsum : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin 3 => (q p.1).1 ∈ W), d p.1 p.2 ^ 2 ≤
      3 * B^2 * ∑ i, W.indicator 1 (q i).1 := by
    rw [indicator_sum_filter W q (fun p => d p.1 p.2 ^ 2)]
    calc ∑ i, ∑ a, W.indicator 1 (q i).1 * d (i, a).1 (i, a).2 ^ 2
        ≤ ∑ i, ∑ _a : Fin 3, W.indicator 1 (q i).1 * B^2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left ?_ (ind0 i)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i a).1 2
      _ = _ := indicator_sum_three W q _
  rw [indicator_sum_filter W q (fun p => ‖w p.1 p.2‖^2)]
  have hw0 : 0 ≤ ∑ i, ∑ a, W.indicator 1 (q i).1 * ‖w (i, a).1 (i, a).2‖^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => mul_nonneg (ind0 i) (sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scal2 (by norm_num)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dsum (by positivity)) hw0)

/-- On the padded shell the cutoff mass `T ≤ count` cancels the dyadic
factor of a gate derivative. -/
theorem gate_prefactor {Bg T m s K : ℝ} {j : ℕ} (hT : T ≤ m)
    (hK : (2:ℝ)^j ≤ K) (hs : |s| ≤ (if padded j m then Bg / K else 0)) :
    T * s^2 ≤ 4 * Bg^2 * (if padded j m then 1 else 0) := by
  have hj : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hK0 : 0 < K := by linarith
  split_ifs at hs ⊢ with hp
  · have h2 : 1 + m ≤ 4 * 2^j := hp.2
    have hs2 : s^2 ≤ (Bg/K)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    calc T * s^2 ≤ (4*K) * (Bg/K)^2 := mul_le_mul (by linarith) hs2 (sq_nonneg _) (by positivity)
      _ = 4 * Bg^2 / K := by field_simp
      _ ≤ 4 * Bg^2 * 1 := by rw [mul_one]; exact div_le_self (by positivity) (by linarith)
  · have : s = 0 := abs_nonpos_iff.mp hs
    simp [this]

/-! ## Gate cost of one column, summed over the count shells -/

section Column
variable {S : Lattice} {n : ℕ}

theorem gate_jet_d (χ : WardPilot.Profile S) (j : ℕ) (i : Fin n) (a : Fin 3) (q : SectorConfig n) :
    (scalarJet (profileCountJet (N := n) χ) (shellGate_smooth j)).d i a q =
      deriv (shellGate j) (∑ m, χ.val (q m).1) * χ.d a (q i).1 := by
  rw [← profileCount_value]; rfl

theorem gate_jet_dd (χ : WardPilot.Profile S) (j : ℕ) (i : Fin n) (a : Fin 3) (q : SectorConfig n) :
    (scalarJet (profileCountJet (N := n) χ) (shellGate_smooth j)).dd i a q =
      deriv (deriv (shellGate j)) (∑ m, χ.val (q m).1) * χ.d a (q i).1 * χ.d a (q i).1 +
        deriv (shellGate j) (∑ m, χ.val (q m).1) * χ.dd a (q i).1 := by
  rw [← profileCount_value]; rfl

/-- **Gate cost of one column.** The tagged cutoff mass of the gate
commutators of all count shells is paid by the count moment of any window
`V ⊇ W` and the kinetic energy weighted by any profile `η` that is one on
the support window `W` of the count profile. -/
theorem gate_column_shells (χ θ : WardPilot.Profile S) (W : Set Cell)
    {B : ℝ} (hB : 0 ≤ B) (hd : ∀ a x, |χ.d a x| ≤ B ∧ |χ.dd a x| ≤ B)
    (out : ∀ a x, x ∉ W → χ.d a x = 0 ∧ χ.dd a x = 0)
    (hχ : ∀ x, 0 ≤ χ.val x) (θχ : ∀ x, θ.val x ^ 2 ≤ χ.val x)
    {Bg : ℝ} (hBg : 0 ≤ Bg)
    (gder : ∀ j m, |deriv (shellGate j) m| ≤ (if padded j m then Bg / 2^j else 0) ∧
      |deriv (deriv (shellGate j)) m| ≤ (if padded j m then Bg / (2^j)^2 else 0))
    (η : C(Cell,ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hηW : ∀ x ∈ W, η x = 1)
    (V : Set Cell) (hV : MeasurableSet V) (WV : W ⊆ V) (k : ℕ)
    (u : SpaceSpinL2 S n) (F : Finset ℕ) :
    ∑ j ∈ F, ∫ q, (∑ i, θ.val (q i).1 ^ 2) *
        ‖correction S (scalarJet (profileCountJet (N := n) χ) (shellGate_smooth j)) u q‖^2
        ∂fermionConfigMeasure S n ≤
      180 * Bg^2 * (B^4 + B^2) * WardPilot.moment S V (2*(k+2)+1) u +
        120 * B^2 * Bg^2 * WardPilot.weightedKinetic S η η k u := by
  let μ := fermionConfigMeasure S n
  let corr (j : ℕ) := correction S (scalarJet (profileCountJet (N := n) χ) (shellGate_smooth j)) u
  have hall : ∀ᵐ q ∂μ, ∀ j, corr j q = (-(1/2:ℂ)) * ∑ i, ∑ a,
      (((scalarJet (profileCountJet (N := n) χ) (shellGate_smooth j)).dd i a q : ℂ) * u q +
        2 * ((scalarJet (profileCountJet (N := n) χ) (shellGate_smooth j)).d i a q : ℂ) *
          WardPilot.first S u i a q) :=
    ae_all_iff.mpr fun j => correction_ae S _ u
  let K1 := 180 * Bg^2 * (B^4 + B^2)
  let K2 := 120 * B^2 * Bg^2
  let R (q : SectorConfig n) := K1 * ((1 + WardPilot.patchN V q)^(2*(k+2)+1) * ‖u q‖^2) +
    K2 * ∑ i, ∑ a, WardPilot.weight η η k i q * ‖WardPilot.first S u i a q‖^2
  have point : ∀ᵐ q ∂μ, ∑ j ∈ F, (∑ i, θ.val (q i).1 ^ 2) * ‖corr j q‖^2 ≤ R q := by
    filter_upwards [hall] with q hq
    set c := ∑ m, χ.val (q m).1
    set T := ∑ i, θ.val (q i).1 ^ 2
    set nW := ∑ i, W.indicator (1 : Cell → ℝ) (q i).1
    set Y := ∑ i, ∑ a, W.indicator (1 : Cell → ℝ) (q i).1 * ‖WardPilot.first S u i a q‖^2
    have hc : 0 ≤ c := Finset.sum_nonneg fun m _ => hχ _
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hTc : T ≤ c := Finset.sum_le_sum fun i _ => θχ _
    have hn : 0 ≤ nW := Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hY : 0 ≤ Y := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
    let σ (j : ℕ) : ℝ := if padded j c then 1 else 0
    have each (j : ℕ) : T * ‖corr j q‖^2 ≤
        σ j * (36 * Bg^2 * (B^4 + B^2) * (nW^2 * ‖u q‖^2) + 24 * B^2 * Bg^2 * (nW * Y)) := by
      set s := deriv (shellGate j) c
      set s₂ := deriv (deriv (shellGate j)) c
      have gp := gate_point W q (fun i a => χ.d a (q i).1) (fun i a => χ.dd a (q i).1)
        (fun i a => hd a (q i).1) (fun i a h => out a (q i).1 h) s s₂ (u q)
        (fun i a => WardPilot.first S u i a q)
      have e : corr j q = (-(1/2:ℂ)) * ∑ i, ∑ a, ((((s₂ * χ.d a (q i).1 * χ.d a (q i).1 +
          s * χ.dd a (q i).1 : ℝ)) : ℂ) * u q + 2 * ((s * χ.d a (q i).1 : ℝ) : ℂ) * WardPilot.first S u i a q) := by
        rw [hq j]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        rw [gate_jet_d, gate_jet_dd]
      rw [e]
      have P1 := gate_prefactor hTc le_rfl (gder j c).1
      have P2 := gate_prefactor hTc (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by norm_num)) (gder j c).2
      change T * s^2 ≤ 4 * Bg^2 * σ j at P1
      change T * s₂^2 ≤ 4 * Bg^2 * σ j at P2
      have hsq : (|s₂| * B^2 + |s| * B)^2 ≤ 2 * (s₂^2 * B^4 + s^2 * B^2) := by
        calc (|s₂| * B^2 + |s| * B)^2 ≤ 2 * ((|s₂| * B^2)^2 + (|s| * B)^2) := by
              nlinarith [sq_nonneg (|s₂| * B^2 - |s| * B)]
          _ = 2 * (s₂^2 * B^4 + s^2 * B^2) := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
      have gp' := mul_le_mul_of_nonneg_left gp hT0
      have hU : 0 ≤ ‖u q‖^2 := sq_nonneg _
      have hσ : 0 ≤ σ j := by dsimp only [σ]; split_ifs <;> norm_num
      calc T * ‖_‖^2 ≤ T * ((1/2) * (3 * nW * (|s₂| * B^2 + |s| * B))^2 * ‖u q‖^2 +
            2 * s^2 * (3 * B^2 * nW) * Y) := gp'
        _ = (9/2) * (T * (|s₂| * B^2 + |s| * B)^2) * (nW^2 * ‖u q‖^2) + 6 * B^2 * (T * s^2) * (nW * Y) := by
            ring
        _ ≤ (9/2) * (T * (2 * (s₂^2 * B^4 + s^2 * B^2))) * (nW^2 * ‖u q‖^2) +
            6 * B^2 * (4 * Bg^2 * σ j) * (nW * Y) := by gcongr
        _ = 9 * (B^4 * (T * s₂^2) + B^2 * (T * s^2)) * (nW^2 * ‖u q‖^2) +
            6 * B^2 * (4 * Bg^2 * σ j) * (nW * Y) := by ring
        _ ≤ 9 * (B^4 * (4 * Bg^2 * σ j) + B^2 * (4 * Bg^2 * σ j)) * (nW^2 * ‖u q‖^2) +
            6 * B^2 * (4 * Bg^2 * σ j) * (nW * Y) := by gcongr
        _ = _ := by ring
    have hσsum : ∑ j ∈ F, σ j ≤ 5 := padded_sum_le hc F
    have Z : 0 ≤ 36 * Bg^2 * (B^4 + B^2) * (nW^2 * ‖u q‖^2) + 24 * B^2 * Bg^2 * (nW * Y) := by positivity
    have sum1 : ∑ j ∈ F, T * ‖corr j q‖^2 ≤
        5 * (36 * Bg^2 * (B^4 + B^2) * (nW^2 * ‖u q‖^2) + 24 * B^2 * Bg^2 * (nW * Y)) := by
      refine (Finset.sum_le_sum fun j _ => each j).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hσsum Z
    -- the window count and the weight
    set P := WardPilot.patchN V q
    have hnP : nW ≤ P := by
      simp only [nW, P]; rw [patchN_eq]
      exact Finset.sum_le_sum fun i _ => Set.indicator_le_indicator_of_subset WV (fun _ => zero_le_one) _
    have hX : nW^2 ≤ (1 + P)^(2*(k+2)+1) :=
      calc nW^2 ≤ (1+P)^2 := pow_le_pow_left₀ hn (by linarith) 2
        _ ≤ (1+P)^(2*(k+2)+1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hnη : nW ≤ ∑ m, η (q m).1 := Finset.sum_le_sum fun m _ => by
      by_cases h : (q m).1 ∈ W
      · rw [Set.indicator_of_mem h, hηW _ h]; rfl
      · rw [Set.indicator_of_notMem h]; exact hη0 _
    have hYw : nW * Y ≤ ∑ i, ∑ a, WardPilot.weight η η k i q * ‖WardPilot.first S u i a q‖^2 := by
      simp only [Y, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [weight_eq]
      by_cases h : (q i).1 ∈ W
      · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one, hηW _ h, one_mul]
        have hs : 0 ≤ ∑ m, η (q m).1 := Finset.sum_nonneg fun m _ => hη0 _
        calc nW ≤ 1 + ∑ m, η (q m).1 := by linarith
          _ ≤ (1 + ∑ m, η (q m).1)^(k+2) := le_self_pow₀ (by linarith) (by omega)
      · rw [Set.indicator_of_notMem h, mul_zero]
        have hs : 0 ≤ ∑ m, η (q m).1 := Finset.sum_nonneg fun m _ => hη0 _
        exact mul_nonneg (hη0 _) (pow_nonneg (by linarith) _)
    calc ∑ j ∈ F, T * ‖corr j q‖^2 ≤ _ := sum1
      _ = K1 * (nW^2 * ‖u q‖^2) + K2 * (nW * Y) := by ring
      _ ≤ K1 * ((1 + P)^(2*(k+2)+1) * ‖u q‖^2) +
          K2 * ∑ i, ∑ a, WardPilot.weight η η k i q * ‖WardPilot.first S u i a q‖^2 := by
          gcongr
  have iL (j : ℕ) : Integrable (fun q => (∑ i, θ.val (q i).1 ^ 2) * ‖corr j q‖^2) μ :=
    tagSum_integrable θ.val _
  have iW : Integrable (fun q => ∑ i, ∑ a, WardPilot.weight η η k i q * ‖WardPilot.first S u i a q‖^2) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => weight_integrable η η k i _
  have iR : Integrable R μ :=
    ((moment_integrable' hV _ u).const_mul K1).add (iW.const_mul K2)
  rw [← integral_finsetSum _ fun j _ => iL j]
  refine (integral_mono_ae (integrable_finsetSum _ fun j _ => iL j) iR point).trans (le_of_eq ?_)
  rw [integral_add ((moment_integrable' hV _ u).const_mul K1) (iW.const_mul K2), integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => weight_integrable η η k i _]
  unfold WardPilot.moment WardPilot.weightedKinetic
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun a _ => weight_integrable η η k i _]
  exact Finset.sum_congr rfl fun a _ => (pair_self _ _).symm

end Column

theorem gate_error_val {S : Lattice} {n : ℕ} (χ : WardPilot.Profile S) (j : ℕ) (u : FermionSpace S n)
    (hu : sectorMemH2 S u.val) :
    (fermionKin S (physicalShell S n χ.val j u)
        (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) u hu).choose -
      physicalShell S n χ.val j (fermionKin S u hu)).val =
    correction S (scalarJet (profileCountJet (N := n) χ) (shellGate_smooth j)) u.val := by
  have h := (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) u hu).choose_spec
  rw [Submodule.coe_sub, sub_eq_iff_eq_add']
  exact h

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

open ShellAnchorData in
/-- **The gate error term is paid by the wide cost (discharge).** For every
anchor choice, the anchor-averaged gate commutator residual, summed over
modes and count shells, is at most a constant times `wideCost`. -/
theorem gateErrorTerm_wide (k : ℕ) : GateErrorTerm Λ M β wideCost k := by
  obtain ⟨Bg, hBg, gder⟩ := shellGate_derivatives
  refine ⟨1, one_pos, fun a ha _ => ?_⟩
  obtain ⟨Bχ, hBχ, bnd⟩ := ballCount_derivative_bound ha
  have hBχ0 : 0 ≤ Bχ := by linarith
  let K1 := 180 * Bg^2 * (Bχ^4 + Bχ^2)
  let K2 := 120 * Bχ^2 * Bg^2
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨0, max K1 K2, le_max_of_le_left hK1, ?_⟩
  filter_upwards [eventually_fit Λ (show 0 < 2*(2*a) by positivity)] with l hfit hl B y J D
  have fitW := hfit hl
  have fit : 2*a < greenInjectivityRadius (Λ.supercell l hl) := by linarith
  have fit4 : 2*(a/4) < greenInjectivityRadius (Λ.supercell l hl) := by linarith
  have hN : 1 ≤ M.q*l^3 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (by positivity))
  let θ := physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)
  let χ := physicalCountProfile (Λ.supercell l hl) y ha
  let χ₂ := physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)
  let p := canonicalGibbs B.levels
  have hp (t : ℕ) : 0 ≤ p t := (canonicalGibbs_pos _ _).le
  let Pr := windowProfiles (Λ.supercell l hl) y ha hBχ (bnd y) fit
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  let gate (j t : ℕ) : FermionSpace (Λ.supercell l hl) (M.q*l^3) :=
    fermionKin (Λ.supercell l hl) (physicalShell (Λ.supercell l hl) (M.q*l^3) χ.val j (B.fermionKet t))
        (countMultiplier_graph (Λ.supercell l hl) χ (shellGate j) (shellGate_smooth j) (B.fermionKet t)
          (B.graph t)).choose -
      physicalShell (Λ.supercell l hl) (M.q*l^3) χ.val j (fermionKin (Λ.supercell l hl) (B.fermionKet t) (B.graph t))
  let I (j t : ℕ) := ∫ q, (∑ i, θ.val (q i).1 ^ 2) * ‖(gate j t).val q‖^2 ∂μ
  have modes (j : ℕ) (kk : Fin (8*2^j)) (t : ℕ) := kinetic_modes hN θ.val
    (fun s => D.g j s kk) (D := 1) (fun s => by rw [(D.anchors j s kk).1]; norm_num) (gate j t)
  have sm (j : ℕ) (kk : Fin (8*2^j)) (t : ℕ) : Summable (fun e => ‖D.term 2 j e kk t‖^2) := (modes j kk t).1
  have tb (j : ℕ) (kk : Fin (8*2^j)) (t : ℕ) : ∑' e, ‖D.term 2 j e kk t‖^2 ≤ 1 * I j t :=
    (modes j kk t).2
  let c (j : ℕ) : ℝ := ((8*2^j : ℕ) : ℝ)⁻¹
  let Y (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) := c j * ∑ kk, ∑ t ∈ Finset.range J, p t * ‖D.term 2 j e kk t‖^2
  have sY (j : ℕ) : Summable (Y j) :=
    (summable_sum fun kk _ => summable_sum fun t _ => (sm j kk t).mul_left (p t)).mul_left (c j)
  have le (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : D.termMode 2 j e ≤ Y j e := by
    unfold termMode
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun kk _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg (hp t) (sq_nonneg _))
  have sT (j : ℕ) : Summable (D.termMode 2 j) :=
    Summable.of_nonneg_of_le (fun e => termMode_nonneg D 2 j e) (le j) (sY j)
  have tY (j : ℕ) : ∑' e, Y j e ≤ ∑ t ∈ Finset.range J, p t * (1 * I j t) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum fun kk _ => summable_sum fun t _ => (sm j kk t).mul_left (p t)]
    have inner (kk : Fin (8*2^j)) : ∑' e, ∑ t ∈ Finset.range J, p t * ‖D.term 2 j e kk t‖^2 ≤
        ∑ t ∈ Finset.range J, p t * (1 * I j t) := by
      rw [Summable.tsum_finsetSum fun t _ => (sm j kk t).mul_left (p t)]
      exact Finset.sum_le_sum fun t _ => by
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (tb j kk t) (hp t)
    exact average_le (by positivity) _ inner
  let F := Finset.range (2*(M.q*l^3)+2)
  have col (t : ℕ) : ∑ j ∈ F, I j t ≤
      K1 * WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a)) (2*(k+2)+1) (B.ψ t) +
        K2 * WardPilot.weightedKinetic (Λ.supercell l hl) χ₂.val χ₂.val k (B.ψ t) := by
    have e (j : ℕ) : I j t = ∫ q, (∑ i, θ.val (q i).1 ^ 2) *
        ‖correction (Λ.supercell l hl) (scalarJet (profileCountJet (N := M.q*l^3) χ) (shellGate_smooth j))
          (B.ψ t) q‖^2 ∂μ := by
      simp only [I, gate]
      rw [gate_error_val χ j (B.fermionKet t) (B.graph t)]
      rfl
    rw [Finset.sum_congr rfl fun j _ => e j]
    exact gate_column_shells χ θ (countWindow (Λ.supercell l hl) y a) hBχ0
      (fun a' x => ⟨(Pr.bound a' x).2.2.1, (Pr.bound a' x).2.2.2⟩)
      (fun a' x hx => (Pr.outside x hx).2.2 a')
      (fun x => (countProfile_le_window _ y ha fit x).1.1)
      (fun x => by
        have r := (countProfile_le_window _ y (div_pos ha four_pos) fit4 x).1
        have := (cutoff_le_profile _ y ha fit x).1
        nlinarith [r.1, r.2])
      hBg (fun j m => gder j m) χ₂.val (fun x => (countProfile_le_window _ y _ fitW x).1.1)
      (wideProfile_plateau _ y ha fitW) (countWindow (Λ.supercell l hl) y (2*a))
      (measurableSet_radialCoreBall _ y (2*(2*a))) (countWindow_mono _ y (by linarith)) k (B.ψ t) F
  refine ⟨sT, ?_⟩
  have hMo (t : ℕ) : 0 ≤ WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a))
      (2*(k+2)+1) (B.ψ t) := moment_nonneg _ _ _
  have hWK (t : ℕ) : 0 ≤ WardPilot.weightedKinetic (Λ.supercell l hl) χ₂.val χ₂.val k (B.ψ t) :=
    weightedKinetic_nonneg _ _ _ (fun x => (countProfile_le_window _ y _ fitW x).1.1)
      (fun x => (countProfile_le_window _ y _ fitW x).1.1) k
  calc ∑ j ∈ F, ∑' e, D.termMode 2 j e
      ≤ ∑ j ∈ F, ∑ t ∈ Finset.range J, p t * (1 * I j t) :=
        Finset.sum_le_sum fun j _ => (Summable.tsum_le_tsum (le j) (sT j) (sY j)).trans (tY j)
    _ = ∑ t ∈ Finset.range J, p t * ∑ j ∈ F, I j t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ t ∈ Finset.range J, p t * (max K1 K2 *
          (WardPilot.weightedKinetic (Λ.supercell l hl) χ₂.val χ₂.val k (B.ψ t) +
            WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a)) (2*(k+2)+1) (B.ψ t))) := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ((col t).trans ?_) (hp t)
        have h1 := mul_le_mul_of_nonneg_right (le_max_left K1 K2) (hMo t)
        have h2 := mul_le_mul_of_nonneg_right (le_max_right K1 K2) (hWK t)
        linarith
    _ = 0 + max K1 K2 * wideCost l hl B y a ha J k := by
        rw [zero_add]
        change _ = max K1 K2 * ShellAnchorData.wideCost B y ha J k
        unfold ShellAnchorData.wideCost
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring

/-- **`TaggedShellTransfer` from the Coulomb column term alone** (wide cost):
the anchor kinetic, gate error and reverse heat terms are discharged, and
`TaggedShellTransfer` is unchanged. -/
theorem taggedShellTransfer_of_coulombTerm {k : ℕ} (h3 : CoulombColumnTerm Λ M β wideCost k) :
    TaggedShellTransfer Λ M β :=
  taggedShellTransfer_of_wide_gate_coulomb (gateErrorTerm_wide k) h3

end ThermalCrystals.PhysicalBoundary

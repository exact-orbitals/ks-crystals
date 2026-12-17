import ThermalCrystals.GibbsFarField
import ThermalCrystals.PhysicalSpectatorRelocationSplit
import ThermalCrystals.GibbsShortRangeLocalization
import ThermalCrystals.PhysicalCanonicalFieldOfWeyl
import ThermalCrystals.NewtonShellLaw
import ThermalCrystals.SharedWardShortPairAssembly

/-! # The collar far-field cost

`CollarFarFieldCost` (piece 2 of the collar relocation cost) is proved from
the shared far-field oscillation bound `doubleSmear_oscillation_sq`, the
unweighted uniform collar field energy `UniformGibbsCollarEnergy` and the
collar damping.

Away from the pole, the bare Green function is the doubly smeared kernel
`K_η` minus a constant (`green_far_ae`), so the remote potential differs from
the full doubly smeared potential `Ψ` of the configuration only by the
sources in the near window. Those are finitely many nuclei (a uniformly
bounded charge) and the electrons in the window, whose count the damping
absorbs. The oscillation of `Ψ` is bounded by the local field energy.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator AdjointCoulomb

private abbrev Tag := Cell × Fin 2

/-! ## The full doubly smeared potential in every particle sector -/

/-- The doubly smeared potential `Σ Z K(θ - R) - Σ_j K(θ - x_j)` of a
configuration with any number of electrons. -/
def farFullPot {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (K : Cell → ℝ) {N : ℕ}
    (q : SectorConfig N) (θ : Cell) : ℝ :=
  relocAllNuclear M l hl K θ - ∑ j, K (θ - (q j).1)

theorem farFullPot_perm {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (K : Cell → ℝ) {N N' : ℕ}
    (q : SectorConfig N) (σ : Fin N' ≃ Fin N) (θ : Cell) :
    farFullPot M l hl K (q ∘ σ) θ = farFullPot M l hl K q θ := by
  unfold farFullPot
  congr 1
  exact Equiv.sum_comp σ (fun j => K (θ - (q j).1))

theorem doubleSmearPotential_chargeList {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (G : Cell → ℝ) (η : NeutralSmear) (q : SectorConfig (M.q*l^3)) (θ : Cell) :
    doubleSmearPotential (Λ.supercell l hl) G η (chargeList M hl q) θ =
      farFullPot M l hl (symmetricSmearPair (Λ.supercell l hl) G η) q θ := by
  classical
  let _ := M.fintypeSite
  simp [doubleSmearPotential, chargeList, farFullPot, relocAllNuclear, relocNucleus, List.map_ofFn,
    List.sum_ofFn, Finset.sum_map_toList, Fintype.sum_prod_type, Function.comp_def]
  ring

/-- Total nuclear charge in a window. -/
def nearNuclearCharge {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (U : Set Cell) : ℝ := by
  letI := M.fintypeSite
  exact ∑ j : Fin 3 → Fin l, ∑ a : M.Site, U.indicator (fun _ => M.charge a) (relocNucleus M l hl j a)

theorem nearNuclearCharge_nonneg {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (U : Set Cell) :
    0 ≤ nearNuclearCharge M l hl U := by
  let _ := M.fintypeSite
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
    Set.indicator_nonneg (fun _ _ => (M.charge_pos a).le) _

/-! ## The far piece against the full potential -/

/-- **Pointwise far-piece bound.** Where the bare Green function equals
`K - m` on all remote differences, the far piece differs from the
oscillation of the full doubly smeared potential by at most `L` per near
source (nuclear charge, spectators in the window and the moved electron). -/
theorem farPiece_abs_le {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {n : ℕ}
    (G K : Cell → ℝ) (heven : ∀ d, K (-d) = K d) (m : ℝ) (U : Set Cell) (x₀ : Tag)
    (p : SectorConfig (n+1)) {L : ℝ}
    (he : ∀ k : Fin n, (p k.succ).1 ∉ U →
      G ((p k.succ).1 - x₀.1) = K ((p k.succ).1 - x₀.1) - m ∧
        G ((p k.succ).1 - (p 0).1) = K ((p k.succ).1 - (p 0).1) - m)
    (hn : ∀ j a, relocNucleus M l hl j a ∉ U →
      G (x₀.1 - relocNucleus M l hl j a) = K (x₀.1 - relocNucleus M l hl j a) - m ∧
        G ((p 0).1 - relocNucleus M l hl j a) = K ((p 0).1 - relocNucleus M l hl j a) - m)
    (hL : ∀ θ ∈ U, |K (x₀.1 - θ) - K ((p 0).1 - θ)| ≤ L)
    (hL₀ : |K (x₀.1 - (p 0).1) - K 0| ≤ L) :
    |relocFarPiece G (relocWindowNuclear M l hl G Uᶜ) U n x₀ (p 0) (p ∘ Fin.succ)| ≤
      |farFullPot M l hl K p x₀.1 - farFullPot M l hl K p (p 0).1| +
        L * (nearNuclearCharge M l hl U + tagCount U (p ∘ Fin.succ) + 1) := by
  classical
  let _ := M.fintypeSite
  set t := (p 0).1 with ht
  let f : Cell → ℝ := fun θ => K (x₀.1 - θ) - K (t - θ)
  let g : (Fin 3 → Fin l) → M.Site → Cell → ℝ := fun j a z => M.charge a * (K (x₀.1 - z) - K (t - z))
  have hpair : relocWindowPair G Uᶜ x₀ (p 0) (p ∘ Fin.succ) = ∑ k : Fin n, Uᶜ.indicator f (p k.succ).1 := by
    unfold relocWindowPair
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (p k.succ).1 ∈ U
    · simp [Function.comp_apply, hk]
    · obtain ⟨h1, h2⟩ := he k hk
      simp only [Function.comp_apply, Set.indicator_of_mem (show (p k.succ).1 ∈ Uᶜ from hk), f]
      rw [h1, h2, ← heven (x₀.1 - _), ← heven (t - _), neg_sub, neg_sub]
      ring
  have hnuc : relocWindowNuclear M l hl G Uᶜ x₀.1 - relocWindowNuclear M l hl G Uᶜ t =
      ∑ j : Fin 3 → Fin l, ∑ a : M.Site, Uᶜ.indicator (g j a) (relocNucleus M l hl j a) := by
    unfold relocWindowNuclear
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases hk : relocNucleus M l hl j a ∈ U
    · simp [hk]
    · obtain ⟨h1, h2⟩ := hn j a hk
      simp only [Set.indicator_of_mem (show relocNucleus M l hl j a ∈ Uᶜ from hk), g]
      rw [h1, h2]
      ring
  have hfull : farFullPot M l hl K p x₀.1 - farFullPot M l hl K p t =
      (∑ j : Fin 3 → Fin l, ∑ a : M.Site, (U.indicator (g j a) (relocNucleus M l hl j a) +
          Uᶜ.indicator (g j a) (relocNucleus M l hl j a))) -
        ((K (x₀.1 - t) - K 0) + ∑ k : Fin n, (U.indicator f (p k.succ).1 + Uᶜ.indicator f (p k.succ).1)) := by
    unfold farFullPot relocAllNuclear
    simp only [Set.indicator_self_add_compl_apply, Fin.sum_univ_succ, g, f, mul_sub,
      Finset.sum_sub_distrib, sub_self, ← ht]
    ring
  have hid : relocFarPiece G (relocWindowNuclear M l hl G Uᶜ) U n x₀ (p 0) (p ∘ Fin.succ) =
      -(farFullPot M l hl K p x₀.1 - farFullPot M l hl K p t) +
        (∑ j : Fin 3 → Fin l, ∑ a : M.Site, U.indicator (g j a) (relocNucleus M l hl j a)) -
        (K (x₀.1 - t) - K 0) - ∑ k : Fin n, U.indicator f (p k.succ).1 := by
    unfold relocFarPiece
    rw [hpair, hnuc, hfull]
    simp only [Finset.sum_add_distrib]
    ring
  have bN : |∑ j : Fin 3 → Fin l, ∑ a : M.Site, U.indicator (g j a) (relocNucleus M l hl j a)| ≤
      L * nearNuclearCharge M l hl U := by
    unfold nearNuclearCharge
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    by_cases hk : relocNucleus M l hl j a ∈ U
    · simp only [Set.indicator_of_mem hk, g, abs_mul, abs_of_pos (M.charge_pos a)]
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left (hL _ hk) (M.charge_pos a).le
    · simp [hk]
  have bE : |∑ k : Fin n, U.indicator f (p k.succ).1| ≤ L * tagCount U (p ∘ Fin.succ) := by
    rw [tagCount_eq_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases hk : (p k.succ).1 ∈ U
    · simpa [Function.comp_apply, hk, f] using hL _ hk
    · simp [Function.comp_apply, hk]
  rw [hid]
  calc _ ≤ |farFullPot M l hl K p x₀.1 - farFullPot M l hl K p t| +
        |∑ j : Fin 3 → Fin l, ∑ a : M.Site, U.indicator (g j a) (relocNucleus M l hl j a)| +
        |K (x₀.1 - t) - K 0| + |∑ k : Fin n, U.indicator f (p k.succ).1| := by
        have := abs_sub (-(farFullPot M l hl K p x₀.1 - farFullPot M l hl K p t) +
          (∑ j : Fin 3 → Fin l, ∑ a : M.Site, U.indicator (g j a) (relocNucleus M l hl j a)) -
          (K (x₀.1 - t) - K 0)) (∑ k : Fin n, U.indicator f (p k.succ).1)
        have := abs_sub (-(farFullPot M l hl K p x₀.1 - farFullPot M l hl K p t) +
          (∑ j : Fin 3 → Fin l, ∑ a : M.Site, U.indicator (g j a) (relocNucleus M l hl j a)))
          (K (x₀.1 - t) - K 0)
        have := abs_add_le (-(farFullPot M l hl K p x₀.1 - farFullPot M l hl K p t))
          (∑ j : Fin 3 → Fin l, ∑ a : M.Site, U.indicator (g j a) (relocNucleus M l hl j a))
        rw [abs_neg] at this
        linarith
    _ ≤ _ := by nlinarith [bN, bE, hL₀]

/-! ## Counting and damping -/

theorem tagCount_comp_equiv (U : Set Cell) {N N' : ℕ} (q : SectorConfig N) (σ : Fin N' ≃ Fin N) :
    tagCount U (q ∘ σ) = tagCount U q := by
  have h : (tagCount U (q ∘ σ) : ℝ) = tagCount U q := by
    rw [tagCount_eq_sum, tagCount_eq_sum]
    exact Equiv.sum_comp σ (fun k => U.indicator (fun _ => (1:ℝ)) (q k).1)
  exact_mod_cast h

theorem tagCount_succ (U : Set Cell) {n : ℕ} (p : SectorConfig (n+1)) :
    (tagCount U p : ℝ) = U.indicator (fun _ => (1:ℝ)) (p 0).1 + tagCount U (p ∘ Fin.succ) := by
  rw [tagCount_eq_sum, tagCount_eq_sum, Fin.sum_univ_succ]
  rfl

theorem tagCount_mono' {K U : Set Cell} (h : K ⊆ U) {n : ℕ} (y : SectorConfig n) :
    (tagCount K y : ℝ) ≤ tagCount U y := by
  rw [tagCount_eq_sum, tagCount_eq_sum]
  exact Finset.sum_le_sum fun k _ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

theorem cellWeight_sq_le {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {c : Cell → ℝ} {U : Set Cell}
    (hc0 : ∀ θ, 0 ≤ c θ) (hcU : ∀ θ ∈ U, δ ≤ c θ) {n : ℕ} (y : SectorConfig n) :
    cellWeight ε c y ^ 2 ≤ Real.exp (-(2*ε*δ^4) * tagCount U y) := by
  unfold cellWeight
  rw [← Real.exp_nat_mul, Real.exp_le_exp, tagCount_eq_sum, Finset.mul_sum]
  have hs : ∑ i, δ^4 * U.indicator (fun _ => (1:ℝ)) (y i).1 ≤ ∑ i, c (y i).1 ^ 4 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (y i).1 ∈ U
    · simp only [Set.indicator_of_mem hi, mul_one]
      exact pow_le_pow_left₀ hδ (hcU _ hi) 4
    · simp only [Set.indicator_of_notMem hi, mul_zero]
      exact pow_nonneg (hc0 _) 4
  rw [← Finset.mul_sum] at hs ⊢
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hs hε]

theorem pow_four_exp_bound {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
    x^4 * Real.exp (-(b*x)) ≤ 24 / b^4 := by
  have h := Real.pow_div_factorial_le_exp (b*x) (mul_nonneg hb.le hx) 4
  have e : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [e, mul_pow, div_le_iff₀ (by norm_num)] at h
  have hb4 : 0 < b^4 := by positivity
  rw [le_div_iff₀ hb4, mul_comm _ (b^4), ← mul_assoc, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- **Damped sector bound.** If every far-piece value at a removed electron in
`E` is at most `D₀ + L(Z + n_U + 1)`, the damped piece cost is bounded by
`24e^b/b⁴·(2D₀² + 2L²(Z+1)²)`, with `b = 2εδ⁴`. -/
theorem relocPieceCostAll_damped_le {N : ℕ} (P : (n : ℕ) → Tag → Tag → SectorConfig n → ℝ)
    {E Kset U : Set Cell} (hEU : E ⊆ U) (hKU : Kset ⊆ U) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {c : Cell → ℝ} (hc0 : ∀ θ, 0 ≤ c θ) (hcU : ∀ θ ∈ U, δ ≤ c θ) (x₀ : Tag) (q : SectorConfig N)
    {D₀ L Z : ℝ} (hZ : 0 ≤ Z)
    (hP : ∀ (n : ℕ) (σ : Fin (n+1) ≃ Fin N), ((q ∘ σ) 0).1 ∈ E →
      |P n x₀ ((q ∘ σ) 0) ((q ∘ σ) ∘ Fin.succ)| ≤ D₀ + L * (Z + tagCount U ((q ∘ σ) ∘ Fin.succ) + 1)) :
    relocPieceCostAll P E Kset ε c x₀ q ≤
      ENNReal.ofReal (Real.exp (2*ε*δ^4) * (24 / (2*ε*δ^4)^4) * (2*D₀^2 + 2*L^2*(Z+1)^2)) := by
  cases N with
  | zero => simp [relocPieceCostAll]
  | succ n =>
    set b := 2*ε*δ^4 with hb_def
    have hb : 0 < b := by positivity
    set Q₀ := 2*D₀^2 + 2*L^2*(Z+1)^2
    have hQ : 0 ≤ Q₀ := by positivity
    set m : ℝ := (tagCount U q : ℝ)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    let X : ℝ := m^3 * Real.exp (-(b*(m-1))) * Q₀
    have term (i : Fin (n+1)) :
        relocPieceTerm (P n) E Kset (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) ≤
          E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1 * ENNReal.ofReal X := by
      set p := q ∘ Equiv.swap 0 i with hp
      have p0 : p 0 = q i := by simp [hp]
      unfold relocPieceTerm
      rw [p0]
      by_cases hi : (q i).1 ∈ E
      · simp only [Set.indicator_of_mem hi, one_mul]
        apply ENNReal.ofReal_le_ofReal
        set s : ℝ := (tagCount U (p ∘ Fin.succ) : ℝ)
        have hs0 : 0 ≤ s := Nat.cast_nonneg _
        have hsm : s + 1 = m := by
          have h1 := tagCount_succ U p
          rw [p0, Set.indicator_of_mem (hEU hi)] at h1
          have h2 : tagCount U p = tagCount U q := tagCount_comp_equiv U q (Equiv.swap 0 i)
          rw [h2] at h1
          change s + 1 = m
          linarith
        have hK := tagCount_mono' hKU (p ∘ Fin.succ)
        have hw := cellWeight_sq_le hε.le hδ.le hc0 hcU (p ∘ Fin.succ)
        rw [← hb_def] at hw
        have hP' := hP n (Equiv.swap 0 i) (by rw [← hp, p0]; exact hi)
        rw [← hp, p0] at hP'
        change |P n x₀ (q i) (p ∘ Fin.succ)| ≤ D₀ + L * (Z + s + 1) at hP'
        have hPsq : (P n x₀ (q i) (p ∘ Fin.succ))^2 ≤ (1+s)^2 * Q₀ := by
          have h1 : (P n x₀ (q i) (p ∘ Fin.succ))^2 ≤ (D₀ + L * (Z + s + 1))^2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP' 2
          have h2 : (D₀ + L * (Z + s + 1))^2 ≤ 2*D₀^2 + 2*L^2*(Z+s+1)^2 := by
            nlinarith [sq_nonneg (D₀ - L*(Z+s+1))]
          have h3 : (Z+s+1)^2 ≤ (1+s)^2*(Z+1)^2 := by
            have : Z+s+1 ≤ (1+s)*(Z+1) := by nlinarith
            nlinarith
          have h4 : D₀^2 ≤ (1+s)^2*D₀^2 := le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
          nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2*L^2)]
        have hwe : 0 ≤ cellWeight ε c (p ∘ Fin.succ) ^ 2 := sq_nonneg _
        have hK' : 1 + (tagCount Kset (p ∘ Fin.succ) : ℝ) ≤ 1 + s := by linarith
        calc (1 + (tagCount Kset (p ∘ Fin.succ) : ℝ)) * cellWeight ε c (p ∘ Fin.succ) ^ 2 *
              (P n x₀ (q i) (p ∘ Fin.succ))^2
            ≤ (1 + s) * Real.exp (-b * s) * ((1+s)^2 * Q₀) := by
              apply mul_le_mul (mul_le_mul hK' hw hwe (by positivity)) hPsq (sq_nonneg _) (by positivity)
          _ = X := by
              simp only [X, ← hsm, add_sub_cancel_right]
              ring_nf
      · simp [Set.indicator_of_notMem hi]
    have count : (∑ i : Fin (n+1), E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1) ≤ ENNReal.ofReal m := by
      have : (∑ i : Fin (n+1), E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1) =
          ENNReal.ofReal (∑ i : Fin (n+1), E.indicator (fun _ => (1:ℝ)) (q i).1) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : (q i).1 ∈ E <;> simp [hi]
      rw [this]
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ (tagCount U q : ℝ)
      rw [tagCount_eq_sum]
      exact Finset.sum_le_sum fun k _ => Set.indicator_le_indicator_of_subset hEU (fun _ => zero_le_one) _
    change (∑ i : Fin (n+1), relocPieceTerm (P n) E Kset (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i)) ≤ _
    calc _ ≤ ∑ i : Fin (n+1), E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1 * ENNReal.ofReal X :=
          Finset.sum_le_sum fun i _ => term i
      _ = (∑ i : Fin (n+1), E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1) * ENNReal.ofReal X :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ENNReal.ofReal m * ENNReal.ofReal X := by gcongr
      _ = ENNReal.ofReal (m * X) := (ENNReal.ofReal_mul hm0).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h4 := pow_four_exp_bound hb hm0
          have e : m * X = (m^4 * Real.exp (-(b*m))) * Real.exp b * Q₀ := by
            simp only [X]
            rw [show -(b*(m-1)) = -(b*m) + b by ring, Real.exp_add]
            ring
          rw [e]
          have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos b).le
          nlinarith [mul_le_mul_of_nonneg_right this hQ]

/-! ## Window geometry -/

theorem nearWindow_proj_sub (S : Lattice) (v w : Phys) :
    greenProjection S (v - w) = greenProjection S v - greenProjection S w :=
  eq_sub_of_add_eq (by rw [← projection_sum, sub_add_cancel])

/-- A point outside the window of radius `ρ₁ + ρ₂` is at distance more than
`ρ₂` from every point of the window of radius `ρ₁`, in both orders. -/
theorem far_of_window (S : Lattice) {ρ₁ ρ₂ : ℝ} {x y : Cell}
    (hx : x ∈ greenProjection S '' closedBall 0 ρ₁)
    (hy : y ∉ greenProjection S '' closedBall 0 (ρ₁ + ρ₂)) :
    y - x ∉ greenProjection S '' closedBall 0 ρ₂ ∧ x - y ∉ greenProjection S '' closedBall 0 ρ₂ := by
  obtain ⟨v, hv, rfl⟩ := hx
  rw [mem_closedBall, dist_zero_right] at hv
  constructor
  · rintro ⟨w, hw, he⟩
    rw [mem_closedBall, dist_zero_right] at hw
    apply hy
    refine ⟨v + w, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]; exact (norm_add_le _ _).trans (by linarith)
    · rw [projection_sum, he]; abel
  · rintro ⟨w, hw, he⟩
    rw [mem_closedBall, dist_zero_right] at hw
    apply hy
    refine ⟨v - w, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]; exact (norm_sub_le _ _).trans (by linarith)
    · rw [nearWindow_proj_sub, he]; abel

/-- The single-source drop on the windows: `L = 85AR²`. -/
theorem window_drop (S : Lattice) {K : Cell → ℝ} {A R : ℝ} (hA : 0 ≤ A)
    (drop : ∀ v w : Phys, |K (greenProjection S v) - K (greenProjection S w)| ≤ A * (‖v‖^2 + ‖w‖^2))
    {x t : Cell} (hx : x ∈ greenProjection S '' closedBall 0 (3*R))
    (ht : t ∈ greenProjection S '' closedBall 0 (3*R)) :
    (∀ θ ∈ greenProjection S '' closedBall 0 (7/2*R), |K (x - θ) - K (t - θ)| ≤ 85*A*R^2) ∧
      |K (x - t) - K 0| ≤ 85*A*R^2 := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨v', hv', rfl⟩ := ht
  rw [mem_closedBall, dist_zero_right] at hv hv'
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hw
    rw [← nearWindow_proj_sub, ← nearWindow_proj_sub]
    refine (drop _ _).trans ?_
    have h1 : ‖v - w‖ ≤ 13/2*R := (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖v' - w‖ ≤ 13/2*R := (norm_sub_le _ _).trans (by linarith)
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  · have h0 : (0:Cell) = greenProjection S 0 := by
      rw [greenProjection_eq]; change (0:Cell) = toCell (S.A⁻¹.mulVec 0); rw [Matrix.mulVec_zero]; rfl
    rw [← nearWindow_proj_sub, h0]
    refine (drop _ _).trans ?_
    have h1 : ‖v - v'‖ ≤ 6*R := (norm_sub_le _ _).trans (by linarith)
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only [norm_zero]
    nlinarith

/-! ## The collar damping is uniformly positive on the near window -/

theorem collar_window_pos {R : ℝ} (hR : 0 < R) :
    ∃ δ > (0:ℝ), ∀ (S : Lattice), 4*R < greenInjectivityRadius S →
      ∀ θ ∈ collarNearWindow S R, δ ≤ collarField S (mul_pos two_pos hR) θ := by
  have hR2 : (0:ℝ) < 2*R := by positivity
  let b := collarBump hR2
  have hc : ContinuousOn (fun x : Phys => b x) (closedBall 0 (7/2*R)) := b.continuous.continuousOn
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_closedBall (0:Phys) (7/2*R)).exists_isMinOn
    ⟨0, mem_closedBall_self (by positivity)⟩ hc
  have hpos : 0 < b x₁ := by
    apply b.pos_of_mem_ball
    rw [mem_ball]
    have : dist x₁ 0 ≤ 7/2*R := hx₁
    change dist x₁ 0 < 2*(2*R)
    linarith
  refine ⟨b x₁, hpos, fun S fit θ hθ => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hθ
  have fit' : 2*(2*R) < greenInjectivityRadius S := by linarith
  have hx' : x ∈ closedBall (0:Phys) (2*(2*R)) :=
    closedBall_subset_closedBall (by linarith) hx
  rw [(collarField_spec S hR2 fit').2.1 x hx']
  exact hmin hx

/-! ## The nuclear charge of the near window is uniformly bounded -/

open private exists_radial_plateau from ThermalCrystals.GibbsShortRangeLocalization
open private IntegerCoord integerCoord from ThermalCrystals.NeutralField

theorem nearNuclearCharge_bound {Λ : Lattice} (M : NeutralMotif Λ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Z ≥ (0:ℝ), ∀ l (hl : 1 ≤ l),
      nearNuclearCharge M l hl (greenProjection (Λ.supercell l hl) '' closedBall 0 ρ) ≤ Z := by
  classical
  let _ := M.fintypeSite
  obtain ⟨B, J, hJ, hB⟩ := exists_radial_plateau hρ
  obtain ⟨C, hC, hbud⟩ := nuclear_cutoff_budget M B
  refine ⟨J * C, by positivity, fun l hl => ?_⟩
  let S := Λ.supercell l hl
  have hper (θ : Cell) : 0 ≤ periodizedSmear S B.profile θ := by
    obtain ⟨x, rfl⟩ : ∃ x, toCell x = θ := ⟨_, chart_inputPoint S 0 θ⟩
    rw [periodizedSmear_toCell]
    exact tsum_nonneg fun _ => B.nonneg _
  have hlow (w : Phys) (hw : ‖w‖ ≤ ρ) : 1/J ≤ periodizedSmear S B.profile (-greenProjection S w) := by
    have e : -greenProjection S w = toCell (toCoord S (-w)) := by
      rw [greenProjection_eq]
      change -toCell (toCoord S w) = toCell (S.A⁻¹.mulVec (-w).ofLp)
      rw [WithLp.ofLp_neg, Matrix.mulVec_neg]; rfl
    rw [e, periodizedSmear_toCell]
    have hsum := summable_smear_translates S B (toCoord S (-w))
    have h0 := hsum.le_tsum 0 (fun m _ => B.nonneg _)
    have h1 : B.profile (fromCoord S (toCoord S (-w) + fun i => ((0 : Fin 3 → ℤ) i : ℝ))) = 1/J := by
      rw [show (toCoord S (-w) + fun i => ((0 : Fin 3 → ℤ) i : ℝ)) = toCoord S (-w) by
        funext i; simp, fromCoord_toCoord]
      have := hB (-w) (by rwa [norm_neg])
      field_simp; linarith
    rw [← h1]
    exact h0
  have hb := hbud l hl 0
  unfold shortNuclearPotential at hb
  unfold nearNuclearCharge
  have key : (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      (greenProjection S '' closedBall 0 ρ).indicator (fun _ => M.charge a) (relocNucleus M l hl j a)) ≤
      J * ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a *
        periodizedSmear S B.profile (0 - toCell (toCoord S (M.nuclearPosition l j a))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hz := M.charge_pos a
    by_cases hk : relocNucleus M l hl j a ∈ greenProjection S '' closedBall 0 ρ
    · rw [Set.indicator_of_mem hk]
      obtain ⟨w, hw, hwe⟩ := hk
      rw [mem_closedBall, dist_zero_right] at hw
      have hl' := hlow w hw
      have e : (0:Cell) - toCell (toCoord S (M.nuclearPosition l j a)) = -greenProjection S w := by
        rw [zero_sub, hwe]; rfl
      rw [e]
      have : J * (1/J) = 1 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl' (mul_pos hJ hz).le]
    · rw [Set.indicator_of_notMem hk]
      exact mul_nonneg hJ.le (mul_nonneg hz.le (hper _))
  exact key.trans (mul_le_mul_of_nonneg_left hb hJ.le)

/-! ## Almost every configuration sees the far kernel -/

private theorem ff_tag_shift (S' : Lattice) (c : Cell) :
    QuasiMeasurePreserving (fun x : Cell × Fin 2 => x.1 - c) (spaceSpinMeasure S') μcell := by
  have h : MeasurePreserving (fun p : Cell => p + -c) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_right _ _
  have hp : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S') (cellMeasure S') :=
    Measure.quasiMeasurePreserving_fst
  have p : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S') μcell :=
    ⟨measurable_fst.aemeasurable, hp.absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  simpa only [sub_eq_add_neg, Function.comp_def] using h.quasiMeasurePreserving.comp p

private theorem ff_tag_difference (S' : Lattice) {n : ℕ} (i j : Fin n) (hne : j ≠ i) :
    QuasiMeasurePreserving (fun x : Fin n → Cell × Fin 2 => (x i).1 - (x j).1)
      (fermionConfigMeasure S' n) μcell := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    let f := fun t : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => t.1.1 - (t.2 k).1
    have hf : QuasiMeasurePreserving f ((spaceSpinMeasure S').prod (fermionConfigMeasure S' n)) μcell :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y => ff_tag_shift S' (y k).1)
    exact hf.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S') i).quasiMeasurePreserving

/-- Almost every configuration has every remote difference off the
exceptional null set of a property that holds `μcell`-a.e. -/
theorem ae_config_far {S' : Lattice} {n : ℕ} {P : Cell → Prop} (hP : ∀ᵐ d ∂μcell, P d) (x₀ : Cell)
    (R : Finset Cell) :
    ∀ᵐ q ∂fermionConfigMeasure S' n, (∀ i k, k ≠ i → P ((q k).1 - x₀) ∧ P ((q k).1 - (q i).1)) ∧
      ∀ i, ∀ z ∈ R, P ((q i).1 - z) := by
  have h1 (k : Fin n) (c : Cell) : ∀ᵐ q ∂fermionConfigMeasure S' n, P ((q k).1 - c) :=
    ((ff_tag_shift S' c).comp (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => spaceSpinMeasure S') k)).ae hP
  have h2 (i k : Fin n) (hk : k ≠ i) : ∀ᵐ q ∂fermionConfigMeasure S' n, P ((q k).1 - (q i).1) :=
    (ff_tag_difference S' k i (Ne.symm hk)).ae hP
  refine (ae_all_iff.2 fun i => ae_all_iff.2 fun k => ?_).and (ae_all_iff.2 fun i => ?_)
  · by_cases hk : k = i
    · exact ae_of_all _ fun _ h => absurd hk h
    · filter_upwards [h1 k x₀, h2 i k hk] with q a b _ using ⟨a, b⟩
  · have : ∀ᵐ q ∂fermionConfigMeasure S' n, ∀ z : R, P ((q i).1 - z) :=
      ae_all_iff.2 fun z => h1 i z
    filter_upwards [this] with q hq z hz using hq ⟨z, hz⟩

/-! ## The collar far-field cost -/

/-- **`CollarFarFieldCost` holds at every positive temperature.** The proof
uses only proved library inputs: the Euclidean Newton, Poisson and Weyl laws
(through `physical_canonical_field_of_weyl`), the single-source drop and the
shared oscillation bound `doubleSmear_oscillation_sq`. -/
theorem collarFarFieldCost_proved {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    CollarFarFieldCost Λ M β := by
  classical
  let _ := M.fintypeSite
  intro R hR ε hε
  obtain ⟨η, r, hη, hr, hall⟩ := physical_canonical_field_of_weyl M (d := R/2) (by positivity)
    newtonEnclosedMassLaw euclidean_newton_poisson harmonicWeylLaw
  obtain ⟨-, hcol⟩ := hall β hβ (fun _ _ => 0)
  obtain ⟨D, hD⟩ := hcol (closedBall 0 (4*R)) (isCompact_closedBall _ _)
  obtain ⟨A, hA, hdrop⟩ := doubleSmear_pair_drop Λ η
  obtain ⟨δ, hδ, hcpos⟩ := collar_window_pos hR
  obtain ⟨Z, hZ, hZb⟩ := nearNuclearCharge_bound M (ρ := 7/2*R) (by positivity)
  have hr0 : 0 < r := hη.radius_pos
  set h := 3/4*R with h_def
  have hh : 0 < h := by positivity
  set sm := WardShell.smearMass η.profile
  have hsm : 0 ≤ sm := integral_nonneg fun _ => sq_nonneg _
  set L := 85*A*R^2
  set b := 2*ε*δ^4
  set κ := Real.exp b * (24 / b^4)
  have hκ : 0 ≤ κ := by positivity
  set c₁ := κ * (2 * (64*h^2*sm))
  set c₂ := κ * (2*L^2*(Z+1)^2)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  refine ⟨Real.sqrt (c₂ + c₁ * D), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [eventually_chart_fits Λ (R := R)] with l fitl hl B
  have fit := fitl hl
  let S := Λ.supercell l hl
  let G := evenGreen B.green_eq
  let K := symmetricSmearPair S B.green η
  let m := shortKernelMass η.profile / S.vol
  let U := collarNearWindow S R
  let E := greenProjection S '' closedBall 0 R
  let Kset := greenProjection S '' closedBall 0 (3*R)
  let W3 := greenProjection S '' closedBall 0 (3*R)
  let Pd : Cell → Prop := fun d => d ∉ greenProjection S '' closedBall 0 (2*r) → G d = K d - m
  have hPd : ∀ᵐ d ∂μcell, Pd d := by
    filter_upwards [evenGreen_ae B.green_eq, green_far_ae S B.green_eq newtonEnclosedMassLaw hη] with d h1 h2 hd
    rw [show G d = B.green d from h1]
    exact h2 hd
  let Rset : Finset Cell := Finset.univ.image
    (fun ja : (Fin 3 → Fin l) × M.Site => relocNucleus M l hl ja.1 ja.2)
  have hx0 : ∀ᵐ x₀ ∂spaceSpinMeasure S, ∀ z ∈ Rset, Pd (x₀.1 - z) := by
    have : ∀ᵐ x₀ ∂spaceSpinMeasure S, ∀ z : Rset, Pd (x₀.1 - z) :=
      ae_all_iff.2 fun z => (ff_tag_shift S z).ae hPd
    filter_upwards [this] with x₀ hx z hz using hx ⟨z, hz⟩
  filter_upwards [hx0] with x₀ hx₀ hwin
  have hx₀W : x₀.1 ∈ W3 := image_mono ball_subset_closedBall hwin
  have hEW : E ⊆ W3 := image_mono (closedBall_subset_closedBall (by linarith))
  have hEU : E ⊆ U := image_mono (closedBall_subset_closedBall (by linarith))
  have hKU : Kset ⊆ U := image_mono (closedBall_subset_closedBall (by linarith))
  have hfarU {y : Cell} (hy : y ∉ U) : y ∉ greenProjection S '' closedBall 0 (3*R + 2*r) :=
    fun h' => hy (image_mono (closedBall_subset_closedBall (by linarith)) h')
  have hc0 : ∀ θ, 0 ≤ collarField S (mul_pos two_pos hR) θ := fun θ =>
    ((collarField_spec S (mul_pos two_pos hR) (by linarith)).1 θ).1
  have hcU : ∀ θ ∈ U, δ ≤ collarField S (mul_pos two_pos hR) θ := hcpos S fit
  have hdropl := hdrop l hl B.green B.green_eq
  have hZl := hZb l hl
  have hZl0 := nearNuclearCharge_nonneg M l hl U
  have hsupp : tsupport η.profile ⊆ closedBall 0 r :=
    closure_minimal (hη.support_ball.trans ball_subset_closedBall) isClosed_closedBall
  -- the pointwise bound
  let F : SectorConfig (M.q*l^3) → ℝ := fun q =>
    WardShell.fieldEnergy (closedBall 0 (4*R)) (fullSmearChart B η q 0)
  have hF0 (q : SectorConfig (M.q*l^3)) : 0 ≤ F q := integral_nonneg fun _ => sq_nonneg _
  have point : ∀ q : SectorConfig (M.q*l^3),
      ((∀ i k, k ≠ i → Pd ((q k).1 - x₀.1) ∧ Pd ((q k).1 - (q i).1)) ∧
        ∀ i, ∀ z ∈ Rset, Pd ((q i).1 - z)) →
      collarPieceCost M B hR ε (relocFarPiece G (relocWindowNuclear M l hl G Uᶜ) U) x₀ q ≤
        ENNReal.ofReal (c₂ + c₁ * F q) := by
    intro q ⟨hq1, hq2⟩
    set D₀ := Real.sqrt (64*h^2*sm*F q)
    have hosc (i : Fin (M.q*l^3)) (hi : (q i).1 ∈ E) :
        |farFullPot M l hl K q x₀.1 - farFullPot M l hl K q (q i).1| ≤ D₀ := by
      obtain ⟨v, hv, hve⟩ := hx₀W
      obtain ⟨v', hv', hve'⟩ := hEW hi
      have e1 : x₀.1 = toCell (0 + toCoord S v) := by rw [zero_add, ← hve]; rfl
      have e2 : (q i).1 = toCell (0 + toCoord S v') := by rw [zero_add, ← hve']; rfl
      rw [← doubleSmearPotential_chargeList, ← doubleSmearPotential_chargeList, e1, e2]
      apply Real.abs_le_sqrt
      have h4 : 4*h = 3*R := by rw [h_def]; ring
      have := doubleSmear_oscillation_sq S B.green_eq η (chargeList M hl q) 0
        (isCompact_closedBall (0:Phys) (4*R)) hh (y := v) (z := v') (by rwa [h4])
        (by rwa [h4]) (by
          intro w hw t ht
          rw [h4, mem_closedBall, dist_zero_right] at hw
          have := hsupp ht
          rw [mem_closedBall, dist_zero_right] at this ⊢
          exact (norm_sub_le _ _).trans (by linarith))
      exact this
    have hP : ∀ (n : ℕ) (σ : Fin (n+1) ≃ Fin (M.q*l^3)), ((q ∘ σ) 0).1 ∈ E →
        |relocFarPiece G (relocWindowNuclear M l hl G Uᶜ) U n x₀ ((q ∘ σ) 0) ((q ∘ σ) ∘ Fin.succ)| ≤
          D₀ + L * (nearNuclearCharge M l hl U + tagCount U ((q ∘ σ) ∘ Fin.succ) + 1) := by
      intro n σ hσ
      have ht : ((q ∘ σ) 0).1 ∈ W3 := hEW hσ
      have hwd := window_drop S hA hdropl hx₀W ht
      refine (farPiece_abs_le M l hl G K (symmetricSmearPair_neg S B.green η) m U x₀ (q ∘ σ)
        ?_ ?_ hwd.1 hwd.2).trans ?_
      · intro k hk
        have hne : σ k.succ ≠ σ 0 := fun e => Fin.succ_ne_zero k (σ.injective e)
        obtain ⟨a1, a2⟩ := hq1 (σ 0) (σ k.succ) hne
        have hf := hfarU hk
        exact ⟨a1 (far_of_window S hx₀W hf).1, a2 (far_of_window S ht hf).1⟩
      · intro j a hk
        have hf := hfarU hk
        have hz : relocNucleus M l hl j a ∈ Rset := Finset.mem_image.2 ⟨(j, a), Finset.mem_univ _, rfl⟩
        exact ⟨hx₀ _ hz (far_of_window S hx₀W hf).2, hq2 (σ 0) _ hz (far_of_window S ht hf).2⟩
      · rw [farFullPot_perm, farFullPot_perm]
        have := hosc (σ 0) hσ
        change |farFullPot M l hl K q x₀.1 - farFullPot M l hl K q (q (σ 0)).1| + _ ≤ _
        linarith
    have hcost := relocPieceCostAll_damped_le (relocFarPiece G (relocWindowNuclear M l hl G Uᶜ) U)
      hEU hKU hε hδ hc0 hcU x₀ q hZl0 hP
    refine hcost.trans (ENNReal.ofReal_le_ofReal ?_)
    have hD₀ : D₀^2 = 64*h^2*sm*F q := Real.sq_sqrt (by have := hF0 q; positivity)
    rw [hD₀]
    have hZ1 : (nearNuclearCharge M l hl U + 1)^2 ≤ (Z+1)^2 := by
      have : nearNuclearCharge M l hl U ≤ Z := hZl
      nlinarith
    have := mul_le_mul_of_nonneg_left hZ1 (by positivity : (0:ℝ) ≤ κ * (2*L^2))
    simp only [c₁, c₂]
    nlinarith [hF0 q]
  -- integrate
  have hq : ∀ᵐ q ∂B.configurationLaw, (∀ i k, k ≠ i → Pd ((q k).1 - x₀.1) ∧ Pd ((q k).1 - (q i).1)) ∧
      ∀ i, ∀ z ∈ Rset, Pd ((q i).1 - z) :=
    B.configurationLaw_ac.ae_le (ae_config_far (n := M.q*l^3) (S' := S) hPd x₀.1 Rset)
  calc (∫⁻ q, collarPieceCost M B hR ε (relocFarPiece G (relocWindowNuclear M l hl G Uᶜ) U) x₀ q
          ∂B.configurationLaw)
      ≤ ∫⁻ q, ENNReal.ofReal c₂ + ENNReal.ofReal c₁ * ENNReal.ofReal (F q) ∂B.configurationLaw := by
        refine lintegral_mono_ae (Filter.Eventually.mono hq fun q hq' => (point q hq').trans ?_)
        rw [ENNReal.ofReal_add hc₂ (mul_nonneg hc₁ (hF0 q)), ENNReal.ofReal_mul hc₁]
    _ = ENNReal.ofReal c₂ + ENNReal.ofReal c₁ * ∫⁻ q, ENNReal.ofReal (F q) ∂B.configurationLaw := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal c₂ + ENNReal.ofReal c₁ * (D : ℝ≥0∞) := by
        gcongr
        exact hD l hl B 0
    _ = ENNReal.ofReal (Real.sqrt (c₂ + c₁ * D) ^ 2) := by
        rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_add hc₂ (by positivity), ENNReal.ofReal_mul hc₁]
        congr 2
        exact (ENNReal.ofReal_coe_nnreal).symm

end ThermalCrystals.PhysicalBoundary

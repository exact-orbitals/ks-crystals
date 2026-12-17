import ThermalCrystals.PhysicalSpectatorRelocationSplit
import ThermalCrystals.PhysicalSpectatorCoulomb
import ThermalCrystals.GibbsLocalKinetic
import ThermalCrystals.BoundaryPeriodicGreen

/-! # The near electron-pair piece of the collar relocation cost

For the spectators in the near window, the actual periodic Green function is
the bare Coulomb kernel up to a uniformly bounded error (`green_window_rep`).
The bare part is the damped local replacement difference `nearCoulombCost` of
the two-tag Hardy bounds, after the plateau adjustment `h = min(1, c/δ^{1/4})`
and `ε' = εδ`. The error part costs at most a constant, since the damping
absorbs every power of the window count. The local kinetic budget is uniform
in the supercell. This proves `CollarNearPairCost` from the inputs of the
local kinetic budget.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator AdjointCoulomb

private abbrev Tag := Cell × Fin 2

/-! ## Reindexing the removed slot -/

theorem sum_swap_tail {α : Type*} {n : ℕ} (q : Fin (n+1) → α) (i : Fin (n+1)) (F : α → ℝ) :
    ∑ k : Fin n, F (q (Equiv.swap 0 i k.succ)) = ∑ j ∈ Finset.univ.erase i, F (q j) := by
  have h1 := Fin.sum_univ_succ (fun m => F (q (Equiv.swap 0 i m)))
  simp only [Equiv.swap_apply_left] at h1
  have h3 : ∑ m, F (q (Equiv.swap 0 i m)) = ∑ m, F (q m) :=
    Equiv.sum_comp (Equiv.swap 0 i) (fun m => F (q m))
  have h2 := Finset.add_sum_erase Finset.univ (fun j => F (q j)) (Finset.mem_univ i)
  linarith

/-- The damping bound `M⁴ e^{−a(M−1)} ≤ 24 e^a / a⁴`. -/
theorem pow_four_exp_le {a : ℝ} (ha : 0 < a) (M : ℝ) (hM : 0 ≤ M) :
    M^4 * Real.exp (-(a*(M-1))) ≤ 24 * Real.exp a / a^4 := by
  have he := Real.pow_div_factorial_le_exp (a*M) (by positivity) 4
  norm_num [Nat.factorial] at he
  have ha4 : 0 < a^4 := by positivity
  have key : M^4 ≤ 24 * Real.exp (a*M) / a^4 := by
    rw [le_div_iff₀ ha4]
    rw [mul_pow] at he
    nlinarith
  have hsplit : Real.exp (a*M) * Real.exp (-(a*(M-1))) = Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  calc M^4 * Real.exp (-(a*(M-1))) ≤ (24 * Real.exp (a*M) / a^4) * Real.exp (-(a*(M-1))) :=
        mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ = 24 * (Real.exp (a*M) * Real.exp (-(a*(M-1)))) / a^4 := by ring
    _ = _ := by rw [hsplit]

/-! ## The pointwise bound -/

/-- **Pointwise near-pair bound.** If the kernel `g` is the bare Coulomb kernel
in the chart `pos` up to `Cg` on the near window, and the collar profile is at
least `δ^{1/4}` on the window, the near-pair piece cost is at most twice the
damped local replacement difference of the two-tag Hardy bounds plus a constant. -/
theorem near_cost_pointwise {N : ℕ} (pos : Cell → Phys) (U E K : Set Cell) (U' K' : Set Phys)
    (hEK : ∀ θ ∈ E, pos θ ∈ K') (hKU : K ⊆ U) (hEU : E ⊆ U) (hU : ∀ θ, θ ∈ U ↔ pos θ ∈ U')
    (g : Cell → ℝ) (x₀ : Tag) {Cg : ℝ}
    (hg₀ : ∀ θ ∈ U, |g (θ - x₀.1) - ‖pos θ - pos x₀.1‖⁻¹| ≤ Cg)
    (hg₁ : ∀ θ ∈ U, ∀ θ' ∈ E, |g (θ - θ') - ‖pos θ - pos θ'‖⁻¹| ≤ Cg)
    (c : Cell → ℝ) {δ : ℝ} (hδ : 0 < δ) (hcU : ∀ θ ∈ U, δ ≤ c θ ^ 4)
    (h : Phys → ℝ) (hh : ∀ θ, δ * h (pos θ) ^ 4 ≤ c θ ^ 4)
    {ε : ℝ} (hε : 0 < ε) (q : SectorConfig N) :
    relocPieceCostAll (relocNearPiece g U) E K ε c x₀ q ≤
      2 * nearCoulombCost (ε*δ) h K' U' (pos x₀.1) (fun j => pos (q j).1) +
        ENNReal.ofReal (8 * Cg^2 * (24 * Real.exp (2*ε*δ) / (2*ε*δ)^4)) := by
  cases N with
  | zero => change (0:ℝ≥0∞) ≤ _; positivity
  | succ n =>
  classical
  set X : Fin (n+1) → Phys := fun j => pos (q j).1 with hX
  set x : Phys := pos x₀.1
  set a := 2*ε*δ with ha_def
  have ha : 0 < a := by positivity
  set nsp : Fin (n+1) → ℕ := fun i => (hardySpectators U' X i).card with hnsp
  -- the spectators of `i` as a filter
  have hspect (i : Fin (n+1)) :
      hardySpectators U' X i = (Finset.univ.erase i).filter (fun j => (q j).1 ∈ U) := by
    ext j
    simp only [mem_hardySpectators, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hX, hU]
  have hcard (i : Fin (n+1)) :
      (nsp i : ℝ) = ∑ j ∈ Finset.univ.erase i, U.indicator (fun _ => (1:ℝ)) (q j).1 := by
    simp only [hnsp, hspect, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : (q j).1 ∈ U <;> simp [hj]
  let f : ℕ → ℝ := fun m => 8 * Cg^2 * ((1 + (m:ℝ))^3 * Real.exp (-(a * m)))
  have hf0 (m : ℕ) : 0 ≤ f m := by positivity
  let T (i : Fin (n+1)) : ℝ := (1 + ((hardySpectators U' X i).card : ℝ)) *
      Real.exp (-2*(ε*δ)*∑ j ∈ Finset.univ.erase i, h (X j)^4) *
      (∑ j ∈ hardySpectators U' X i, (‖X j - x‖⁻¹ - ‖X j - X i‖⁻¹))^2
  have term (i : Fin (n+1)) :
      relocPieceTerm (relocNearPiece g U n) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) ≤
        2 * (if X i ∈ K' then ENNReal.ofReal (T i) else 0) +
          E.indicator (fun _ => ENNReal.ofReal (f (nsp i))) (q i).1 := by
    unfold relocPieceTerm relocNearPiece relocWindowPair cellWeight
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    by_cases hE : (q i).1 ∈ E
    swap
    · simp [hE]
    have hXK : X i ∈ K' := hEK _ hE
    have hiU : (q i).1 ∈ U := hEU hE
    simp only [Set.indicator_of_mem hE, hXK, if_true, one_mul]
    rw [tagCount_eq_sum]
    simp only [Function.comp_apply]
    rw [sum_swap_tail q i (fun t => K.indicator (fun _ => (1:ℝ)) t.1),
      sum_swap_tail q i (fun t => c t.1 ^ 4),
      sum_swap_tail q i (fun t => U.indicator (fun θ => g (θ - x₀.1) - g (θ - (q i).1)) t.1)]
    set tc := ∑ j ∈ Finset.univ.erase i, K.indicator (fun _ => (1:ℝ)) (q j).1
    set S4 := ∑ j ∈ Finset.univ.erase i, c (q j).1 ^ 4
    set P := ∑ j ∈ Finset.univ.erase i, U.indicator (fun θ => g (θ - x₀.1) - g (θ - (q i).1)) (q j).1
    set nn : ℝ := (nsp i : ℝ)
    have hnn : 0 ≤ nn := Nat.cast_nonneg _
    -- the count
    have hnn_eq : nn = ∑ j ∈ Finset.univ.erase i, U.indicator (fun _ => (1:ℝ)) (q j).1 := hcard i
    have htc : tc ≤ nn := by
      rw [hnn_eq]
      exact Finset.sum_le_sum (fun j _ => Set.indicator_le_indicator_of_subset hKU (fun _ => zero_le_one) _)
    have htc0 : 0 ≤ tc := Finset.sum_nonneg (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    -- the kernel difference
    set A := ∑ j ∈ hardySpectators U' X i, (‖X j - x‖⁻¹ - ‖X j - X i‖⁻¹)
    have hP : P = ∑ j ∈ hardySpectators U' X i, (g ((q j).1 - x₀.1) - g ((q j).1 - (q i).1)) := by
      rw [hspect, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : (q j).1 ∈ U <;> simp [hj]
    have he : |P - A| ≤ 2 * Cg * nn := by
      rw [hP, ← Finset.sum_sub_distrib]
      calc |∑ j ∈ hardySpectators U' X i, ((g ((q j).1 - x₀.1) - g ((q j).1 - (q i).1)) -
              (‖X j - x‖⁻¹ - ‖X j - X i‖⁻¹))|
          ≤ ∑ j ∈ hardySpectators U' X i, |(g ((q j).1 - x₀.1) - g ((q j).1 - (q i).1)) -
              (‖X j - x‖⁻¹ - ‖X j - X i‖⁻¹)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ hardySpectators U' X i, 2 * Cg := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hjU : (q j).1 ∈ U := by
              rw [hspect] at hj; exact (Finset.mem_filter.mp hj).2
            have e1 := hg₀ _ hjU
            have e2 := hg₁ _ hjU _ hE
            calc _ = |(g ((q j).1 - x₀.1) - ‖X j - x‖⁻¹) - (g ((q j).1 - (q i).1) - ‖X j - X i‖⁻¹)| := by
                    congr 1; ring
              _ ≤ |g ((q j).1 - x₀.1) - ‖X j - x‖⁻¹| + |g ((q j).1 - (q i).1) - ‖X j - X i‖⁻¹| :=
                    abs_sub _ _
              _ ≤ Cg + Cg := add_le_add e1 e2
              _ = 2 * Cg := by ring
        _ = 2 * Cg * nn := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hP2 : P^2 ≤ 2*A^2 + 8*Cg^2*nn^2 := by
      have h1 : (P - A)^2 ≤ (2*Cg*nn)^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
      nlinarith [sq_nonneg (P - 2*A)]
    -- the damping
    have hW : Real.exp (-ε * S4) ^ 2 = Real.exp (-2*ε*S4) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hS4h : ε*δ * ∑ j ∈ Finset.univ.erase i, h (X j)^4 ≤ ε * S4 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => by
        have := hh (q j).1
        nlinarith)
    have hS4n : δ * nn ≤ S4 := by
      rw [hnn_eq, Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => by
        by_cases hj : (q j).1 ∈ U
        · simp [hj, hcU _ hj]
        · simp [hj]; positivity)
    have hW1 : Real.exp (-2*ε*S4) ≤ Real.exp (-2*(ε*δ)*∑ j ∈ Finset.univ.erase i, h (X j)^4) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hW2 : Real.exp (-2*ε*S4) ≤ Real.exp (-(a*nn)) :=
      Real.exp_le_exp.mpr (by rw [ha_def]; nlinarith)
    have hcardT : ((hardySpectators U' X i).card : ℝ) = nn := rfl
    have hT : T i = (1 + nn) * Real.exp (-2*(ε*δ)*∑ j ∈ Finset.univ.erase i, h (X j)^4) * A^2 := rfl
    have real_ineq : (1 + tc) * Real.exp (-ε * S4) ^ 2 * P^2 ≤ 2 * T i + f (nsp i) := by
      rw [hW, hT]
      set W := Real.exp (-2*ε*S4)
      set W' := Real.exp (-2*(ε*δ)*∑ j ∈ Finset.univ.erase i, h (X j)^4)
      set D := Real.exp (-(a*nn))
      have hW0 : 0 ≤ W := (Real.exp_pos _).le
      have hD0 : 0 ≤ D := (Real.exp_pos _).le
      have hfi : f (nsp i) = 8 * Cg^2 * ((1 + nn)^3 * D) := rfl
      rw [hfi]
      calc (1 + tc) * W * P^2 ≤ (1 + nn) * W * (2*A^2 + 8*Cg^2*nn^2) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hW0) hP2 (sq_nonneg _)
              (by positivity)
        _ = 2 * ((1 + nn) * W * A^2) + 8*Cg^2*((1+nn)*nn^2*W) := by ring
        _ ≤ 2 * ((1 + nn) * W' * A^2) + 8*Cg^2*((1+nn)^3*D) := by
            have k1 : (1 + nn) * W * A^2 ≤ (1+nn)*W'*A^2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW1 (by positivity)) (sq_nonneg _)
            have hpoly : (1+nn)*nn^2 ≤ (1+nn)^3 := by nlinarith [hnn]
            have k2 : (1+nn)*nn^2*W ≤ (1+nn)^3*D :=
              calc (1+nn)*nn^2*W ≤ (1+nn)^3*W := mul_le_mul_of_nonneg_right hpoly hW0
                _ ≤ (1+nn)^3*D := mul_le_mul_of_nonneg_left hW2 (by positivity)
            have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0:ℝ) ≤ 8*Cg^2)
            linarith
    have hT0 : 0 ≤ T i := by positivity
    calc ENNReal.ofReal ((1 + tc) * Real.exp (-ε * S4) ^ 2 * P^2)
        ≤ ENNReal.ofReal (2 * T i + f (nsp i)) := ENNReal.ofReal_le_ofReal real_ineq
      _ = 2 * ENNReal.ofReal (T i) + ENNReal.ofReal (f (nsp i)) := by
          rw [ENNReal.ofReal_add (by positivity) (hf0 _), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
  -- summing over the removed electron
  have hnear : ∑ i, (if X i ∈ K' then ENNReal.ofReal (T i) else 0) =
      nearCoulombCost (ε*δ) h K' U' x X := by
    unfold nearCoulombCost
    rw [← Finset.univ_inter (hardyWindowTags K' X), ← Finset.sum_ite_mem]
    exact Finset.sum_congr rfl (fun i _ => by simp only [mem_hardyWindowTags]; convert rfl)
  set M := (hardyWindowTags U' X).card
  have herr : ∑ i, E.indicator (fun _ => ENNReal.ofReal (f (nsp i))) (q i).1 ≤
      ENNReal.ofReal (8 * Cg^2 * (24 * Real.exp a / a^4)) := by
    have step : ∀ i, E.indicator (fun _ => ENNReal.ofReal (f (nsp i))) (q i).1 ≤
        if X i ∈ U' then ENNReal.ofReal (f (M - 1)) else 0 := by
      intro i
      by_cases hE : (q i).1 ∈ E
      · have hiU : X i ∈ U' := (hU _).mp (hEU hE)
        have hn : nsp i = M - 1 := by
          simp only [hnsp]
          unfold hardySpectators
          convert Finset.card_erase_of_mem ((mem_hardyWindowTags U' X i).mpr hiU)
        simp [Set.indicator_of_mem hE, hiU, hn]
      · simp [hE]
    calc _ ≤ ∑ i, (if X i ∈ U' then ENNReal.ofReal (f (M - 1)) else 0) := Finset.sum_le_sum (fun i _ => step i)
      _ = M * ENNReal.ofReal (f (M - 1)) := by
          have e1 : ∑ i, (if X i ∈ U' then ENNReal.ofReal (f (M - 1)) else 0) =
              ∑ i, (if i ∈ hardyWindowTags U' X then ENNReal.ofReal (f (M - 1)) else 0) :=
            Finset.sum_congr rfl (fun i _ => by simp only [mem_hardyWindowTags])
          rw [e1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          by_cases hM : M = 0
          · simp [hM]
          have hM1 : ((M - 1 : ℕ) : ℝ) = (M:ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hM)]; simp
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have hb := pow_four_exp_le ha (M:ℝ) (Nat.cast_nonneg _)
          change (M:ℝ) * (8 * Cg^2 * ((1 + ((M-1 : ℕ):ℝ))^3 * Real.exp (-(a * ((M-1 : ℕ):ℝ))))) ≤ _
          rw [hM1]
          have e : (M:ℝ) * (8 * Cg^2 * ((1 + ((M:ℝ) - 1))^3 * Real.exp (-(a * ((M:ℝ) - 1))))) =
              8 * Cg^2 * ((M:ℝ)^4 * Real.exp (-(a*((M:ℝ)-1)))) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left hb (by positivity)
  change ∑ i : Fin (n+1), relocPieceTerm (relocNearPiece g U n) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) ≤ _
  calc _ ≤ ∑ i, (2 * (if X i ∈ K' then ENNReal.ofReal (T i) else 0) +
          E.indicator (fun _ => ENNReal.ofReal (f (nsp i))) (q i).1) := Finset.sum_le_sum (fun i _ => term i)
    _ = 2 * ∑ i, (if X i ∈ K' then ENNReal.ofReal (T i) else 0) +
          ∑ i, E.indicator (fun _ => ENNReal.ofReal (f (nsp i))) (q i).1 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        rw [hnear]
        gcongr

/-! ## Chart geometry -/

theorem greenProjection_sub_reloc (S : Lattice) (x y : Phys) :
    greenProjection S (x - y) = greenProjection S x - greenProjection S y := by
  funext i
  simp only [greenProjection, Lattice.lift, id, Pi.sub_apply]
  rw [← AddCircle.coe_sub]
  congr 1
  simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]

theorem greenProjection_zero_reloc (S : Lattice) : greenProjection S 0 = 0 := by
  have h := greenProjection_sub_reloc S 0 0
  rw [sub_zero, sub_self] at h
  exact h

theorem toCoord_coord_bound (Λ : Lattice) (y : Phys) (k : Fin 3) :
    |toCoord Λ y k| ≤ (∑ j, |Λ.A⁻¹ k j|) * ‖y‖ := by
  simp only [toCoord, Matrix.mulVec, dotProduct]
  calc |∑ j, Λ.A⁻¹ k j * y j| ≤ ∑ j, |Λ.A⁻¹ k j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |Λ.A⁻¹ k j| * ‖y‖ := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le y j) (abs_nonneg _))
    _ = _ := by rw [Finset.sum_mul]

theorem toCoord_supercell_eq (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (y : Phys) (k : Fin 3) :
    toCoord (Λ.supercell l hl) y k = toCoord Λ y k / l := by
  have h := toCoord_supercell_fromCoord Λ l hl (toCoord (Λ.supercell l hl) y)
  rw [fromCoord_toCoord] at h
  rw [h]
  have : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  simp [Pi.smul_apply, smul_eq_mul]; field_simp

/-- Every fixed physical ball lies well inside the reduced unit cube of the
supercell, for all large supercells. -/
theorem eventually_coord_small (Λ : Lattice) (ρ : ℝ) :
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (y : Phys), ‖y‖ ≤ ρ → ∀ k, |toCoord (Λ.supercell l hl) y k| < 1/2 := by
  set c := ∑ k, ∑ j, |Λ.A⁻¹ k j|
  have hc : 0 ≤ c := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  obtain ⟨L0, hL0⟩ := exists_nat_gt (2 * c * |ρ|)
  filter_upwards [eventually_ge_atTop (max L0 1)] with l hl0
  intro hl y hy k
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast (le_of_max_le_right hl0)
  have hlL : (L0:ℝ) ≤ l := by exact_mod_cast (le_of_max_le_left hl0)
  have hlpos : (0:ℝ) < l := by linarith
  rw [toCoord_supercell_eq, abs_div, abs_of_pos hlpos, div_lt_iff₀ hlpos]
  have hk : (∑ j, |Λ.A⁻¹ k j|) ≤ c :=
    Finset.single_le_sum (f := fun k => ∑ j, |Λ.A⁻¹ k j|) (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      (Finset.mem_univ k)
  have hy' : ‖y‖ ≤ |ρ| := hy.trans (le_abs_self ρ)
  calc |toCoord Λ y k| ≤ (∑ j, |Λ.A⁻¹ k j|) * ‖y‖ := toCoord_coord_bound Λ y k
    _ ≤ c * |ρ| := mul_le_mul hk hy' (norm_nonneg _) hc
    _ < 1/2 * l := by linarith

/-- The base point of the centred reduced chart. -/
def relocChartBase : Fin 3 → ℝ := fun _ => -(1/2)

theorem hardyChartPosition_of_small (S : Lattice) (y : Phys) (hy : ∀ k, |toCoord S y k| < 1/2) :
    hardyChartPosition S relocChartBase (greenProjection S y) = y ∧
      y ∈ hardyChartRegion S relocChartBase := by
  have mem : ∀ k, toCoord S y k ∈ Set.Ioc (relocChartBase k) (relocChartBase k + 1) := fun k => by
    have := abs_lt.mp (hy k)
    simp only [relocChartBase, Set.mem_Ioc]; constructor <;> linarith
  refine ⟨?_, ⟨toCoord S y, mem, fromCoord_toCoord S y⟩⟩
  let e := UnitAddTorus.measurableEquivPiIoc relocChartBase
  have he : greenProjection S y = e.symm ⟨toCoord S y, mem⟩ := rfl
  unfold hardyChartPosition
  rw [he, e.apply_symm_apply]
  exact fromCoord_toCoord S y

/-! ## The Green function near the window -/

theorem cell_singleton_zero : μcell ({0} : Set Cell) = 0 := by
  have e : ({0} : Set Cell) = Set.univ.pi (fun _ => ({0} : Set UnitAddCircle)) := by
    ext θ; simp [funext_iff]
  rw [e]
  unfold μcell
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ 0) (measure_singleton _)

/-- **The supercell Green function on a fixed physical window.** Some
representative of every supercell Green function, equal to zero at the pole,
is the bare Coulomb kernel up to a constant independent of the supercell, on
every fixed physical ball. -/
theorem green_window_rep (Λ : Lattice) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) {H : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) H →
      ∃ g : Cell → ℝ, g =ᵐ[μcell] H ∧ ∀ z : Phys, ‖z‖ ≤ ρ →
        |g (greenProjection (Λ.supercell l hl) z) - ‖z‖⁻¹| ≤ C := by
  have hr := (greenInjectivityRadius_spec Λ).1
  set δ := greenInjectivityRadius Λ / 8 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨H0, hH0, -, -⟩ := periodicGreen_exists Λ
  obtain ⟨g0, C1, -, hsc⟩ := green_lower_scaled green_euclidean_regularity hH0 hδ (by linarith)
  obtain ⟨C, hC, -, hreg⟩ := g0.base_bounds hδ (by linarith)
  refine ⟨C, hC, ?_⟩
  obtain ⟨L0, hL0⟩ := exists_nat_gt (ρ / δ)
  filter_upwards [eventually_ge_atTop (max L0 1)] with l hl0
  intro hl H hH
  obtain ⟨h, hlift, -⟩ := hsc l hl hH
  let S := Λ.supercell l hl
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast (le_of_max_le_right hl0)
  have hlL : (L0:ℝ) ≤ l := by exact_mod_cast (le_of_max_le_left hl0)
  have hlpos : (0:ℝ) < l := by linarith
  have hlδ : ρ ≤ l * δ := by
    have := (div_lt_iff₀ hδ).mp hL0
    nlinarith
  have fit : ρ < greenInjectivityRadius S := by
    change ρ < greenInjectivityRadius (Λ.supercell l hl)
    rw [BlobBudget.window_supercell_injectivity]
    nlinarith
  refine ⟨fun θ => if θ = 0 then 0 else h.value θ, ?_, ?_⟩
  · have hne : ∀ᵐ θ ∂μcell, θ ∉ ({0} : Set Cell) := measure_eq_zero_iff_ae_notMem.mp cell_singleton_zero
    filter_upwards [hne, h.ae_eq] with θ h1 h2
    have h1' : θ ≠ 0 := h1
    simp [h1', h2]
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp [greenProjection_zero_reloc, hC]
    have hproj : greenProjection S z ≠ 0 := by
      intro h0
      obtain ⟨-, -, left, -⟩ := chartSection_spec S hρ fit
      have a1 := left z (mem_closedBall_zero_iff.mpr hz)
      have a2 := left 0 (mem_closedBall_self hρ)
      rw [h0] at a1
      rw [greenProjection_zero_reloc] at a2
      exact hz0 (a1.symm.trans a2)
    show |(if greenProjection S z = 0 then 0 else h.value (greenProjection S z)) - ‖z‖⁻¹| ≤ C
    rw [if_neg hproj]
    have hl1' := (hlift z hproj).1
    change |S.lift h.value z - ‖z‖⁻¹| ≤ C
    rw [hl1']
    set y : Phys := (l:ℝ)⁻¹ • z
    have hinv : 0 < (l:ℝ)⁻¹ := inv_pos.mpr hlpos
    have hy : ‖y‖ = (l:ℝ)⁻¹ * ‖z‖ := by simp [y, norm_smul, Real.norm_of_nonneg hinv.le]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hyp : 0 < ‖y‖ := by rw [hy]; positivity
    have hyδ : ‖y‖ ≤ δ := by
      rw [hy, inv_mul_le_iff₀ hlpos]; linarith
    have hb := hreg y hyp hyδ
    have key : (l:ℝ)⁻¹ * Λ.lift g0.value y - ‖z‖⁻¹ = (l:ℝ)⁻¹ * (Λ.lift g0.value y - ‖y‖⁻¹) := by
      rw [hy]; field_simp
    rw [key, abs_mul, abs_of_pos hinv]
    calc (l:ℝ)⁻¹ * |Λ.lift g0.value y - ‖y‖⁻¹| ≤ 1 * C :=
          mul_le_mul (inv_le_one_of_one_le₀ hl1) hb (abs_nonneg _) zero_le_one
      _ = C := one_mul C

/-! ## Replacing the representative inside the near-pair cost -/

theorem reloc_shift_qmp (S : Lattice) (a : Cell) :
    QuasiMeasurePreserving (fun x : Cell × Fin 2 => x.1 - a) (spaceSpinMeasure S) μcell := by
  have h : MeasurePreserving (fun p : Cell => p + -a) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_right _ _
  have hp : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  have p : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) μcell :=
    ⟨measurable_fst.aemeasurable, hp.absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  simpa only [sub_eq_add_neg, Function.comp_def] using h.quasiMeasurePreserving.comp p

theorem reloc_pair_qmp (S : Lattice) {N : ℕ} (i j : Fin N) (hne : j ≠ i) :
    QuasiMeasurePreserving (fun x : Fin N → Cell × Fin 2 => (x i).1 - (x j).1)
      (fermionConfigMeasure S N) μcell := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    let f := fun t : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => t.1.1 - (t.2 k).1
    have hf : QuasiMeasurePreserving f ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) μcell :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y => reloc_shift_qmp S (y k).1)
    exact hf.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) i).quasiMeasurePreserving

theorem relocNearCost_congr (S : Lattice) {N : ℕ} {G g : Cell → ℝ} (hGg : G =ᵐ[μcell] g)
    (U E K : Set Cell) (ε : ℝ) (c : Cell → ℝ) (x₀ : Tag) :
    relocPieceCostAll (N := N) (relocNearPiece G U) E K ε c x₀ =ᵐ[fermionConfigMeasure S N]
      relocPieceCostAll (relocNearPiece g U) E K ε c x₀ := by
  cases N with
  | zero => exact ae_of_all _ (fun _ => rfl)
  | succ n =>
    have h1 (j : Fin (n+1)) : ∀ᵐ q ∂fermionConfigMeasure S (n+1), G ((q j).1 - x₀.1) = g ((q j).1 - x₀.1) :=
      ((reloc_shift_qmp S x₀.1).comp
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => spaceSpinMeasure S) j)).ae_eq_comp hGg
    have h2 (j k : Fin (n+1)) : ∀ᵐ q ∂fermionConfigMeasure S (n+1), k ≠ j →
        G ((q j).1 - (q k).1) = g ((q j).1 - (q k).1) := by
      by_cases hjk : k = j
      · exact ae_of_all _ (fun _ h => (h hjk).elim)
      · exact ((reloc_pair_qmp S j k hjk).ae_eq_comp hGg).mono (fun q hq _ => hq)
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 (fun j => ae_all_iff.2 (h2 j))] with q hq1 hq2
    change ∑ i : Fin (n+1), relocPieceTerm (relocNearPiece G U n) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) =
      ∑ i : Fin (n+1), relocPieceTerm (relocNearPiece g U n) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hP : relocWindowPair G U x₀ ((q ∘ Equiv.swap 0 i) 0) ((q ∘ Equiv.swap 0 i) ∘ Fin.succ) =
        relocWindowPair g U x₀ ((q ∘ Equiv.swap 0 i) 0) ((q ∘ Equiv.swap 0 i) ∘ Fin.succ) := by
      unfold relocWindowPair
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hi0 : (q ∘ Equiv.swap 0 i) 0 = q i := by simp
      rw [hi0]
      change U.indicator (fun θ => G (θ - x₀.1) - G (θ - (q i).1)) (q (Equiv.swap 0 i k.succ)).1 =
        U.indicator (fun θ => g (θ - x₀.1) - g (θ - (q i).1)) (q (Equiv.swap 0 i k.succ)).1
      have hne : i ≠ Equiv.swap 0 i k.succ := by
        intro h
        have : Equiv.swap (0 : Fin (n+1)) i k.succ = Equiv.swap 0 i 0 := by
          rw [Equiv.swap_apply_left]; exact h.symm
        exact Fin.succ_ne_zero k ((Equiv.swap 0 i).injective this)
      by_cases hm : (q (Equiv.swap 0 i k.succ)).1 ∈ U
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hq1, hq2 _ _ hne]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
    unfold relocPieceTerm relocNearPiece
    rw [hP]

/-! ## The collar plateau on the near window -/

theorem collarBump_window_pos {R : ℝ} (hR : 0 < R) :
    ∃ δc : ℝ, 0 < δc ∧ ∀ y ∈ closedBall (0:Phys) (7/2*R), δc ≤ collarBump (mul_pos two_pos hR) y := by
  obtain ⟨y0, hy0, hmin⟩ := (isCompact_closedBall (0:Phys) (7/2*R)).exists_isMinOn
    ⟨0, mem_closedBall_self (by positivity)⟩ (collarBump (mul_pos two_pos hR)).continuous.continuousOn
  refine ⟨collarBump (mul_pos two_pos hR) y0, ?_, fun y hy => hmin hy⟩
  apply (collarBump (mul_pos two_pos hR)).pos_of_mem_ball
  have : ‖y0‖ ≤ 7/2*R := mem_closedBall_zero_iff.mp hy0
  rw [mem_ball_zero_iff]
  change ‖y0‖ < 2*(2*R)
  linarith

/-! ## The near-pair piece -/

set_option maxHeartbeats 1000000 in
/-- **The near electron-pair piece of the collar relocation cost.** Its
canonical expectation is bounded uniformly in the supercell, from the inputs of
the supercell-uniform local kinetic budget (`NewtonEnclosedMassLaw`; the Poisson
and Weyl inputs are proved). -/
theorem collarNearPairCost_of_budget {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (hN : NewtonEnclosedMassLaw) : CollarNearPairCost Λ M β := by
  intro R hR ε hε
  obtain ⟨δc, hδc, hplat⟩ := collarBump_window_pos hR
  set δ := δc^4 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨Cg, hCg, egreen⟩ := green_window_rep Λ (ρ := 7*R) (by positivity)
  let χb : ContDiffBump (0:Phys) := ⟨7/2*R, 15/4*R, by positivity, by linarith⟩
  have hχt : tsupport (χb : Phys → ℝ) = closedBall 0 (15/4*R) := χb.tsupport_eq
  obtain ⟨Cb, hCb, budget⟩ := gibbs_local_kinetic_budget M hβ hN euclidean_newton_poisson
    euclidean_harmonic_weyl (R := 4*R) (by positivity) (χ := χb) χb.contDiff
    (by rw [hχt]; exact closedBall_subset_closedBall (by linarith))
    (U := closedBall 0 (7/2*R)) (closedBall_subset_closedBall (by linarith))
  set ε' := ε*δ with hε'def
  have hε' : 0 < ε' := by positivity
  set A := 1 + 48/(2*ε')^3 with hAdef
  set err := 8 * Cg^2 * (24 * Real.exp (2*ε*δ) / (2*ε*δ)^4) with herrdef
  set Ktot := 2*(4*(8*A))*Cb + err with hKdef
  have hA : 0 ≤ A := by positivity
  have herr : 0 ≤ err := by positivity
  have hKt : 0 ≤ Ktot := by positivity
  refine ⟨Real.sqrt Ktot, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [egreen, eventually_chart_fits Λ (R := R), eventually_coord_small Λ (4*R)] with
    l hgl fitl smalll
  intro hl B
  have fit := fitl hl
  have small := smalll hl
  let S := Λ.supercell l hl
  obtain ⟨g, hgB, hgb⟩ := hgl hl B.green_eq
  have hgG : evenGreen B.green_eq =ᵐ[μcell] g := (evenGreen_ae B.green_eq).trans hgB.symm
  set b := relocChartBase
  set pos := hardyChartPosition S b with hposdef
  have hpos (y : Phys) (hy : ‖y‖ ≤ 4*R) : pos (greenProjection S y) = y :=
    (hardyChartPosition_of_small S y (small y hy)).1
  have hregion (y : Phys) (hy : ‖y‖ ≤ 4*R) : y ∈ hardyChartRegion S b :=
    (hardyChartPosition_of_small S y (small y hy)).2
  have hproj (θ : Cell) : greenProjection S (pos θ) = θ := hardyChartPosition_project S b θ
  have hpm : Measurable pos := (measurePreserving_hardyChartPosition S b).measurable
  set U := collarNearWindow S R with hUdef
  set E := greenProjection S '' closedBall 0 R with hEdef
  set Kc := greenProjection S '' closedBall 0 (3*R) with hKcdef
  set U' := closedBall (0:Phys) (7/2*R) with hU'def
  set K' := closedBall (0:Phys) (3*R) with hK'def
  have hmem (r : ℝ) (hr : r ≤ 4*R) (θ : Cell) :
      θ ∈ greenProjection S '' closedBall 0 r ↔ pos θ ∈ closedBall 0 r := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hpos y ((mem_closedBall_zero_iff.mp hy).trans hr)]; exact hy
    · intro h; exact ⟨pos θ, h, hproj θ⟩
  have hnorm (r : ℝ) (hr : r ≤ 4*R) (θ : Cell) (hθ : θ ∈ greenProjection S '' closedBall 0 r) :
      ‖pos θ‖ ≤ r := mem_closedBall_zero_iff.mp ((hmem r hr θ).mp hθ)
  -- the collar profile
  set c := collarField S (mul_pos two_pos hR) with hcdef
  obtain ⟨cb, cval, -⟩ := collarField_spec S (mul_pos two_pos hR) (by linarith)
  have hcm : Measurable c := (continuous_of_isSmoothCell (collarField_smooth S _)).measurable
  have hcwin (y : Phys) (hy : y ∈ U') : δc ≤ c (greenProjection S y) := by
    exact (hplat y hy).trans_eq (cval y (closedBall_subset_closedBall (by linarith) hy)).symm
  have hcU : ∀ θ ∈ U, δ ≤ c θ ^ 4 := by
    intro θ hθ
    have hθ' := (hmem (7/2*R) (by linarith) θ).mp hθ
    have h1 := hcwin (pos θ) hθ'
    rw [hproj] at h1
    exact pow_le_pow_left₀ hδc.le h1 4
  let h : Phys → ℝ := fun X => min 1 (c (greenProjection S X) / δc)
  have hhm : Measurable h :=
    measurable_const.min ((hcm.comp (measurable_greenProjection S)).div_const δc)
  have hh : ∀ θ, δ * h (pos θ) ^ 4 ≤ c θ ^ 4 := by
    intro θ
    simp only [h, hproj]
    have hc0 : 0 ≤ c θ := (cb θ).1
    have ht0 : 0 ≤ c θ / δc := div_nonneg hc0 hδc.le
    have hmin0 : 0 ≤ min 1 (c θ / δc) := le_min zero_le_one ht0
    have h4 : (min 1 (c θ / δc))^4 ≤ (c θ / δc)^4 := pow_le_pow_left₀ hmin0 (min_le_right _ _) 4
    calc δ * (min 1 (c θ / δc))^4 ≤ δc^4 * (c θ / δc)^4 := mul_le_mul_of_nonneg_left h4 hδ.le
      _ = c θ ^ 4 := by rw [div_pow]; field_simp
  have hplateau : ∀ y ∈ U', h y = 1 := by
    intro y hy
    simp only [h]
    apply min_eq_left
    rw [le_div_iff₀ hδc, one_mul]
    exact hcwin y hy
  -- sets
  have hKU : Kc ⊆ U := Set.image_mono (closedBall_subset_closedBall (by linarith))
  have hEU : E ⊆ U := Set.image_mono (closedBall_subset_closedBall (by linarith))
  have hEK : ∀ θ ∈ E, pos θ ∈ K' := fun θ hθ =>
    closedBall_subset_closedBall (by linarith) ((hmem R (by linarith) θ).mp hθ)
  have hU : ∀ θ, θ ∈ U ↔ pos θ ∈ U' := hmem (7/2*R) (by linarith)
  refine ae_of_all _ (fun x₀ hx₀ => ?_)
  obtain ⟨X₀, hX₀, hX₀eq⟩ := hx₀
  have hX₀n : ‖X₀‖ < 3*R := mem_ball_zero_iff.mp hX₀
  have hposx : pos x₀.1 = X₀ := by rw [← hX₀eq]; exact hpos X₀ (by linarith)
  -- the kernel bounds
  have hdiff (θ θ' : Cell) (r r' : ℝ) (hr : r ≤ 4*R) (hr' : r' ≤ 4*R) (hrr : r + r' ≤ 7*R)
      (hθ : ‖pos θ‖ ≤ r) (hθ' : ‖pos θ'‖ ≤ r') :
      |g (θ - θ') - ‖pos θ - pos θ'‖⁻¹| ≤ Cg := by
    have e : θ - θ' = greenProjection S (pos θ - pos θ') := by
      rw [greenProjection_sub_reloc, hproj, hproj]
    rw [e]
    exact hgb _ ((norm_sub_le _ _).trans (by linarith))
  have hg₀ : ∀ θ ∈ U, |g (θ - x₀.1) - ‖pos θ - pos x₀.1‖⁻¹| ≤ Cg := fun θ hθ =>
    hdiff θ x₀.1 (7/2*R) (3*R) (by linarith) (by linarith) (by linarith)
      (hnorm _ (by linarith) θ hθ) (by rw [hposx]; linarith)
  have hg₁ : ∀ θ ∈ U, ∀ θ' ∈ E, |g (θ - θ') - ‖pos θ - pos θ'‖⁻¹| ≤ Cg := fun θ hθ θ' hθ' =>
    hdiff θ θ' (7/2*R) R (by linarith) (by linarith) (by linarith)
      (hnorm _ (by linarith) θ hθ) (hnorm _ (by linarith) θ' hθ')
  -- the Hardy expectation
  have hχD : tsupport (χb : Phys → ℝ) ⊆ hardyChartRegion S b := by
    rw [hχt]; intro y hy; exact hregion y ((mem_closedBall_zero_iff.mp hy).trans (by linarith))
  have hUD : U' ⊆ hardyChartRegion S b := fun y hy =>
    hregion y ((mem_closedBall_zero_iff.mp hy).trans (by linarith))
  have hone : ∀ y ∈ U', χb y = 1 := fun y hy => χb.one_of_mem_closedBall hy
  have hx₀K : pos x₀.1 ∈ K' := by rw [hposx]; exact mem_closedBall_zero_iff.mpr hX₀n.le
  have hQ := budget l hl B b
  have hexp := B.nearCoulombCost_expectation b measurableSet_closedBall measurableSet_closedBall
    (closedBall_subset_closedBall (by linarith)) hUD χb.contDiff χb.hasCompactSupport hχD hone hhm
    hplateau hε' hx₀K
  dsimp only at hexp
  have hexp' := hexp (lt_of_le_of_lt hQ ENNReal.ofReal_lt_top)
  -- integrate
  let F : SectorConfig (M.q*l^3) → ℝ≥0∞ := fun q => nearCoulombCost ε' h K' U' (pos x₀.1) (fun j => pos (q j).1)
  have hFm : Measurable F := nearCoulombCost_measurable hhm measurableSet_closedBall
    measurableSet_closedBall _ (fun i => hpm.comp (measurable_fst.comp (measurable_pi_apply i)))
  calc (∫⁻ q, collarPieceCost M B hR ε (relocNearPiece (evenGreen B.green_eq) U) x₀ q ∂B.configurationLaw)
      = ∫⁻ q, relocPieceCostAll (relocNearPiece g U) E Kc ε c x₀ q ∂B.configurationLaw :=
        lintegral_congr_ae (B.configurationLaw_ac.ae_le (relocNearCost_congr S hgG U E Kc ε c x₀))
    _ ≤ ∫⁻ q, (2 * F q + ENNReal.ofReal err) ∂B.configurationLaw :=
        lintegral_mono (fun q => near_cost_pointwise pos U E Kc U' K' hEK hKU hEU hU g x₀ hg₀ hg₁ c hδ
          hcU h hh hε q)
    _ = 2 * (∫⁻ q, F q ∂B.configurationLaw) + ENNReal.ofReal err := by
        rw [lintegral_add_left (hFm.const_mul 2), lintegral_const_mul _ hFm, lintegral_const,
          measure_univ, mul_one]
    _ ≤ 2 * (4 * (8 * ENNReal.ofReal A) * ENNReal.ofReal Cb) + ENNReal.ofReal err := by
        gcongr
        exact hexp'.trans (by gcongr)
    _ = ENNReal.ofReal Ktot := by
        rw [hKdef, ENNReal.ofReal_add (by positivity) herr, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_ofNat, mul_assoc]
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
        simp only [ENNReal.ofReal_ofNat, mul_assoc]
    _ = ENNReal.ofReal (Real.sqrt Ktot ^ 2) := by rw [Real.sq_sqrt hKt]

end ThermalCrystals.PhysicalBoundary

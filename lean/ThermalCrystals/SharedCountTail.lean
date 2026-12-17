import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Superlinear exponential tails of a finite-volume particle count

The upper count transition in the radial comparison is supported on the enlarged
count event. Both count terms can therefore be iterated toward the *same larger*
threshold. The particle cap is used before taking a supremum over volumes.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace ThermalCrystals

/-- The prefactor is uniform in the terminal particle number and in the function
`P` (typically a supremum over centers of one finite-volume count law). The
power of the forcing term and its rate both survive the iteration. -/
theorem finiteVolume_superlinear_count_tail {s scale M C B c K₀ : ℝ}
    (hs : 1 ≤ s) (hscale : 1 < scale) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ D > (0 : ℝ), ∀ (N : ℕ) (P : ℝ → ℝ),
      (∀ K ≥ 0, P K ∈ Icc 0 1) →
      (∀ K > (N : ℝ), P K = 0) →
      (∀ K ≥ K₀, P K ≤ M * (1 + C / K ^ (3 : ℕ)) * P (scale * K) +
        B * Real.exp (-c * K ^ s)) →
      ∀ K ≥ 0, P K ≤ D * Real.exp (-c * K ^ s) := by
  let A := M * (1 + C)
  let gap := c * (scale ^ s - 1)
  have hg : 0 < gap := mul_pos hc (sub_pos.mpr (Real.one_lt_rpow hscale (by linarith)))
  let T := max (max 1 K₀) (2 * A / gap)
  have hT : 1 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTK : K₀ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨max (2 * B) (Real.exp (c * T ^ s)),
    (Real.exp_pos _).trans_le (le_max_right _ _), ?_⟩
  intro N P range terminal step
  have contraction (K : ℝ) (hKT : T ≤ K) :
      2 * A * Real.exp (-c * (scale * K) ^ s) ≤ Real.exp (-c * K ^ s) := by
    have hK := hT.trans hKT
    have hpower : K ≤ K ^ s := by
      simpa using Real.rpow_le_rpow_of_exponent_le hK hs
    have hbig : 2 * A ≤ gap * K ^ s := by
      have h := (div_le_iff₀ hg).mp ((le_max_right _ _).trans (hKT.trans hpower))
      linarith
    have he : 2 * A ≤ Real.exp (gap * K ^ s) :=
      hbig.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ ≤ Real.exp (gap * K ^ s) * Real.exp (-c * (scale * K) ^ s) :=
        mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, Real.mul_rpow (by linarith : 0 ≤ scale) (by linarith : 0 ≤ K)]
        congr 1
        dsimp [gap]
        ring
  have iter (j : ℕ) (K : ℝ) (hKT : T ≤ K) (hj : (N : ℝ) < scale ^ j * K) :
      P K ≤ 2 * B * Real.exp (-c * K ^ s) := by
    induction j generalizing K with
    | zero =>
      rw [terminal K (by simpa using hj)]
      positivity
    | succ j ih =>
      have hK := hT.trans hKT
      have hsmall : C / K ^ (3 : ℕ) ≤ C :=
        div_le_self hC (one_le_pow₀ hK)
      have hnext : T ≤ scale * K :=
        hKT.trans (le_mul_of_one_le_left (by linarith) hscale.le)
      have hrec := ih (scale * K) hnext (by simpa [pow_succ, mul_assoc] using hj)
      have hpos : 0 ≤ P (scale * K) := (range _ (by linarith)).1
      have hfirst : M * (1 + C / K ^ (3 : ℕ)) * P (scale * K) ≤
          A * (2 * B * Real.exp (-c * (scale * K) ^ s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hM) hrec hpos
          (mul_nonneg hM (by linarith))
      have hpaid := mul_le_mul_of_nonneg_left (contraction K hKT) hB
      linarith only [step K (hTK.trans hKT), hfirst, hpaid]
  intro K hK
  by_cases hKT : T ≤ K
  · have hKpos : 0 < K := zero_lt_one.trans_le (hT.trans hKT)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((N : ℝ) / K) hscale
    exact (iter j K hKT ((div_lt_iff₀ hKpos).mp hj)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · have hsmall := Real.rpow_le_rpow hK (le_of_not_ge hKT) (zero_le_one.trans hs)
    calc
      P K ≤ 1 := (range K hK).2
      _ ≤ Real.exp (c * T ^ s) * Real.exp (-c * K ^ s) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- Summing the masses of the individual integer counts gives a uniform
superlinear exponential moment, with half of the tail rate. The particle cap
is only needed to express the integral as a finite sum. -/
theorem count_exp_moment_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) (hX : Measurable X)
    (N : ℕ) (hN : ∀ x, X x ≤ N) {s c D : ℝ} (hs : 1 ≤ s) (hc : 0 < c)
    (hD : 0 ≤ D)
    (tail : ∀ n : ℕ, μ.real {x | n ≤ X x} ≤ D * Real.exp (-c * (n : ℝ) ^ s)) :
    (∫ x, Real.exp ((c / 2) * (X x : ℝ) ^ s) ∂μ) ≤ D / (1 - Real.exp (-c / 2)) := by
  classical
  let w (n : ℕ) := Real.exp ((c / 2) * (n : ℝ) ^ s)
  let atom (n : ℕ) := {x | X x = n}
  have measurableAtom (n : ℕ) : MeasurableSet (atom n) := measurableSet_eq_fun hX measurable_const
  have split (x : Ω) : w (X x) = ∑ n ∈ Finset.range (N + 1),
      (atom n).indicator (fun _ => w n) x := by
    simp [atom, Set.indicator, Finset.mem_range, Nat.lt_succ_of_le (hN x)]
  have atomBound (n : ℕ) :
      μ.real (atom n) * w n ≤ D * Real.exp (-c / 2) ^ n := by
    have mass := (measureReal_mono (μ := μ) (show atom n ⊆ {x | n ≤ X x} from
      fun x hx => le_of_eq (Eq.symm hx))).trans (tail n)
    have order : (n : ℝ) ≤ (n : ℝ) ^ s := by
      cases n with
      | zero => simp [Real.zero_rpow (by linarith : s ≠ 0)]
      | succ n =>
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ ((n + 1 : ℕ) : ℝ)) hs
    calc
      _ ≤ (D * Real.exp (-c * (n : ℝ) ^ s)) * w n :=
        mul_le_mul_of_nonneg_right mass (Real.exp_nonneg _)
      _ = D * Real.exp ((-c / 2) * (n : ℝ) ^ s) := by
        dsimp only [w]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ D * Real.exp (-c / 2) ^ n := by
        rw [← Real.exp_nat_mul]
        apply mul_le_mul_of_nonneg_left _ hD
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonpos_left order (show -c / 2 ≤ 0 by linarith)]
  change (∫ x, w (X x) ∂μ) ≤ _
  simp_rw [split]
  rw [integral_finsetSum _ fun n _ => (integrable_const (w n)).indicator (measurableAtom n)]
  simp only [integral_indicator (measurableAtom _), setIntegral_const, smul_eq_mul]
  calc
    _ ≤ ∑ n ∈ Finset.range (N + 1), D * Real.exp (-c / 2) ^ n :=
      Finset.sum_le_sum fun n _ => atomBound n
    _ = D * ∑ n ∈ Finset.range (N + 1), Real.exp (-c / 2) ^ n := by rw [Finset.mul_sum]
    _ ≤ D / (1 - Real.exp (-c / 2)) := by
      let a := Real.exp (-c / 2)
      have ha : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have geom := (summable_geometric_of_lt_one (Real.exp_nonneg _) ha).sum_le_tsum
        (Finset.range (N + 1)) (fun n _ => pow_nonneg (Real.exp_nonneg _) n)
      rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) ha] at geom
      simpa [a, div_eq_mul_inv] using mul_le_mul_of_nonneg_left geom hD

/-- The cover may overlap and all counts are measured under the same law. -/
private theorem finite_cover_count_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : ℕ} (hm : 0 < m)
    (Y : Ω → ℝ) (X : Fin m → Ω → ℝ) {K P : ℝ}
    (cover : ∀ x, Y x ≤ ∑ j, X j x) (tails : ∀ j, μ.real {x | K ≤ X j x} ≤ P) :
    μ.real {x | (m : ℝ) * K ≤ Y x} ≤ (m : ℝ) * P := by
  let event (j : Fin m) := {x | K ≤ X j x}
  have inclusion : {x | (m : ℝ) * K ≤ Y x} ⊆ ⋃ j, event j := by
    intro x hx
    rw [mem_iUnion]
    by_contra! none
    have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun j _ =>
        show X j x < K from lt_of_not_ge (none j))
    exact (not_lt_of_ge (hx.trans (cover x))) (by simpa [nsmul_eq_mul] using hsum)
  calc
    _ ≤ μ.real (⋃ j, event j) := measureReal_mono inclusion
    _ ≤ ∑ j, μ.real (event j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin m, P := Finset.sum_le_sum fun j _ => tails j
    _ = _ := by simp [nsmul_eq_mul]

/-- A local upper-transition estimate on a single capped event suffices for an
exponential moment on every covered patch. The outer statistic can be smooth.
It is majorized by the counts on a finite cover. The coefficient `D` is chosen
before the probability space, the center set, the supercell, and the particle cap. -/
theorem local_count_exp_moment_of_upper_transition {s scale C B c K₀ : ℝ} {m : ℕ}
    (hm : 0 < m) (hs : 1 ≤ s) (hscale : 1 < scale) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hc : 0 < c) (hK₀ : 0 < K₀) :
    ∃ D > (0 : ℝ), ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Nonempty ι]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℕ) (outer : ι → Ω → ℝ)
      (N : ℕ), (∀ z, Measurable (X z)) → (∀ z x, X z x ≤ N) →
      (∀ z, ∃ cover : Fin m → ι, ∀ x, outer z x ≤ ∑ j, (X (cover j) x : ℝ)) →
      (∀ z K, K₀ ≤ K →
        μ.real {x | K ≤ (X z x : ℝ) ∧ outer z x ≤ (m : ℝ) * (scale * K)} ≤
          C / K ^ (3 : ℕ) * μ.real {x | (m : ℝ) * (scale * K) ≤ outer z x} +
            B * Real.exp (-c * K ^ s)) →
      ∀ z, (∀ K ≥ 0, μ.real {x | K ≤ (X z x : ℝ)} ≤ D * Real.exp (-c * K ^ s)) ∧
        (∫ x, Real.exp ((c / 2) * (X z x : ℝ) ^ s) ∂μ) ≤ D / (1 - Real.exp (-c / 2)) := by
  obtain ⟨D, hD, iteration⟩ := finiteVolume_superlinear_count_tail hs hscale
    (Nat.cast_nonneg m) hC hB hc (K₀ := K₀)
  refine ⟨D, hD, ?_⟩
  intro Ω ι instΩ instι μ instμ X outer N hX cap cover gate
  classical
  let tail (z : ι) (K : ℝ) := μ.real {x | K ≤ (X z x : ℝ)}
  let P (K : ℝ) := ⨆ z, tail z K
  have bdd (K : ℝ) : BddAbove (Set.range (fun z => tail z K)) :=
    ⟨1, by rintro _ ⟨z,rfl⟩; exact measureReal_le_one⟩
  have below (z : ι) (K : ℝ) : tail z K ≤ P K := le_ciSup (bdd K) z
  have prob (K : ℝ) : P K ∈ Icc 0 1 :=
    ⟨measureReal_nonneg.trans (below (Classical.choice instι) K),
      ciSup_le fun _ => measureReal_le_one⟩
  have empty (K : ℝ) (h : (N : ℝ) < K) : P K = 0 := by
    apply le_antisymm _ (prob K).1
    apply ciSup_le
    intro z
    have e : {x | K ≤ (X z x : ℝ)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h.not_ge (hx.trans (by exact_mod_cast cap z x))
    simp [tail, e]
  have big (z : ι) (K : ℝ) :
      μ.real {x | (m : ℝ) * (scale * K) ≤ outer z x} ≤ (m : ℝ) * P (scale * K) := by
    obtain ⟨centers, bound⟩ := cover z
    exact finite_cover_count_event μ hm (outer z) (fun j x => X (centers j) x)
      bound (fun j => below (centers j) (scale * K))
  have result := iteration N P (fun K _ => prob K) empty (by
    intro K hK
    apply ciSup_le
    intro z
    let high := {x | (m : ℝ) * (scale * K) ≤ outer z x}
    let good := {x | K ≤ (X z x : ℝ) ∧ outer z x ≤ (m : ℝ) * (scale * K)}
    have incl : {x | K ≤ (X z x : ℝ)} ⊆ high ∪ good := by
      intro x hx
      exact (le_total ((m : ℝ) * (scale * K)) (outer z x)).imp_right fun h => ⟨hx, h⟩
    have hcoef : 0 ≤ 1 + C / K ^ (3 : ℕ) := by
      have := hK₀.trans_le hK
      positivity
    calc
      tail z K ≤ μ.real high + μ.real good := (measureReal_mono incl).trans (measureReal_union_le _ _)
      _ ≤ (1 + C / K ^ (3 : ℕ)) * μ.real high + B * Real.exp (-c * K ^ s) := by
        have h := gate z K hK
        dsimp [high, good]
        linarith only [h]
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (big z K) hcoef
        dsimp [high]
        linarith only [this])
  intro z
  have hz (K : ℝ) (hK : 0 ≤ K) := (below z K).trans (result K hK)
  refine ⟨hz, count_exp_moment_of_tail μ (X z) (hX z) N (cap z) hs hc hD.le ?_⟩
  intro n
  simpa [tail] using hz n (Nat.cast_nonneg n)

/-- A translation of one physical finite cover works for every supercell,
including across a torus seam. Overlap and a noninjective projection can only
enlarge the sum of the small-ball counts. -/
theorem projected_ball_tag_cover {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ (m : ℕ) (_ : 0 < m) (offset : Fin m → E), ∀ {Y : Type*} (π : E → Y)
      (z : E) {N : ℕ} (y : Fin N → Y),
      (Finset.univ.filter (fun i => y i ∈ π '' Metric.closedBall z R)).card ≤
        ∑ j, (Finset.univ.filter (fun i => y i ∈ π '' Metric.closedBall (z + offset j) r)).card := by
  classical
  obtain ⟨t, cover⟩ := (isCompact_closedBall (0 : E) R).elim_finite_subcover
    (fun x : E => Metric.ball x r) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  have ht : t.Nonempty := by
    obtain ⟨v, hv, _⟩ := mem_iUnion₂.mp (cover (Metric.mem_closedBall_self hR))
    exact ⟨v, hv⟩
  have : Nonempty (↥t) := ⟨⟨ht.choose, ht.choose_spec⟩⟩
  let e := Fintype.equivFin (↥t)
  refine ⟨Fintype.card (↥t), Fintype.card_pos, fun j => (e.symm j).val, ?_⟩
  intro Y π z N y
  let small (j : Fin (Fintype.card (↥t))) :=
    Finset.univ.filter (fun i => y i ∈ π '' Metric.closedBall (z + (e.symm j).val) r)
  apply (Finset.card_le_card (t := Finset.univ.biUnion small) _).trans Finset.card_biUnion_le
  intro i hi
  obtain ⟨x, hx, hy⟩ := (Finset.mem_filter.mp hi).2
  have shifted : x - z ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hx
  obtain ⟨v, hvt, hv⟩ := mem_iUnion₂.mp (cover shifted)
  let j := e ⟨v, hvt⟩
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, x, ?_, hy⟩⟩
  change dist x (z + ((e.symm (e ⟨v, hvt⟩)).val)) ≤ r
  rw [e.symm_apply_apply, dist_eq_norm]
  exact (show ‖x - (z + v)‖ < r by simpa [dist_eq_norm, sub_add_eq_sub_sub] using hv).le

end ThermalCrystals

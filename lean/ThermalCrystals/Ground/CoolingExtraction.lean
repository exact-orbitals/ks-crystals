module

public import ThermalCrystals.PrescribedDensityInverse
public import ThermalCrystals.PrescribedDensityRepresentedResidual
public import ThermalCrystals.WeakCompact
public import ThermalCrystals.SpectralLimitCompactness

/-!
# The weak limit of the potentials as the temperature tends to zero

Let `n ≥ m > 0` be a continuous density with `Δn = g` in `L²`.

* `cooling_thermal_inverse`: at every inverse temperature `β` there is a potential `v` in `L²`
  that represents `n` at chemical potential zero, and `v - g / (4 n)` is in `L³`.
* `CoolingBound`: for large `β` these potentials are bounded in `L²`, and the
  differences `v - g / (4 n)` are bounded in `L³`.
* `cooling_residual_limit`: a subsequence of such potentials converges weakly in `L²` to a
  potential `w`, and `w - g / (4 n)` is in `L³`.
* `cooling_potential_limit`: the two statements together, for `β → ∞`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

local notation "V" => Lp ℝ 2 μcell

/-- At every inverse temperature `β` a continuous density `n ≥ m > 0` with `Δn = g` in `L²` is
represented by a potential `v` in `L²` at chemical potential zero, and `v - g / (4 n)` is in `L³`.
-/
theorem cooling_thermal_inverse (A : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g)
    (hg : MemLp g 2 μcell) {β : ℝ} (hβ : 0 < β) :
    ∃ v : V, Nonempty (BlochFDRep A β 0 v n) ∧
      MemLp (fun x => v x - g x / (4 * n x)) 3 μcell := by
  let d : C(Cell, ℝ) := ⟨n, hn⟩
  let G : V := hg.toLp g
  have hG : (G : Cell → ℝ) =ᵐ[μcell] g := hg.coeFn_toLp
  have lapG : IsLaplacian A d G := by
    refine ⟨lap.1, (Lp.memLp G).integrable (by norm_num), fun k => ?_⟩
    exact (Hydrodynamic.mode_congr hG k).trans (lap.2.2 k)
  obtain ⟨v, ⟨B⟩⟩ := PrescribedDensity.direct_continuum_inverse A hβ d G lapG hm floor
  exact ⟨v, ⟨B⟩, PrescribedDensity.represented_cubic_residual hβ B lap hm (.of_forall floor)⟩

/-- The bound that is uniform in the temperature: for all `β ≥ β₀`, every potential `v` that
represents `n` at inverse temperature `β` and chemical potential zero lies in one ball of `L²`,
and `v - g / (4 n)` lies in one ball of `L³`. -/
def CoolingBound (A : Lattice) (n g : Cell → ℝ) : Prop :=
  ∃ β₀ > (0 : ℝ), ∃ W C : ℝ, ∀ {β : ℝ}, β₀ ≤ β → ∀ v : V, BlochFDRep A β 0 v n →
    eLpNorm (v : Cell → ℝ) 2 μcell ≤ ENNReal.ofReal W ∧
      eLpNorm (fun x => v x - g x / (4 * n x)) 3 μcell ≤ ENNReal.ofReal C

private theorem ofReal_two : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
private theorem ofReal_three : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num

/-- Two integrable functions with the same integrals against all L² tests agree a.e. -/
private theorem ae_eq_of_l2_tests {f h : Cell → ℝ} (hf : Integrable f μcell)
    (hh : Integrable h μcell)
    (heq : ∀ u : Cell → ℝ, MemLp u ∞ μcell → ∫ x, f x * u x ∂μcell = ∫ x, h x * u x ∂μcell) :
    f =ᵐ[μcell] h := by
  refine hf.ae_eq_of_forall_setIntegral_eq _ _ hh fun s hs _ => ?_
  have hu : MemLp (s.indicator fun _ : Cell => (1 : ℝ)) ∞ μcell :=
    (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have key (r : Cell → ℝ) : ∫ x, r x * s.indicator (fun _ => (1 : ℝ)) x ∂μcell =
      ∫ x in s, r x ∂μcell := by
    rw [← integral_indicator hs]
    congr 1
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [← key f, ← key h]
  exact heq _ hu

/-- If the potentials `v j` are bounded in `L²` and the differences `v j - g / (4 n)` are bounded
in `L³`, then a subsequence converges weakly in `L²` to a potential `w` with `w - g / (4 n)` in
`L³`. -/
theorem cooling_residual_limit {n g : Cell → ℝ} (hn : AEStronglyMeasurable n μcell)
    {m : ℝ} (hm : 0 < m) (floor : ∀ᵐ x ∂μcell, m ≤ n x) (hg : MemLp g 2 μcell)
    {W C : ℝ} (v : ℕ → Cell → ℝ) (hv : ∀ j, MemLp (v j) 2 μcell)
    (hW : ∀ j, eLpNorm (v j) 2 μcell ≤ ENNReal.ofReal W)
    (hres : ∀ j, MemLp (fun x => v j x - g x / (4 * n x)) 3 μcell)
    (hC : ∀ j, eLpNorm (fun x => v j x - g x / (4 * n x)) 3 μcell ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (w : Cell → ℝ), StrictMono φ ∧ MemLp w 2 μcell ∧
      MemLp (fun x => w x - g x / (4 * n x)) 3 μcell ∧
      ∀ f : Cell → ℝ, MemLp f 2 μcell →
        Tendsto (fun j => ∫ x, v (φ j) x * f x ∂μcell) atTop (𝓝 (∫ x, w x * f x ∂μcell)) := by
  let s : Cell → ℝ := fun x => g x / (4 * n x)
  have hs : MemLp s 2 μcell := SpectralLimit.singular_part_memLp hg hn hm floor
  obtain ⟨φ₁, w, hφ₁, hw, -, hwlim⟩ := weak_subseq (r := 2) (K := W) (by norm_num)
    (fun j => by rw [ofReal_two]; exact hv j) (fun j => by rw [ofReal_two]; exact hW j)
  have hw2 : MemLp w 2 μcell := by simpa using hw
  have htest2 : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 := by norm_num
  obtain ⟨φ₂, b, hφ₂, hb, -, hblim⟩ := weak_subseq (r := 3) (K := C) (by norm_num)
    (f := fun j x => v (φ₁ j) x - s x)
    (fun j => by rw [ofReal_three]; exact hres (φ₁ j))
    (fun j => by rw [ofReal_three]; exact hC (φ₁ j))
  have hb3 : MemLp b 3 μcell := by simpa using hb
  have hmono : (ENNReal.ofReal ((3 : ℝ) / (3 - 1))) ≤ 2 := by
    rw [show (3 : ℝ) / (3 - 1) = 3 / 2 by norm_num, ← ofReal_two]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  -- identification of the two limits on bounded tests
  have hid : b =ᵐ[μcell] fun x => w x - s x := by
    refine ae_eq_of_l2_tests (hb3.integrable (by norm_num)) ((hw2.sub hs).integrable one_le_two)
      fun u hu => ?_
    have hu2 : MemLp u 2 μcell := hu.mono_exponent le_top
    have lim1 := hblim u (hu2.mono_exponent hmono)
    have lim2 : Tendsto (fun j => ∫ x, (v (φ₁ (φ₂ j)) x - s x) * u x ∂μcell) atTop
        (𝓝 (∫ x, (w x - s x) * u x ∂μcell)) := by
      have hsub (j : ℕ) : (∫ x, (v (φ₁ (φ₂ j)) x - s x) * u x ∂μcell) =
          (∫ x, v (φ₁ (φ₂ j)) x * u x ∂μcell) - ∫ x, s x * u x ∂μcell := by
        simp only [sub_mul]
        exact integral_sub ((hv _).integrable_mul hu2) (hs.integrable_mul hu2)
      have hsubw : (∫ x, (w x - s x) * u x ∂μcell) =
          (∫ x, w x * u x ∂μcell) - ∫ x, s x * u x ∂μcell := by
        simp only [sub_mul]
        exact integral_sub (hw2.integrable_mul hu2) (hs.integrable_mul hu2)
      simp only [hsub, hsubw]
      have h := (hwlim u (by rw [htest2]; exact hu2)).comp hφ₂.tendsto_atTop
      exact h.sub tendsto_const_nhds
    exact tendsto_nhds_unique lim1 lim2
  refine ⟨φ₁ ∘ φ₂, w, hφ₁.comp hφ₂, hw2, hb3.ae_eq hid, fun f hf => ?_⟩
  exact (hwlim f (by rw [htest2]; exact hf)).comp hφ₂.tendsto_atTop

/-- There are inverse temperatures `β j → ∞` and potentials `v j` that represent `n` at `β j` and
converge weakly in `L²` to a potential `w` with `w - g / (4 n)` in `L³`. -/
theorem cooling_potential_limit (A : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g)
    (hg : MemLp g 2 μcell) (bound : CoolingBound A n g) :
    ∃ (β : ℕ → ℝ) (v : ℕ → V) (_B : ∀ j, BlochFDRep A (β j) 0 (v j) n) (w : Cell → ℝ) (W : ℝ),
      (∀ j, 1 ≤ β j) ∧ Tendsto β atTop atTop ∧
      (∀ j, eLpNorm (v j : Cell → ℝ) 2 μcell ≤ ENNReal.ofReal W) ∧ MemLp w 2 μcell ∧
      MemLp (fun x => w x - g x / (4 * n x)) 3 μcell ∧
      ∀ f : Cell → ℝ, MemLp f 2 μcell →
        Tendsto (fun j => ∫ x, v j x * f x ∂μcell) atTop (𝓝 (∫ x, w x * f x ∂μcell)) := by
  obtain ⟨β₀, -, W, C, H⟩ := bound
  let b : ℕ → ℝ := fun j => max β₀ 1 + j
  have hb₁ (j : ℕ) : max β₀ 1 ≤ b j := le_add_of_nonneg_right (Nat.cast_nonneg j)
  have hb (j : ℕ) : 0 < b j := one_pos.trans_le ((le_max_right _ _).trans (hb₁ j))
  have hb₀ (j : ℕ) : β₀ ≤ b j := (le_max_left _ _).trans (hb₁ j)
  have ex (j : ℕ) := cooling_thermal_inverse A hn hm floor lap hg (hb j)
  choose u hu hr using ex
  let B (j : ℕ) : BlochFDRep A (b j) 0 (u j) n := (hu j).some
  have hbd (j : ℕ) := H (hb₀ j) (u j) (B j)
  obtain ⟨φ, w, hφ, hw, hwr, hlim⟩ := cooling_residual_limit
    hn.aestronglyMeasurable hm (.of_forall floor) hg (v := fun j => u j)
    (fun j => Lp.memLp (u j)) (fun j => (hbd j).1) hr (fun j => (hbd j).2)
  refine ⟨fun j => b (φ j), fun j => u (φ j), fun j => B (φ j), w, W,
    fun j => (le_max_right _ _).trans (hb₁ (φ j)), ?_, fun j => (hbd (φ j)).1, hw, hwr, hlim⟩
  exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)

end ThermalCrystals.Ground

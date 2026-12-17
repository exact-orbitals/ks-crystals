import ThermalCrystals.ContinuumTargetInverse
import ThermalCrystals.ContinuumTargetRepresentedResidual
import ThermalCrystals.WeakCompact
import ThermalCrystals.Passage

/-!
# Fixed-target cooling: the auxiliary thermal inverses and the potential limit

* `cooling_thermal_inverse`: at every inverse temperature the direct warm inverse at the
  *fixed* target `n` gives a real L² potential, its Bloch–Fermi–Dirac representation of `n`
  in zero chemical gauge, and the cubic residual of that same potential.
* `FixedTargetCoolingBound`: the β-uniform a priori bound
  (L² bound on the potential and L³ bound on its residual for every exact representation
  at low temperature). It is the analytic hypothesis of this file; it is a definition,
  not an assumption of any main theorem.
* `cooling_residual_limit`: a weakly convergent subsequence of the potentials whose limit
  keeps the cubic residual for the same limit potential.
* `cooling_potential_limit`: the cooling family with its weak L² limit, assuming the bound.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section
namespace ThermalCrystals.Ground

local notation "V" => Lp ℝ 2 μcell

/-- At every positive inverse temperature the fixed positive H² target has an exact
continuum thermal representative in zero chemical gauge, with the cubic residual of the
same potential. -/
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
  obtain ⟨v, ⟨B⟩⟩ := ContinuumTarget.direct_continuum_inverse A hβ d G lapG hm floor
  exact ⟨v, ⟨B⟩, ContinuumTarget.represented_cubic_residual hβ B lap hm (.of_forall floor)⟩

/-- The β-uniform a priori estimate of fixed-target cooling: beyond some inverse
temperature, every exact zero-gauge continuum representation of the fixed target `n` has
potential in one L² ball and residual `v - g/(4n)` in one L³ ball. -/
def FixedTargetCoolingBound (A : Lattice) (n g : Cell → ℝ) : Prop :=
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

/-- Weak extraction of the cooling potentials with the cubic residual of the same limit.
The residual `g/(4n)` is fixed, so its weak L³ limit is the residual of the weak L² limit. -/
theorem cooling_residual_limit {n g : Cell → ℝ} (hn : AEStronglyMeasurable n μcell)
    {m : ℝ} (hm : 0 < m) (floor : ∀ᵐ x ∂μcell, m ≤ n x) (hg : MemLp g 2 μcell)
    {W C : ℝ} (v : ℕ → Cell → ℝ) (hv : ∀ j, MemLp (v j) 2 μcell)
    (hW : ∀ j, eLpNorm (v j) 2 μcell ≤ ENNReal.ofReal W)
    (hres : ∀ j, MemLp (fun x => v j x - g x / (4 * n x)) 3 μcell)
    (hC : ∀ j, eLpNorm (fun x => v j x - g x / (4 * n x)) 3 μcell ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (w : Cell → ℝ), StrictMono φ ∧ MemLp w 2 μcell ∧
      eLpNorm w 2 μcell ≤ ENNReal.ofReal W ∧
      MemLp (fun x => w x - g x / (4 * n x)) 3 μcell ∧
      eLpNorm (fun x => w x - g x / (4 * n x)) 3 μcell ≤ ENNReal.ofReal C ∧
      ∀ f : Cell → ℝ, MemLp f 2 μcell →
        Tendsto (fun j => ∫ x, v (φ j) x * f x ∂μcell) atTop (𝓝 (∫ x, w x * f x ∂μcell)) := by
  let s : Cell → ℝ := fun x => g x / (4 * n x)
  have hs : MemLp s 2 μcell := Passage.singular_part_memLp hg hn hm floor
  obtain ⟨φ₁, w, hφ₁, hw, hwW, hwlim⟩ := weak_subseq (r := 2) (K := W) (by norm_num)
    (fun j => by rw [ofReal_two]; exact hv j) (fun j => by rw [ofReal_two]; exact hW j)
  have hw2 : MemLp w 2 μcell := by simpa using hw
  have htest2 : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 := by norm_num
  obtain ⟨φ₂, b, hφ₂, hb, hbC, hblim⟩ := weak_subseq (r := 3) (K := C) (by norm_num)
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
  refine ⟨φ₁ ∘ φ₂, w, hφ₁.comp hφ₂, hw2, by simpa using hwW, ?_, ?_, fun f hf => ?_⟩
  · exact hb3.ae_eq hid
  · rw [← eLpNorm_congr_ae hid]
    simpa using hbC
  · exact (hwlim f (by rw [htest2]; exact hf)).comp hφ₂.tendsto_atTop

/-- The cooling family at the fixed target, with its weak L² limit potential and the cubic
residual for that same potential, from the β-uniform cooling bound. -/
theorem cooling_potential_limit (A : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g)
    (hg : MemLp g 2 μcell) (bound : FixedTargetCoolingBound A n g) :
    ∃ (β : ℕ → ℝ) (v : ℕ → V) (_B : ∀ j, BlochFDRep A (β j) 0 (v j) n) (w : Cell → ℝ) (W : ℝ),
      (∀ j, 0 < β j) ∧ (∃ b > (0 : ℝ), ∀ j, b ≤ β j) ∧ Tendsto β atTop atTop ∧
      (∀ j, eLpNorm (v j : Cell → ℝ) 2 μcell ≤ ENNReal.ofReal W) ∧
      MemLp w 2 μcell ∧ eLpNorm w 2 μcell ≤ ENNReal.ofReal W ∧
      MemLp (fun x => w x - g x / (4 * n x)) 3 μcell ∧
      ∀ f : Cell → ℝ, MemLp f 2 μcell →
        Tendsto (fun j => ∫ x, v j x * f x ∂μcell) atTop (𝓝 (∫ x, w x * f x ∂μcell)) := by
  obtain ⟨β₀, hβ₀, W, C, H⟩ := bound
  let b : ℕ → ℝ := fun j => β₀ + j
  have hb (j : ℕ) : 0 < b j := by positivity
  have hb₀ (j : ℕ) : β₀ ≤ b j := le_add_of_nonneg_right (Nat.cast_nonneg j)
  have ex (j : ℕ) := cooling_thermal_inverse A hn hm floor lap hg (hb j)
  choose u hu hr using ex
  let B (j : ℕ) : BlochFDRep A (b j) 0 (u j) n := (hu j).some
  have hbd (j : ℕ) := H (hb₀ j) (u j) (B j)
  obtain ⟨φ, w, hφ, hw, hwW, hwr, _, hlim⟩ := cooling_residual_limit
    hn.aestronglyMeasurable hm (.of_forall floor) hg (v := fun j => u j)
    (fun j => Lp.memLp (u j)) (fun j => (hbd j).1) hr (fun j => (hbd j).2)
  refine ⟨fun j => b (φ j), fun j => u (φ j), fun j => B (φ j), w, W, fun j => hb _,
    ⟨β₀, hβ₀, fun j => hb₀ (φ j)⟩, ?_,
    fun j => (hbd (φ j)).1, hw, hwW, hwr, hlim⟩
  exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)

end ThermalCrystals.Ground

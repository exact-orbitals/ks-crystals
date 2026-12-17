import ThermalCrystals.Ground.AxisBootstrapNeighborhood
import ThermalCrystals.Ground.AxisBootstrapSymmetry

/-! # The fixed expansion of the physical weak Poisson solution -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

def dyadicAverage {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (u : Chart d → E) (n : ℕ) := average (ball 0 L) (kernel d) (dyadic n)⁻¹ u

/-- The expansion coefficients are the limits of actual Cartesian jets of the physical solution.
At a resonant order, an exact parity cancellation may replace a strict comparison of degrees. -/
theorem WeakPoissonOn.fixed_expansion {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u f : Chart d → E} {L β : ℝ} (hL : 0<L) (hβ : 0<β) (m : ℕ)
    (hpde : WeakPoissonOn (ball 0 L) u f) (hu : IntegrableOn u (ball 0 L))
    (hf : IntegrableOn f (ball 0 L)) (hcont : ContinuousOn u (ball 0 L)) (hs : VanishingBudget f β)
    (hhi : β<(m+1:ℕ)) (hlo : ∀ k≤m, (k:ℝ)<β ∨ ∀ n, iteratedFDeriv ℝ k (dyadicAverage L u n) 0=0) :
    ∃ P : FormalMultilinearSeries ℝ (Chart d) E,
      Coefficients (dyadicAverage L u) P β m ∧
      (fun w => u w-polynomial P m w) =o[𝓝 0] fun w => radius w^β := by
  let V := dyadicAverage L u
  have hV (n : ℕ) : ContDiff ℝ ∞ (V n) := average_smooth (kernel_smooth d) (kernel_compact d) hu
    (inv_nonneg.mpr (dyadic_pos n).le)
  obtain ⟨diff,point⟩ := hpde.dyadic_errors hL hu hf hcont hs
  obtain ⟨P,hP⟩ := exists_coefficients (V := V) diff hlo
  refine ⟨P,hP,littleO_of_dyadic_balls hβ ?_⟩
  exact dyadic_taylor_expansion hV hP (diff _) hhi point

/-- Complete noninteger-order remainder, with separate powers for u, the regular source
and the singular truncation. The strict gaps in fact give a little-o remainder. -/
theorem WeakPoissonOn.noncritical_expansion {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u f : Chart d → E} {L q p h a b c R β : ℝ} (hL : 0<L) (hβ : 0<β)
    (m : ℕ) (hlo : (m:ℝ)<β) (hhi : β<(m+1:ℕ))
    (hpde : WeakPoissonOn (ball 0 L) u f) (hu : IntegrableOn u (ball 0 L))
    (hf : IntegrableOn f (ball 0 L)) (hcont : ContinuousOn u (ball 0 L))
    (hs : SourceOn f q p h a b c R) (hq : 0≤q) (hp : 0≤p) (hh : 0≤h)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hR : 0<R) (hβq : β<q+1) (hβp : β<p+2) (hβh : β<h+1) :
    ∃ P : FormalMultilinearSeries ℝ (Chart d) E,
      Coefficients (dyadicAverage L u) P β m ∧
      (fun w => u w-polynomial P m w) =o[𝓝 0] fun w => radius w^β := by
  exact hpde.fixed_expansion hL hβ m hu hf hcont (hs.vanishingBudget hq hp hh ha hb hc hR hβq hβp hβh)
    hhi (fun k hk => .inl ((by exact_mod_cast hk : (k:ℝ)≤m).trans_lt hlo))

theorem even_coefficient_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Chart d → E} {L β : ℝ} {m k : ℕ} (hu : IntegrableOn u (ball 0 L)) (hk : k≤m) (hev : Even k)
    (hodd : ∀ x∈ball 0 L, u (-x) = -u x) {P : FormalMultilinearSeries ℝ (Chart d) E}
    (hP : Coefficients (dyadicAverage L u) P β m) : P k=0 := by
  have hzero (n : ℕ) : iteratedFDeriv ℝ k (dyadicAverage L u n) 0=0 :=
    odd_even_jet_zero (average_smooth (kernel_smooth d) (kernel_compact d) hu (inv_nonneg.mpr (dyadic_pos n).le))
      (average_odd L hodd _) hev
  apply tendsto_nhds_unique (hP k hk).1
  simpa only [hzero] using (tendsto_const_nhds (x := (0 : Chart d [×k]→L[ℝ] E)) (f := atTop))

/-- Critical non-Dini expansion from a regular little-o source. Every even coefficient
through the critical degree vanishes, including the potentially resonant top degree. -/
theorem WeakPoissonOn.critical_expansion {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u f : Chart d → E} {L q p h : ℝ} (hL : 0<L) (m : ℕ) (hm : 0<m)
    (hev : Even m) (hpde : WeakPoissonOn (ball 0 L) u f) (hu : IntegrableOn u (ball 0 L))
    (hf : IntegrableOn f (ball 0 L)) (hcont : ContinuousOn u (ball 0 L))
    (hodd : ∀ x∈ball 0 L, u (-x) = -u x) (hq : 0≤q) (hp : 0≤p) (hh : 0≤h)
    (hmq : (m:ℝ)<q+1) (hmp : (m:ℝ)=p+2) (hmh : (m:ℝ)<h+1)
    (hs : ∀ b : ℝ, 0<b → ∃ a c R : ℝ, 0≤a ∧ 0≤c ∧ 0<R ∧ SourceOn f q p h a b c R) :
    ∃ P : FormalMultilinearSeries ℝ (Chart d) E,
      Coefficients (dyadicAverage L u) P m m ∧ (∀ k≤m, Even k → P k=0) ∧
      (fun w => u w-polynomial P m w) =o[𝓝 0] fun w => radius w^(m:ℝ) := by
  have ht := vanishingBudget_critical hq hp hh hmq hmp hmh hs
  obtain ⟨P,hP,hr⟩ := hpde.fixed_expansion hL (by exact_mod_cast hm) m hu hf hcont ht
    (by exact_mod_cast Nat.lt_succ_self m) (fun k hk => by
      rcases lt_or_eq_of_le hk with hk | rfl
      · left; exact_mod_cast hk
      · right; intro n
        exact odd_even_jet_zero (average_smooth (kernel_smooth d) (kernel_compact d) hu (inv_nonneg.mpr (dyadic_pos n).le))
          (average_odd L hodd _) hev)
  exact ⟨P,hP,(fun k hk he => even_coefficient_zero hu hk he hodd hP),hr⟩

end ThermalCrystals.Ground.AxisBootstrap

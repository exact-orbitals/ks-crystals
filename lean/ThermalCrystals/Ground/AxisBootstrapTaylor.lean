import ThermalCrystals.Ground.AxisBootstrapUpperJet
import ThermalCrystals.Ground.TwoHoleChartTaylor

/-! # Reconstruction by one fixed finite Taylor polynomial -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

def polynomial {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (m : ℕ) (w : Chart d) :=
  ∑ k ∈ Finset.range (m+1), (k.factorial:ℝ)⁻¹ • P k (fun _ => w)

def Coefficients {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ℕ → Chart d → E) (P : FormalMultilinearSeries ℝ (Chart d) E) (β : ℝ) (m : ℕ) : Prop :=
  ∀ k≤m, Tendsto (fun n => iteratedFDeriv ℝ k (V n) 0) atTop (𝓝 (P k)) ∧
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      dyadic n^k*‖iteratedFDeriv ℝ k (V n) 0-P k‖ ≤ ε*dyadic n^β

theorem exists_coefficients {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : ℕ → Chart d → E} {β : ℝ} {m : ℕ}
    (h : ∀ k, SmallJetDifference V β k)
    (terms : ∀ k≤m, (k:ℝ)<β ∨ ∀ n, iteratedFDeriv ℝ k (V n) 0=0) :
    ∃ P : FormalMultilinearSeries ℝ (Chart d) E, Coefficients V P β m := by
  classical
  have gen (k : ℕ) : ∃ v : Chart d [×k]→L[ℝ] E, k≤m →
      Tendsto (fun n => iteratedFDeriv ℝ k (V n) 0) atTop (𝓝 v) ∧
        ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, dyadic n^k*‖iteratedFDeriv ℝ k (V n) 0-v‖ ≤ ε*dyadic n^β := by
    by_cases hk : k≤m
    · rcases terms k hk with hlo | hz
      · obtain ⟨v,hv⟩ := (h k).lower_limit hlo
        exact ⟨v,fun _ => hv⟩
      · refine ⟨0,fun _ => ⟨by simpa only [hz] using (tendsto_const_nhds (x := (0 : Chart d [×k]→L[ℝ] E)) (f := atTop)),
          fun ε hε => .of_forall fun n => ?_⟩⟩
        rw [hz,sub_self,norm_zero,mul_zero]
        exact mul_nonneg hε.le (Real.rpow_nonneg (dyadic_pos _).le _)
    · exact ⟨0,fun h => (hk h).elim⟩
  choose v hv using gen
  exact ⟨v,hv⟩

private theorem diagonal_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (T : Chart d [×k]→L[ℝ] E) {w : Chart d} {r : ℝ} (hw : ‖w‖≤r) :
    ‖(k.factorial:ℝ)⁻¹ • T (fun _ => w)‖ ≤ r^k*‖T‖ := by
  have hfac : (1:ℝ)≤k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hi : (k.factorial:ℝ)⁻¹≤1 := (inv_le_one₀ (by positivity)).mpr hfac
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 1*‖T (fun _ => w)‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)
       _ ≤ ‖T‖*‖w‖^k := by simpa using T.le_opNorm (fun _ => w)
       _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw k) (norm_nonneg _)

theorem dyadic_taylor_expansion {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℕ → Chart d → E} (hV : ∀ n, ContDiff ℝ ∞ (V n)) {u : Chart d → E}
    {P : FormalMultilinearSeries ℝ (Chart d) E} {m : ℕ} {β : ℝ} (hP : Coefficients V P β m)
    (high : SmallJetDifference V β (m+1)) (hβ : β<(m+1:ℕ))
    (point : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ w : Chart d, ‖w‖≤dyadic n →
      ‖V n w-u w‖≤ε*dyadic n^β) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ w : Chart d, ‖w‖<dyadic n →
      ‖u w-polynomial P m w‖≤ε*dyadic n^β := by
  intro ε hε
  let δ := ε/((m:ℝ)+3)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have allLow : ∀ᶠ n in atTop, ∀ k∈Finset.range (m+1),
      dyadic n^k*‖iteratedFDeriv ℝ k (V n) 0-P k‖≤δ*dyadic n^β :=
    (Finset.eventually_all _).mpr fun k hk => (hP k (by simpa using hk)).2 δ hδ
  filter_upwards [point δ hδ,high.upper_limit hV hβ δ hδ,allLow] with n hp hh hl w hw
  let t := dyadic n
  have ht : 0<t := dyadic_pos _
  let C := δ*t^β/t^(m+1)
  have hC : 0≤C := by dsimp only [C]; positivity
  have peak (y : Chart d) (hy : y ∈ ball 0 t) : ‖iteratedFDeriv ℝ (m+1) (V n) y‖≤C := by
    apply (le_div_iff₀ (pow_pos ht _)).mpr
    rw [mul_comm]; exact hh y (mem_ball_zero_iff.mp hy).le
  have hT := jointChartTaylor_remainder (F := V n) (p := m) (z := 0) (h := w)
    (hV n).contDiffOn peak (mem_ball_self ht) (by simpa only [zero_add,mem_ball_zero_iff] using hw)
  rw [zero_add] at hT
  have hrem : ‖V n w-jointChartTaylor (V n) m 0 w‖≤δ*t^β := by
    have hfac : (1:ℝ)≤m.factorial := by exact_mod_cast Nat.factorial_pos m
    apply hT.trans
    calc C*‖w‖^(m+1)/m.factorial ≤ C*‖w‖^(m+1) := div_le_self (by positivity) hfac
         _ ≤ C*t^(m+1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le _) hC
         _ = _ := div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')
  have hcoeff : ‖jointChartTaylor (V n) m 0 w-polynomial P m w‖ ≤ ((m:ℝ)+1)*(δ*t^β) := by
    simp only [jointChartTaylor,polynomial,← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc _ ≤ ∑ _k ∈ Finset.range (m+1), δ*t^β := by
           apply Finset.sum_le_sum
           intro k hk
           rw [← smul_sub]
           exact (diagonal_bound (iteratedFDeriv ℝ k (V n) 0-P k) hw.le).trans (hl k hk)
         _ = _ := by simp
  calc ‖u w-polynomial P m w‖ ≤ ‖u w-V n w‖ + ‖V n w-jointChartTaylor (V n) m 0 w‖ +
           ‖jointChartTaylor (V n) m 0 w-polynomial P m w‖ := by
         simpa only [← dist_eq_norm] using dist_triangle4 (u w) (V n w) (jointChartTaylor (V n) m 0 w) (polynomial P m w)
       _ ≤ δ*t^β+δ*t^β+((m:ℝ)+1)*(δ*t^β) := by
         rw [norm_sub_rev (u w) (V n w)]
         exact add_le_add (add_le_add (hp w hw.le) hrem) hcoeff
       _ = _ := by dsimp only [δ,t]; field_simp; ring

end ThermalCrystals.Ground.AxisBootstrap

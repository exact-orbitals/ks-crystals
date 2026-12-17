import ThermalCrystals.Ground.OneHoleJetLiftDirectionBudget
import ThermalCrystals.Ground.GenericAngularCuspGauge

/-! # The nonpositive change of gauge on the projected signed source

At each step the derivative is the sum of the regauged first row
and a radial direction times the regauged value. Both use one fewer
order. Thus at order k+2 the largest direction coefficient costs
Hardy order k+1 in dimension 2k+3. No radiality of a derivative
and no spectator bound enter this argument.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private weak_add from ThermalCrystals.Ground.HilbertSobolevCutoff

section Jets
variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem gauge_contract {κ : ℝ} (hκ : κ ≤ 0) {u : Space n → H}
    (hu : MemLp u 2 volume) :
    let v := fun x => cuspGauge κ x • u x
    MemLp v 2 volume ∧ ‖jetColumn v‖ ≤ ‖jetColumn u‖ := by
  intro v
  have hc : Continuous (cuspGauge (n := n) κ) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  have point (x) : ‖v x‖ ≤ ‖u x‖ := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < cuspGauge κ x from Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hκ (norm_nonneg _)))
  have hv : MemLp v 2 volume :=
    hu.of_le (hc.aestronglyMeasurable.smul hu.aestronglyMeasurable) (ae_of_all _ point)
  refine ⟨hv,Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [jetColumn_ae hv,jetColumn_ae hu] with x a b
  rw [a,b]
  exact point x

private theorem sum_jets {U V : List (Fin n) → Space n → H}
    (u : IsHilbertSobolevJet p U) (v : IsHilbertSobolevJet p V)
    {A B : ℝ} (cu : ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (U w)‖ ≤ A)
    (cv : ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (V w)‖ ≤ B) :
    let W := fun w x => U w x + V w x
    IsHilbertSobolevJet p W ∧ ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (W w)‖ ≤ A+B := by
  intro W
  have mem (w : List (Fin n)) (h : w.length ≤ p) : MemLp (W w) 2 volume :=
    (u.memLp w h).add (v.memLp w h)
  refine ⟨⟨mem,fun w h => weak_add (u.memLp w h.le) (v.memLp w h.le)
    (fun i => u.memLp (i::w) (by simpa using h)) (fun i => v.memLp (i::w) (by simpa using h))
    (u.weak w h) (v.weak w h)⟩,?_⟩
  intro w h
  have eq : jetColumn (W w) = jetColumn (U w) + jetColumn (V w) := by
    apply Lp.ext
    filter_upwards [jetColumn_ae (mem w h),jetColumn_ae (u.memLp w h),jetColumn_ae (v.memLp w h),
      Lp.coeFn_add (jetColumn (U w)) (jetColumn (V w))] with x a b c d
    rw [a,d,Pi.add_apply,b,c] <;> rfl
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add (cu w h) (cv w h))

private def join_jet (u : Space n → H) (V : Fin n → List (Fin n) → Space n → H)
    (w : List (Fin n)) : Space n → H :=
  w.reverseRecOn u (fun a i _ => V i a)

private theorem join_jet_valid {u : Space n → H} (V : Fin n → List (Fin n) → Space n → H)
    (mem : MemLp u 2 volume) (weak : HasHilbertWeakGradientN u (fun i => V i []))
    (jet : ∀ i, IsHilbertSobolevJet p (V i))
    {B : ℝ} (root : ‖jetColumn u‖ ≤ B)
    (cost : ∀ i, ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (V i w)‖ ≤ B) :
    IsHilbertSobolevJet (p+1) (join_jet u V) ∧
    ∀ w : List (Fin n), w.length ≤ p+1 → ‖jetColumn (join_jet u V w)‖ ≤ B := by
  have nil : join_jet u V [] = u := by simp [join_jet]
  have next (a : List (Fin n)) (i : Fin n) : join_jet u V (a++[i]) = V i a := by
    simp [join_jet]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro w
    induction w using List.reverseRecOn with
    | nil => intro _; rwa [nil]
    | append_singleton a i _ =>
      intro h
      rw [next]
      exact (jet i).memLp a (by simpa using h)
  · intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      rw [nil]
      have h (i : Fin n) : join_jet u V [i] = V i [] := next [] i
      simp only [h]
      exact weak
    | append_singleton a i _ =>
      intro h
      rw [next]
      have step (j : Fin n) : join_jet u V (j::(a++[i])) = V i (j::a) := next (j::a) i
      simp only [step]
      exact (jet i).weak a (by simpa using h)
  · intro w
    induction w using List.reverseRecOn with
    | nil => intro _; rwa [nil]
    | append_singleton a i _ =>
      intro h
      rw [next]
      exact cost i a (by simpa using h)

end Jets

/-- The constant is chosen before the Hilbert fiber as well as the
input jet. At n=7 this covers all four derivatives of the regauged
increment on the original chart. -/
theorem oneHole_regauge_budget (n p : ℕ) (hn : 2 ≤ n) (hp : 2*p < n+2)
    {κ B : ℝ} (hκ : κ ≤ 0) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (J : List (Fin n) → Space n → H),
        IsHilbertSobolevJet p J →
        (∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (J w)‖ ≤ B) →
        ∃ V : List (Fin n) → Space n → H, IsHilbertSobolevJet p V ∧
          V [] = (fun x => cuspGauge κ x • J [] x) ∧
          ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (V w)‖ ≤ C := by
  induction p with
  | zero =>
    refine ⟨B,hB,?_⟩
    intro H _ _ _ J jet cost
    let u := fun x => cuspGauge κ x • J [] x
    obtain ⟨mem,cap⟩ := gauge_contract hκ (jet.memLp [] (by simp))
    refine ⟨fun _ => u,⟨fun _ _ => mem,fun _ h => (Nat.not_lt_zero _ h).elim⟩,rfl,
      fun _ _ => cap.trans (cost [] (by simp))⟩
  | succ p ih =>
    have short : 2*p < n := by omega
    obtain ⟨C,hC,lower⟩ := ih (by omega)
    obtain ⟨D,hD,price⟩ := oneHole_drift_factor_bound n p κ
    refine ⟨D*C+C,by positivity,?_⟩
    intro H _ _ _ J jet cost
    have low : IsHilbertSobolevJet p J :=
      ⟨fun w h => jet.memLp w (by omega),fun w h => jet.weak w (by omega)⟩
    obtain ⟨V,jV,eV,cV⟩ := lower H J low (fun w h => cost w (by omega))
    have branch (i : Fin n) := lower H (fun w => J (w++[i]))
      (jet.from_component [i] (by simp)) (fun w h => cost _ (by simpa using h))
    choose W jW eW cW using branch
    let Y := fun i => chartCutoffJet (liftDriftComponent κ i) V
    let T := fun i w x => Y i w x + W i w x
    have parts (i : Fin n) : IsHilbertSobolevJet p (T i) ∧
        ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (T i w)‖ ≤ D*C+C := by
      obtain ⟨jY,cY⟩ := oneHole_direction_columns hn short jV κ C hC cV i
      exact sum_jets jY (jW i)
        (fun w h => (cY w h).trans (mul_le_mul_of_nonneg_right (price w h) hC)) (cW i)
    have first : HasHilbertWeakGradientN (V []) (fun i => T i []) := by
      have mem := jet.memLp [] (by simp)
      have der (i : Fin n) := jet.memLp [i] (by simp)
      have lab := cuspGauge_weakGradient hn κ mem der (jet.weak [] (by simp))
        (gauge_contract hκ mem).1 (fun i => (gauge_contract hκ (der i)).1)
      have e (i : Fin n) : T i [] = fun x =>
          (κ*cuspDirection i x) • (cuspGauge κ x • J [] x) + cuspGauge κ x • J [i] x := by
        funext x
        simp only [T,Y,chartCutoffJet_nil,eV,eW,List.nil_append,liftDriftComponent,
          cuspDirection,div_eq_mul_inv,mul_comm (x i)]
      rw [eV]
      simp only [e]
      exact lab.2
    have doneJet := join_jet_valid T (jV.memLp [] (by simp)) first (fun i => (parts i).1)
      ((cV [] (by simp)).trans (le_add_of_nonneg_left (mul_nonneg hD hC)))
      (fun i => (parts i).2)
    exact ⟨join_jet (V []) T,doneJet.1,by simp [join_jet,eV],doneJet.2⟩

end ThermalCrystals.Ground.LiftRegularity

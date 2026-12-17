import ThermalCrystals.Ground.LiftPhysicalDriftSource

/-! # Quantitative mixed-energy bounds for the full ordered radial drift -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private splits splits_length term from ThermalCrystals.Ground.HilbertSobolevCutoff

private theorem tower_bound (J : List (Fin n) → Space n → H) (p : ℕ) (B : ℝ)
    (h : ∀ w : List (Fin n), w.length ≤ p → (∫ x, ‖J w x‖^2) ≤ B^2)
    (a : ℕ) (w : List (Fin n)) (len : a+w.length ≤ p) :
    hardyJetIntegral J a w ≤ (n:ℝ)^a * B^2 := by
  induction a generalizing w with
  | zero => simpa [hardyJetIntegral] using h w (by omega)
  | succ a ih =>
    calc _ ≤ ∑ _j : Fin n, (n:ℝ)^a*B^2 :=
           Finset.sum_le_sum (fun j _ => ih (j::w) (by simp only [List.length_cons]; omega))
         _ = _ := by simp [pow_succ]; ring

private theorem column_norm_sq {v : Space n → H} (hv : MemLp v 2 volume) :
    ‖jetColumn v‖^2 = ∫ x, ‖v x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  exact integral_congr_ae ((jetColumn_ae hv).mono fun x hx => by simp [hx,real_inner_self_eq_norm_sq])

private theorem bounded_sum {ι : Type*} (s : List ι) (f : ι → Space n → H) (c : ι → ℝ)
    (B : ℝ) (h : ∀ i ∈ s, MemLp (f i) 2 volume ∧ ‖jetColumn (f i)‖ ≤ c i*B) :
    MemLp (fun x => (s.map (fun i => f i x)).sum) 2 volume ∧
    ‖jetColumn (fun x => (s.map (fun i => f i x)).sum)‖ ≤ (s.map c).sum*B := by
  induction s with
  | nil => simp [jetColumn]
  | cons a s ih =>
    obtain ⟨ha,ba⟩ := h a (by simp)
    obtain ⟨hs,bs⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    let z (x : Space n) := (s.map (fun i => f i x)).sum
    have hz : MemLp (fun x => f a x+z x) 2 volume := ha.add hs
    have eq : jetColumn (fun x => f a x+z x) = jetColumn (f a) + jetColumn z := by
      apply Lp.ext
      filter_upwards [jetColumn_ae hz,jetColumn_ae ha,jetColumn_ae hs,Lp.coeFn_add (jetColumn (f a)) (jetColumn z)] with x hx h1 h2 h3
      exact hx.trans (h3.trans (congrArg₂ (·+·) h1 h2)).symm
    refine ⟨by simpa [z] using hz,?_⟩
    change ‖jetColumn (fun x => f a x+z x)‖ ≤ (c a+(s.map c).sum)*B
    rw [eq,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ba bs)

/-- Squared coefficient from Hardy iteration on a single ordered Leibniz term.
The second branch is used only at the top radial order. -/
def driftFactorSq (κ : ℝ) (j : Fin n) (a : List (Fin n)) : ℝ :=
  (liftDriftConstant κ j a)^2 * (if 2*a.length < n then
    (hardyIterationConstant n a.length).toReal * (n:ℝ)^a.length else
    (4*hardyIterationConstant n (a.length-1)).toReal * (n:ℝ)^(a.length+1))

private theorem term_norm {v : Space n → H} (hv : MemLp v 2 volume) (d B : ℝ) (hB : 0 ≤ B)
    (h : (∫ x, ‖v x‖^2) ≤ d*B^2) : ‖jetColumn v‖ ≤ Real.sqrt d*B := by
  have bd := Real.sqrt_le_sqrt h
  rw [← column_norm_sq hv,Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul' _ (sq_nonneg B),Real.sqrt_sq hB] at bd
  exact bd

private theorem subcritical_term_bound {p : ℕ} {J : List (Fin n) → Space n → H}
    (jet : IsHilbertSobolevJet (p+1) J) (κ B : ℝ) (hB : 0≤B)
    (budget : ∀ w : List (Fin n), w.length ≤ p+1 → (∫ x, ‖J w x‖^2) ≤ B^2)
    (j : Fin n) (a v : List (Fin n)) (len : a.length+v.length ≤ p) (short : 2*a.length < n) :
    let f := fun x => hardyCartesianDerivative (liftDriftComponent κ j) a x • J (v++[j]) x
    MemLp f 2 volume ∧ ‖jetColumn f‖ ≤ Real.sqrt (driftFactorSq κ j a)*B := by
  obtain ⟨hm,b⟩ := liftDriftTerm_subcritical jet κ j j a v len short
  have tower := tower_bound (fun z => J (z++(v++[j]))) a.length B
    (fun z l => budget _ (by simp only [List.length_append,List.length_singleton]; omega)) a.length [] (by simp)
  refine ⟨hm,term_norm hm _ B hB (b.trans ?_)⟩
  simp only [driftFactorSq,ite_eq_left short]
  calc _ ≤ (liftDriftConstant κ j a)^2 * ((hardyIterationConstant n a.length).toReal * ((n:ℝ)^a.length * B^2)) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tower ENNReal.toReal_nonneg) (sq_nonneg _)
       _ = _ := by ring

/-- Only the fixed dimension, charge and derivative word enter this constant. -/
def physicalDriftFactor (κ : ℝ) (w : List (Fin n)) : ℝ :=
  ∑ j : Fin n, ((splits w).map fun t => Real.sqrt (driftFactorSq κ j t.1)).sum

private theorem drift_bound {κ B : ℝ} {G J : List (Fin n) → Space n → H} (w : List (Fin n))
    (terms : ∀ (j : Fin n) (t) (_ : t ∈ splits w),
      let f := term (liftDriftComponent κ j) (fun v => J (v++[j])) t
      MemLp f 2 volume ∧ ‖jetColumn f‖ ≤ Real.sqrt (driftFactorSq κ j t.1)*B) :
    ‖physicalDriftSource κ G J w‖ ≤ ‖jetColumn (G w)‖ + physicalDriftFactor κ w*B +
      |κ^2/2| * ‖jetColumn (J w)‖ := by
  let t (j : Fin n) := jetColumn (chartCutoffJet (liftDriftComponent κ j) (fun v => J (v++[j])) w)
  have one (j : Fin n) : ‖t j‖ ≤ ((splits w).map fun v => Real.sqrt (driftFactorSq κ j v.1)).sum * B :=
    (bounded_sum (splits w) _ _ B (terms j)).2
  have sum : ‖∑ j,t j‖ ≤ physicalDriftFactor κ w*B := by
    rw [physicalDriftFactor,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => one j)
  change ‖(jetColumn (G w) + (-1:ℝ) • (∑ j,t j)) + (κ^2/2) • jetColumn (J w)‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply add_le_add_left
  exact (norm_add_le _ _).trans (add_le_add_right (by simpa using sum) _)

/-- The true differentiated RHS is bounded solely by the ordinary preceding
derivatives, the forcing and fixed coefficient constants at the short levels. -/
theorem physicalDriftSource_subcritical_bound {p : ℕ} (κ B : ℝ) (hB : 0≤B)
    (G J : List (Fin n) → Space n → H) (jet : IsHilbertSobolevJet (p+1) J)
    (budget : ∀ w : List (Fin n), w.length ≤ p+1 → (∫ x, ‖J w x‖^2) ≤ B^2)
    (short : 2*p < n) (w : List (Fin n)) (len : w.length ≤ p) :
    ‖physicalDriftSource κ G J w‖ ≤ ‖jetColumn (G w)‖ + physicalDriftFactor κ w*B +
      |κ^2/2| * ‖jetColumn (J w)‖ := by
  apply drift_bound
  intro j t ht
  have h := (splits_length ht).le.trans len
  exact subcritical_term_bound jet κ B hB budget j t.1 t.2 h (by omega)

/-- At the top coefficient word the radial gradient Hardy inequality closes the
same quantitative bound using only the preceding k+3 derivatives. -/
theorem physicalDriftSource_critical_bound (k : ℕ) (κ B : ℝ) (hB : 0≤B)
    (G J : List (Fin (2*k+3)) → Space (2*k+3) → H) (jet : IsHilbertSobolevJet (k+3) J)
    (budget : ∀ w : List (Fin (2*k+3)), w.length ≤ k+3 → (∫ x, ‖J w x‖^2) ≤ B^2)
    {f : ℝ → H} (radial : J [] =ᵐ[volume] fun x => f ‖x‖)
    (w : List (Fin (2*k+3))) (len : w.length ≤ k+2) :
    ‖physicalDriftSource κ G J w‖ ≤ ‖jetColumn (G w)‖ + physicalDriftFactor κ w*B +
      |κ^2/2| * ‖jetColumn (J w)‖ := by
  apply drift_bound
  intro j t ht
  obtain ⟨a,v⟩ := t
  have h : a.length+v.length ≤ k+2 := (splits_length ht).le.trans len
  by_cases short : 2*a.length < 2*k+3
  · exact subcritical_term_bound jet κ B hB budget j a v h short
  · have full : a.length=k+2 := by omega
    have vn : v=[] := List.length_eq_zero_iff.mp (by omega)
    subst v
    have hm := liftDriftTerm_memLp k jet radial κ j a [] j h
    have b := liftDriftTerm_critical_bound k jet radial κ j j a full
    have tower := tower_bound J (k+3) B budget (k+3) [] (by simp)
    refine ⟨hm,term_norm hm _ B hB (b.trans ?_)⟩
    simp only [driftFactorSq,ite_eq_right short]
    simp only [full,show k+2-1=k+1 by omega]
    calc _ ≤ (liftDriftConstant κ j a)^2 * ((4*hardyIterationConstant (2*k+3) (k+1)).toReal * (((2*k+3:ℕ):ℝ)^(k+3) * B^2)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tower ENNReal.toReal_nonneg) (sq_nonneg _)
         _ = _ := by ring

end ThermalCrystals.Ground.LiftRegularity

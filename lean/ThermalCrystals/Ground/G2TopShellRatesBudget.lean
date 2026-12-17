import ThermalCrystals.Ground.G2TopFullWindow

/-! # Shell rates with separate conormal and first-lift costs for a single source word -/

noncomputable section
open MeasureTheory Set Metric
universe u

namespace ThermalCrystals.Ground
open ShellRates DyadicAssembly
open private ShellRates.add_const_jet from ThermalCrystals.Ground.TwoHoleShellRatesDyadicAssembly

/-- The physical normalized log rows at one degree. The exponent is
1-ε for the signed remainder and -ε for each rescaled lower profile. -/
def G2TopShellRows {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e N : ℕ) (R B α : ℝ) (v : ℕ → ℝ → H) : Prop :=
  (∀ j < N, HasLogShellDerivativeOn (Iio (Real.log R)) (v j) (v (j+1))) ∧
  ∀ j ≤ N, ∀ t : ℝ, 0 < t → t ≤ R/2 →
    let S := {X : PartialWaveSpace e | t/2 ≤ ‖X‖ ∧ ‖X‖ ≤ 2*t}
    MemLp (fun X : PartialWaveSpace e => v j (Real.log ‖X‖)) 2 (volume.restrict S) ∧
    t ^ (-(2 * (e : ℝ) + 3)) * (∫ X in S, ‖v j (Real.log ‖X‖)‖^2) ≤ (B * t^α)^2

/-- A common lower base, with a Sobolev cost from the first lift and a
separate conormal cost from T2. Use the larger cost only inside ShellRates.
The returned jet and quantitative word both cover the full open ball. -/
theorem g2_top_shellRates_budget (k : ℕ) {ε R : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (hR : 0 < R) (w : List (Fin (2*k+3))) (hw : w.length = k+2)
    (μ : Fin k → ℝ) (B : ℝ) (BT BL : Fin k → ℝ)
    (hB : 0 ≤ B) (hT : ∀ e, 0 ≤ BT e) (hL : ∀ e, 0 ≤ BL e) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (v : ℕ → ℝ → H) (u : Fin k → ℕ → ℝ → H)
      (J : ∀ e : Fin k, List (Fin (2*e.val+3)) → PartialWaveSpace e.val → H),
    G2TopShellRows k (k+2) R B (1-ε) v →
    (∀ e : Fin k, G2TopShellRows e.val (2*k+1) R (BT e) (-ε) (u e)) →
    (∀ e : Fin k, IsHilbertSobolevJetOn (ball 0 R) (e.val+3) (J e) ∧
      localJetNormSq (ball 0 R) (J e) (e.val+3) ≤ (BL e)^2 ∧
      ∀ᵐ X ∂(volume : Measure (PartialWaveSpace e.val)).restrict (ball 0 R),
        J e [] X = u e 0 (Real.log ‖X‖)) →
    ∃ G : List (Fin (2*k+3)) → PartialWaveSpace k → H,
      IsHilbertSobolevJetOn (ball 0 R) (k+2) G ∧
      (∀ X, 0 < ‖X‖ → G [] X = v 0 (Real.log ‖X‖) +
        ∑ e : Fin k, Real.exp (μ e * ‖X‖) • u e 0 (Real.log ‖X‖)) ∧
      (∫ X in ball (0 : PartialWaveSpace k) R, ‖G w X‖^2) ≤ C := by
  let γ := 3/4 - ε/2
  let M := ∑ e : Fin k, |μ e|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hμ (e : Fin k) : |μ e| ≤ M :=
    Finset.single_le_sum (fun i _ => abs_nonneg (μ i)) (Finset.mem_univ e)
  have hR2 : 0 < R/2 := half_pos hR
  have hdim : 0 < ((2*k+3 : ℕ) : ℝ) - 2*((k+2 : ℕ) : ℝ) + 2*γ := by
    unfold γ
    push_cast
    linarith only [hε']
  let D (e : Fin k) := max (BT e) (BL e)
  have hD (e : Fin k) : 0 ≤ D e := (hT e).trans (le_max_left _ _)
  choose A hA hm using fun e : Fin k => mode_rates.{u} k e.val e.isLt hε hε' hR
  obtain ⟨P,hP,hprod⟩ := mult_rates (k+2) hε hε' hR2 hM
  obtain ⟨S,hS,hshell⟩ := shell_rate.{u} (2*k+3) (by omega)
  obtain ⟨W,hW,hweak⟩ := WinRate.weaken (T := R/2) (α := 1-ε) (α' := γ)
    (by unfold γ; linarith only [hε'])
  obtain ⟨C,hC,hfull⟩ := g2_top_full_window_word.{u} (2*k+3) (k+2) (by omega) hR hdim w hw
  let F (e : Fin k) := P * (A e * D e)
  have hF (e : Fin k) : 0 ≤ F e := mul_nonneg hP (mul_nonneg (hA e) (hD e))
  let Q := 2 ^ (Finset.univ : Finset (Fin k)).card * ∑ e : Fin k, F e
  have hQ : 0 ≤ Q := mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hF e)
  let V := W * (Real.sqrt S * B)
  have hV : 0 ≤ V := mul_nonneg (zero_le_one.trans hW) (by positivity)
  refine ⟨C * (2*(V+Q))^2, by positivity, ?_⟩
  intro H _ _ _ _ _ v u J hv hu hJ
  have hmodes (e : Fin k) :
      (∀ j ≤ 2*k+1, WinRate (u e j) (R/2) (A e * D e) (-ε)) ∧
      (∀ j ≤ k+2, WinRate (fun s => u e j s - (if j = 0 then hilbertRep (J e []) 0 else 0))
        (R/2) (A e * D e) γ) := by
    obtain ⟨hjet,hcost,hbase⟩ := hJ e
    refine hm e H (J e) (u e) (D e) (hD e) hjet
      (hcost.trans (pow_le_pow_left₀ (hL e) (le_max_right _ _) 2)) hbase (hu e).1 ?_
    intro j hj t ht htR
    obtain ⟨hlp,hb⟩ := (hu e).2 j hj t ht htR
    exact ⟨hlp, hb.trans (pow_le_pow_left₀ (mul_nonneg (hT e) (Real.rpow_nonneg ht.le _))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _)) 2)⟩
  let b (e : Fin k) := hilbertRep (J e []) 0
  let U (e : Fin k) := multTower (μ e) (u e) (b e)
  have hord (e : Fin k) : k+2 ≤ 2*k+1 := by have := e.isLt; omega
  have hU (e : Fin k) (j : ℕ) (hj : j ≤ k+2) : WinRate (U e j) (R/2) (F e) γ :=
    hprod H (u e) (b e) (A e * D e) (μ e) (mul_nonneg (hA e) (hD e)) (hμ e)
      (fun i hi => (hmodes e).1 i (hi.trans (hord e))) (hmodes e).2 j hj
  have loc {f : ℝ → H} {a α : ℝ} (h : WinRate f (R/2) a α) :
      LocallyIntegrableOn f (Iio (Real.log R)) := by
    simpa only [show 2*(R/2) = R by ring] using h.locallyIntegrableOn hR2
  have hdu (e : Fin k) : ∀ j < k+2,
      HasLogShellDerivativeOn (Iio (Real.log R)) (U e j) (U e (j+1)) :=
    multTower_deriv isOpen_Iio (μ e) (u e) (b e)
      (fun i hi => loc ((hmodes e).1 i (hi.trans (hord e))))
      (fun i hi => (hu e).1 i (lt_of_lt_of_le hi (hord e)))
  let L (j : ℕ) (s : ℝ) := ∑ e : Fin k, U e j s
  have hsum (j : ℕ) (hj : j ≤ k+2) : WinRate (L j) (R/2) Q γ :=
    WinRate.finset_sum Finset.univ (F := fun e => U e j) (A := F)
      (fun e _ => hF e) (fun e _ => hU e j hj)
  have hrem (j : ℕ) (hj : j ≤ k+2) : WinRate (v j) (R/2) V γ := by
    refine hweak H (v j) _ (by positivity : 0 ≤ Real.sqrt S * B)
      (hshell H (v j) (R/2) B (1-ε) hB ?_)
    intro t ht htR
    obtain ⟨hlp,hb⟩ := hv.2 j hj t ht htR
    refine ⟨hlp, ?_⟩
    rw [show ((2*k+3 : ℕ) : ℝ) = 2*(k:ℝ)+3 by push_cast; ring]
    exact hb
  let G (j : ℕ) := v j + L j
  have hder (j : ℕ) (hj : j < k+2) :
      HasLogShellDerivativeOn (Iio (Real.log R)) (G j) (G (j+1)) := by
    refine HasLogShellDerivativeOn.add' (loc (hrem j hj.le)) (loc (hrem (j+1) hj))
      (loc (hsum j hj.le)) (loc (hsum (j+1) hj)) (hv.1 j hj) ?_
    exact HasLogShellDerivativeOn.finset_sum Finset.univ
      (f := fun e => U e j) (df := fun e => U e (j+1))
      (fun e _ => loc (hU e j hj.le)) (fun e _ => loc (hU e (j+1) hj))
      (fun e _ => hdu e j hj)
  obtain ⟨hjet,hcost⟩ := hfull H G (2*(V+Q)) (by positivity) hder
    (fun j hj => (hrem j hj).add hV hQ (hsum j hj))
  let g₀ := ∑ e : Fin k, b e
  refine ⟨_, ShellRates.add_const_jet hjet g₀, ?_, ?_⟩
  · intro X hX
    simp only [↓reduceIte, jet_nil, G, Pi.add_apply, L, U, multTower_zero,
      Real.exp_log hX, Finset.sum_sub_distrib, g₀]
    abel
  · have hw0 : w ≠ [] := by intro h; rw [h, List.length_nil] at hw; omega
    simpa only [if_neg hw0, zero_add] using hcost

end ThermalCrystals.Ground

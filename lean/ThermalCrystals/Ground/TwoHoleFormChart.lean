module

public import ThermalCrystals.Ground.TwoHoleMultiplierJets

/-! # One positive reference form for the two-hole physical chart -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ComplexConjugate InnerProductSpace Topology
namespace ThermalCrystals.Ground.GroundCell
open Interacting

private theorem lift_pair_bound {F : Phys × Phys → ℂ} {z : Phys × Phys} (s : ℂ)
    (hs : ContDiffAt ℝ ∞ F z) {d : ℕ} :
    ContDiffAt ℝ ∞ (fun p => F p+s) z ∧
      ‖iteratedFDeriv ℝ d (fun p => F p+s) z‖ ≤ ‖iteratedFDeriv ℝ d F z‖+‖s‖ := by
  refine ⟨hs.add contDiffAt_const,?_⟩
  cases d with
  | zero => simpa only [norm_iteratedFDeriv_zero] using norm_add_le (F z) s
  | succ d =>
    rw [show (fun p => F p+s) = F+(fun _ : Phys × Phys => s) from rfl]
    have h : ContDiffAt ℝ (d+1:ℕ) F z := hs.of_le (by simp)
    rw [iteratedFDeriv_add_apply h contDiffAt_const,iteratedFDeriv_succ_const,Pi.zero_apply,add_zero]
    exact le_add_of_nonneg_right (norm_nonneg _)

/-- The norm-dominating shift, radius and reference diagonal here are shared by the
two-sided form comparison and all the polarized operator-norm derivative bounds. -/
theorem exists_twoHole_common_form_bounds {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ D ≥ (1:ℝ), ∃ L₀ : ℕ,
    ∀ d : ℕ, ∃ K ≥ (0:ℝ), ∀ l (hl : 1 ≤ l), L₀≤l → ∀ (E : GroundCell M l hl) {n : ℕ}
      (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    let Q (w : ColumnSpace' S n) (z : Phys × Phys) := E.twoHoleRegularForm hN g X Y (twoHoleSiteCharge M l hl X)
      (twoHoleSiteCharge M l hl Y) z.1 z.2 w+C*‖w‖^2
    (∀ w : ColumnSpace' S n, TwoHoleFormDomain X Y (δ/(l:ℝ)) w →
      ∀ z z' : Phys × Phys, ‖z‖≤a → ‖z'‖≤a → ‖w‖^2≤Q w z ∧ Q w z≤D*Q w z') ∧
    ∀ u v : ColumnSpace' S n, TwoHoleFormDomain X Y (δ/(l:ℝ)) u → TwoHoleFormDomain X Y (δ/(l:ℝ)) v →
    let B (z : Phys × Phys) := E.twoHoleShiftedFormPair hN g X Y C z.1 z.2 u v
    ∀ z : Phys × Phys, ‖z‖≤a →
      ContDiffAt ℝ ∞ B z ∧ ‖iteratedFDeriv ℝ d B z‖ ≤ K*(Real.sqrt (Q u 0)*Real.sqrt (Q v 0)) := by
  obtain ⟨δa,hδa,A⟩ := exists_twoHole_form_comparison M hne
  obtain ⟨δb,hδb,B⟩ := exists_twoHole_form_pair_derivatives M hne
  refine ⟨min δa δb,lt_min hδa hδb,?_⟩
  intro δ hδ small
  obtain ⟨a₀,ha₀,C₀,h₀,D,hD,L₀,comp⟩ := A δ hδ (small.trans (min_le_left ..))
  obtain ⟨a₁,ha₁,C₁,h₁,L₁,der⟩ := B δ hδ (small.trans (min_le_right ..))
  let a := min a₀ a₁
  have ha : 0<a := lt_min ha₀ ha₁
  refine ⟨a,ha,C₀+C₁,add_nonneg h₀ h₁,D,hD,max L₀ L₁,?_⟩
  intro d
  obtain ⟨K,hK,bounds⟩ := der d
  refine ⟨K+C₀,add_nonneg hK h₀,?_⟩
  intro l hl large E n hN g S X Y Q
  let Q' (C : ℝ) (v : ColumnSpace' S n) (z : Phys × Phys) := E.twoHoleRegularForm hN g X Y (twoHoleSiteCharge M l hl X)
      (twoHoleSiteCharge M l hl Y) z.1 z.2 v+C*‖v‖^2
  have eq₀ (v : ColumnSpace' S n) (z : Phys × Phys) : Q v z = Q' C₀ v z+C₁*‖v‖^2 := by
    dsimp only [Q,Q'];ring
  have eq₁ (v : ColumnSpace' S n) (z : Phys × Phys) : Q v z = Q' C₁ v z+C₀*‖v‖^2 := by
    dsimp only [Q,Q'];ring
  have comparison (w : ColumnSpace' S n) (hw : TwoHoleFormDomain X Y (δ/(l:ℝ)) w)
      (z z' : Phys × Phys) (hz : ‖z‖≤a) (hz' : ‖z'‖≤a) :
      ‖w‖^2 ≤ Q w z ∧ Q w z ≤ D*Q w z' := by
    have hh := comp l hl ((le_max_left ..).trans large) E hN g w hw z.1 z.2 z'.1 z'.2
      ((norm_fst_le z).trans (hz.trans (min_le_left ..))) ((norm_snd_le z).trans (hz.trans (min_le_left ..)))
      ((norm_fst_le z').trans (hz'.trans (min_le_left ..))) ((norm_snd_le z').trans (hz'.trans (min_le_left ..)))
    change ‖w‖^2 ≤ Q' C₀ w z ∧ Q' C₀ w z ≤ D*Q' C₀ w z' at hh
    rw [eq₀,eq₀]
    have pos := mul_nonneg h₁ (sq_nonneg ‖w‖)
    refine ⟨hh.1.trans (le_add_of_nonneg_right pos),?_⟩
    calc _ ≤ D*Q' C₀ w z'+D*(C₁*‖w‖^2) := add_le_add hh.2 (le_mul_of_one_le_left pos hD)
         _ = D*(Q' C₀ w z'+C₁*‖w‖^2) := by ring
  refine ⟨comparison,?_⟩
  intro u v hu hv F z hz
  let F₁ (p : Phys × Phys) := E.twoHoleShiftedFormPair hN g X Y C₁ p.1 p.2 u v
  let s : ℂ := C₀ * inner ℂ u v
  have eq : F = fun p => F₁ p+s := by
    funext p
    dsimp only [F,F₁,s,twoHoleShiftedFormPair]
    push_cast
    ring
  have h := bounds l hl ((le_max_right ..).trans large) E hN g u v hu hv z
    ((norm_fst_le z).trans (hz.trans (min_le_right ..))) ((norm_snd_le z).trans (hz.trans (min_le_right ..)))
  change ContDiffAt ℝ ∞ F₁ z ∧ ‖iteratedFDeriv ℝ d F₁ z‖ ≤ K*(Real.sqrt (Q' C₁ u 0)*Real.sqrt (Q' C₁ v 0)) at h
  have small (w : ColumnSpace' S n) : Real.sqrt (Q' C₁ w 0) ≤ Real.sqrt (Q w 0) :=
    Real.sqrt_le_sqrt (by rw [eq₁];exact le_add_of_nonneg_right (mul_nonneg h₀ (sq_nonneg _)))
  have zero : ‖(0:Phys × Phys)‖≤a := by simpa using ha.le
  have mass (w : ColumnSpace' S n) (hw : TwoHoleFormDomain X Y (δ/(l:ℝ)) w) : ‖w‖≤Real.sqrt (Q w 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (comparison w hw 0 0 zero zero).1
  have Euv := mul_le_mul (small u) (small v) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have uv := mul_le_mul (mass u hu) (mass v hv) (norm_nonneg _) (Real.sqrt_nonneg _)
  have sbd : ‖s‖ ≤ C₀*(Real.sqrt (Q u 0)*Real.sqrt (Q v 0)) := by
    dsimp only [s]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm u v).trans uv) h₀
  rw [eq]
  obtain ⟨smooth,bound⟩ := lift_pair_bound (d := d) s h.1
  refine ⟨smooth,bound.trans ?_⟩
  rw [add_mul]
  exact add_le_add (h.2.trans (mul_le_mul_of_nonneg_left Euv hK)) sbd

/-- In the same chart and with the same reference norm, every derivative of positive order of the
potential increment is a multiplier that the form bounds. The derivatives in the two tags are
chosen by the directions. -/
theorem exists_twoHole_form_chart {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ D ≥ (1:ℝ), ∃ L₀ : ℕ,
    ∀ d : ℕ, 0<d → ∃ K ≥ (0:ℝ), ∀ l (hl : 1 ≤ l), L₀≤l → ∀ (E : GroundCell M l hl) {n : ℕ}
      (hN : M.q*l^3=n+2) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    let Q (w : ColumnSpace' S n) (z : Phys × Phys) := E.twoHoleRegularForm hN g X Y (twoHoleSiteCharge M l hl X)
      (twoHoleSiteCharge M l hl Y) z.1 z.2 w+C*‖w‖^2
    (∀ w : ColumnSpace' S n, TwoHoleFormDomain X Y (δ/(l:ℝ)) w →
      ∀ z z' : Phys × Phys, ‖z‖≤a → ‖z'‖≤a → ‖w‖^2≤Q w z ∧ Q w z≤D*Q w z') ∧
    ∀ u v : ColumnSpace' S n, TwoHoleFormDomain X Y (δ/(l:ℝ)) u → TwoHoleFormDomain X Y (δ/(l:ℝ)) v →
    ∀ z : Phys × Phys, ‖z‖≤a → ∀ t : Fin d → Phys × Phys,
      let V := E.twoHolePotentialIncrement hN g X Y
      let W (p : TwoColumnIndex n) := ((iteratedFDeriv ℝ d (fun w => V w p.2.2.2) z t:ℝ):ℂ)*(conj (u p)*v p)
      Integrable W (twoTagColumnMeasure S n) ∧
      ‖∫ p, W p ∂twoTagColumnMeasure S n‖ ≤ K*(Real.sqrt (Q u 0)*Real.sqrt (Q v 0))*(∏ i, ‖t i‖) := by
  obtain ⟨δa,hδa,A⟩ := exists_twoHole_common_form_bounds M hne
  obtain ⟨δm,hδm,Mul⟩ := exists_twoHole_multiplier_jets M hne
  refine ⟨min δa δm,lt_min hδa hδm,?_⟩
  intro δ hδ small
  obtain ⟨a₀,ha₀,C,hC,D,hD,L₀,rows⟩ := A δ hδ (small.trans (min_le_left ..))
  obtain ⟨a₁,ha₁,Cm,_,L₁,mul⟩ := Mul δ hδ (small.trans (min_le_right ..))
  refine ⟨min a₀ a₁,lt_min ha₀ ha₁,C,hC,D,hD,max L₀ L₁,?_⟩
  intro d pos
  obtain ⟨K,hK,Rd⟩ := rows d
  refine ⟨K,hK,?_⟩
  intro l hl large E n hN g S X Y Q
  have hd := Rd l hl ((le_max_left ..).trans large) E hN g
  refine ⟨fun w hw z z' hz hz' =>
    hd.1 w hw z z' (hz.trans (min_le_left ..)) (hz'.trans (min_le_left ..)),?_⟩
  intro u v hu hv z hz t V W
  have pp := hd.2 u v hu hv z (hz.trans (min_le_left ..))
  have m := (mul l hl ((le_max_right ..).trans large) E hN g u v hu hv z
    ((norm_fst_le z).trans (hz.trans (min_le_right ..)))
    ((norm_snd_le z).trans (hz.trans (min_le_right ..)))).2 d t
  let B (w : Phys × Phys) := E.twoHoleShiftedFormPair hN g X Y C w.1 w.2 u v
  let Bm (w : Phys × Phys) := E.twoHoleShiftedFormPair hN g X Y Cm w.1 w.2 u v
  let s : ℂ := ((Cm-C:ℝ):ℂ)*inner ℂ u v
  have eq : Bm=B+(fun _ => s) := by
    funext w
    dsimp only [Bm,B,twoHoleShiftedFormPair,Pi.add_apply]
    dsimp only [s]
    push_cast
    ring
  have high : ContDiffAt ℝ d B z := pp.1.of_le (by simp)
  have shift : iteratedFDeriv ℝ d Bm z = iteratedFDeriv ℝ d B z := by
    rw [eq,iteratedFDeriv_add_apply high contDiffAt_const,iteratedFDeriv_const_of_ne pos.ne',Pi.zero_apply,add_zero]
  have readout : iteratedFDeriv ℝ d B z t = ∫ p, W p ∂twoTagColumnMeasure S n :=
    (congrArg (fun T : (Phys × Phys) [×d]→L[ℝ] ℂ => T t) shift.symm).trans (m.2 pos)
  refine ⟨m.1,?_⟩
  rw [←readout]
  exact ((iteratedFDeriv ℝ d B z).le_opNorm t).trans
    (mul_le_mul_of_nonneg_right pp.2 (Finset.prod_nonneg fun i _ => norm_nonneg (t i)))

end ThermalCrystals.Ground.GroundCell

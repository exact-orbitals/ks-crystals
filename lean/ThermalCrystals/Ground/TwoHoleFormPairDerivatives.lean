module

public import ThermalCrystals.Ground.TwoHoleFormPolarization

/-! # All mixed derivatives as bounded forms on the two-hole reference form domain -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology ComplexConjugate
namespace ThermalCrystals.Ground
open Interacting

/-- The complex polarization phases. -/
def polarPhase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
/-- The coefficients in the complex polarization formula. -/
def polarCoefficient : Fin 4 → ℂ := ![1/4, -1/4, -Complex.I/4, Complex.I/4]
/-- The phase-dependent sum of the two form vectors. -/
def polarMap (i : Fin 4) : ℝ →L[ℝ] ℂ := polarCoefficient i • Complex.ofRealCLM
/-- The corresponding quadratic norm. -/
def polarNorm := ∑ i : Fin 4, ‖polarMap i‖

theorem polarized_derivative_bound {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {z : D} (d : ℕ) (q : Fin 4 → D → ℝ)
    (b : D → ℂ) (eq : b =ᶠ[𝓝 z] (fun p => ∑ i : Fin 4, (polarMap i) (q i p)))
    (hq : ∀ i, ContDiffAt ℝ ∞ (q i) z) (A : Fin 4 → ℝ)
    (ha : ∀ i, ‖iteratedFDeriv ℝ d (q i) z‖ ≤ A i) :
    ContDiffAt ℝ ∞ b z ∧ ‖iteratedFDeriv ℝ d b z‖ ≤ polarNorm * ∑ i, A i := by
  let t (i : Fin 4) := (polarMap i) ∘ q i
  have sm (i : Fin 4) : ContDiffAt ℝ ∞ (t i) z := (polarMap i).contDiff.contDiffAt.comp z (hq i)
  have bnd (i : Fin 4) : ‖iteratedFDeriv ℝ d (t i) z‖ ≤ polarNorm*A i := by
    have hi : ‖polarMap i‖ ≤ polarNorm := Finset.single_le_sum (fun j _ => norm_nonneg (polarMap j)) (Finset.mem_univ i)
    exact ((polarMap i).norm_iteratedFDeriv_comp_left (hq i) (by simp)).trans
      (mul_le_mul hi (ha i) (norm_nonneg _) (by dsimp [polarNorm]; positivity))
  have eq' : b =ᶠ[𝓝 z] (fun p => ∑ i, t i p) := eq
  refine ⟨(ContDiffAt.sum fun i _ => sm i).congr_of_eventuallyEq eq',?_⟩
  rw [(eq'.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_fun_sum_apply (fun i _ => (sm i).of_le (by simp)), Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => bnd i)

theorem le_sqrt_mul_sqrt_of_scale {a b T H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T) (hH : 0 ≤ H)
    (scale : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s*t*T ≤ H*(s^2*a+t^2*b)) :
    T ≤ (2*H)*(Real.sqrt a*Real.sqrt b) := by
  by_cases ht : T=0
  · rw [ht];positivity
  have hp : 0 < T := lt_of_le_of_ne hT (Ne.symm ht)
  by_cases az : a=0
  · have q := scale ((H*b+1)/T) 1 (by positivity) zero_le_one
    rw [az,mul_zero,zero_add,one_pow,one_mul,mul_one,div_mul_cancel₀ _ ht] at q
    linarith
  by_cases bz : b=0
  · have q := scale 1 ((H*a+1)/T) zero_le_one (by positivity)
    rw [bz,mul_zero,add_zero,one_pow,one_mul,one_mul,div_mul_cancel₀ _ ht] at q
    linarith
  have A := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm az))
  have B := Real.sqrt_pos.mpr (lt_of_le_of_ne hb (Ne.symm bz))
  apply le_of_mul_le_mul_left (a := Real.sqrt b*Real.sqrt a) _ (mul_pos B A)
  have q := scale (Real.sqrt b) (Real.sqrt a) B.le A.le
  rw [Real.sq_sqrt hb,Real.sq_sqrt ha] at q
  calc _ ≤ _ := q
       _ = Real.sqrt b * Real.sqrt a * (2*H*(Real.sqrt a*Real.sqrt b)) := by
         calc _ = 2*H*(Real.sqrt a)^2*(Real.sqrt b)^2 := by rw [Real.sq_sqrt ha,Real.sq_sqrt hb];ring
              _ = _ := by ring

namespace GroundCell

/-- Every joint position derivative of the complex shifted form is bounded in
the two reference form norms. Both vectors may be arbitrary distinct exterior H¹ columns.
The radius and energy shift are common to all derivative orders. -/
theorem exists_twoHole_form_pair_derivatives {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ d : ℕ, ∃ K ≥ (0:ℝ), ∀ l (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    ∀ u v : ColumnSpace' S n, TwoHoleFormDomain X Y (δ/(l:ℝ)) u → TwoHoleFormDomain X Y (δ/(l:ℝ)) v →
    let Q₀ (w : ColumnSpace' S n) := E.twoHoleRegularForm hN g X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) 0 0 w+C*‖w‖^2
    let F (z : Phys × Phys) := E.twoHoleShiftedFormPair hN g X Y C z.1 z.2 u v
    ∀ z : Phys × Phys, ‖z.1‖≤a → ‖z.2‖≤a →
      ContDiffAt ℝ ∞ F z ∧ ‖iteratedFDeriv ℝ d F z‖ ≤ K*(Real.sqrt (Q₀ u)*Real.sqrt (Q₀ v)) := by
  obtain ⟨δd,hδd,D⟩ := exists_twoHole_positive_form_derivatives M hne
  obtain ⟨δi,hδi,I⟩ := exists_twoHole_coercive_chart M hne
  refine ⟨min δd δi,lt_min hδd hδi,?_⟩
  intro δ hδ small
  obtain ⟨ad,had,C,hC,Ld,deriv⟩ := D δ hδ (small.trans (min_le_left ..))
  obtain ⟨ai,hai,ci,_,Li,integ⟩ := I δ hδ (small.trans (min_le_right ..))
  let a := min ad ai/2
  have ha : 0 < a := by dsimp only [a];positivity
  have had' : a < ad := by dsimp only [a];linarith [min_le_left ad ai]
  have hai' : a < ai := by dsimp only [a];linarith [min_le_right ad ai]
  refine ⟨a,ha,C,hC,max Ld Li,?_⟩
  intro d
  obtain ⟨K,hK,bounds⟩ := deriv d
  let H := 4*polarNorm*K
  have hH : 0 ≤ H := by dsimp [H,polarNorm];positivity
  refine ⟨2*H,by positivity,?_⟩
  intro l hl large E n hN g S X Y u v hu hv Q₀ F z hx hy
  let V (p : Phys × Phys) := E.twoHoleRegularPotential hN g X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) p.1 p.2
  let Q (w : ColumnSpace' S n) (p : Phys × Phys) := E.twoHoleRegularForm hN g X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
    p.1 p.2 w+C*‖w‖^2
  let B (w t : ColumnSpace' S n) (p : Phys × Phys) := E.twoHoleShiftedFormPair hN g X Y C p.1 p.2 w t
  let Dom := TwoHoleFormDomain X Y (δ/(l:ℝ)) (S := S) (n := n)
  have hd := bounds l hl ((le_max_left ..).trans large) E hN g
  have hI := integ l hl ((le_max_right ..).trans large) E hN g
  have z0 : ‖(0 : Phys)‖ ≤ ad := by simpa using had.le
  have qi (p : Phys × Phys) (hp : ‖p‖<ai) (w : ColumnSpace' S n) (hw : Dom w) :
      Integrable (fun t : TwoColumnIndex n => V p t.2.2.2*‖w t‖^2) (twoTagColumnMeasure S n) :=
    (hI p.1 p.2 ((norm_fst_le p).trans hp.le) ((norm_snd_le p).trans hp.le) w hw).1
  have inside : z ∈ ball (0 : Phys × Phys) ai := mem_ball_zero_iff.mpr ((max_le hx hy).trans_lt hai')
  have bil (w t : ColumnSpace' S n) (hw : Dom w) (ht : Dom t) :
      ContDiffAt ℝ ∞ (B w t) z ∧ ‖iteratedFDeriv ℝ d (B w t) z‖ ≤ H*(Q₀ w+Q₀ t) := by
    let state (i : Fin 4) := w+polarPhase i • t
    let q (i : Fin 4) := Q (state i)
    have hst (i : Fin 4) : Dom (state i) := hw.add (ht.smul _)
    have hq (i : Fin 4) := (hd _ (hst i) z (hx.trans had'.le) (hy.trans had'.le)).2
    have eh (p : Phys × Phys) (hp : ‖p‖<ai) := E.twoHoleShiftedFormPair_polarization hN g X Y C (δ/(l:ℝ)) p.1 p.2 (qi p hp) hw ht
    have eq : B w t =ᶠ[𝓝 z] (fun p => ∑ i : Fin 4, (polarMap i) (q i p)) := by
      filter_upwards [isOpen_ball.mem_nhds inside] with p hp
      have id := (eh p (mem_ball_zero_iff.mp hp)).1
      dsimp only [B]
      rw [id,Fin.sum_univ_four]
      simp [polarMap,polarCoefficient,q,state,polarPhase,Q,Complex.ofReal_sub]
      ring
    obtain ⟨sm,bd⟩ := polarized_derivative_bound d q (B w t) eq (fun i => (hq i).1)
      (fun i => K*Q₀ (state i)) (fun i => (hq i).2)
    have hsum := (eh 0 (by simpa using hai)).2
    have hs : (∑ i, Q₀ (state i)) = 4*(Q₀ w+Q₀ t) := by
      rw [Fin.sum_univ_four]
      exact hsum
    rw [← Finset.mul_sum,hs] at bd
    exact ⟨sm,bd.trans_eq (by dsimp [H];ring)⟩
  have hbase (w : ColumnSpace' S n) (hw : Dom w) : 0 ≤ Q₀ w := (sq_nonneg _).trans (hd w hw (0,0) z0 z0).1
  obtain ⟨sm,_⟩ := bil u v hu hv
  refine ⟨sm,le_sqrt_mul_sqrt_of_scale (hbase u hu) (hbase v hv) (norm_nonneg _) hH ?_⟩
  intro s t hs ht
  have scaled := (bil ((s:ℂ) • u) ((t:ℂ) • v) (hu.smul _) (hv.smul _)).2
  have eq : B ((s:ℂ) • u) ((t:ℂ) • v) = (s*t) • F := by
    funext p
    dsimp only [B]
    rw [E.twoHoleShiftedFormPair_smul,Complex.conj_ofReal]
    change _ = ((s*t:ℝ):ℂ)*E.twoHoleShiftedFormPair hN g X Y C p.1 p.2 u v
    push_cast
    ring
  have scale (w : ColumnSpace' S n) (r : ℝ) (hr : 0 ≤ r) : Q₀ ((r:ℂ) • w) = r^2*Q₀ w := by
    simpa only [Q₀,Complex.norm_real,Real.norm_of_nonneg hr] using E.twoHoleShiftedForm_smul hN g X Y C 0 0 w (r:ℂ)
  rwa [eq,iteratedFDeriv_const_smul_apply (sm.of_le (by simp)),norm_smul,Real.norm_of_nonneg (mul_nonneg hs ht),
    scale u s hs,scale v t ht] at scaled

end GroundCell
end ThermalCrystals.Ground

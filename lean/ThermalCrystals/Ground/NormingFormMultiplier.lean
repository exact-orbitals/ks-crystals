import ThermalCrystals.Ground.NormingExteriorForm
import ThermalCrystals.Ground.NormingColumnWeight

/-! # Uniform spectator multipliers on the physical frozen form space -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private column_diag from ThermalCrystals.Ground.TwoHoleFormPolarization
open private norm_sq_column from ThermalCrystals.Ground.NormingColumnWeight
open private shift from ThermalCrystals.WardAbsorptionPilot

variable {S : Lattice} {n : ℕ}

/-- A bound on the entire physical gradient controls the full column error in IMS. -/
theorem normingColumn_gradient_bound {g : Rep n} (G : FirstDerivatives S g)
    (u : ColumnSpace' S n) {L : ℝ} (bound : ∀ q, ∑ i, ∑ j, (G.d i j q)^2 ≤ L) :
    (∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) u‖^2) ≤ L*‖u‖^2 := by
  let μ := columnMeasure' S n
  let cost (a : Rep n) (p : ColumnIndex' n) := (a p.2.2.2)^2 * ‖u p‖^2
  have rep (a : Rep n) : (fun p => ‖twoHoleColumnMult S a u p‖^2) =ᵐ[μ] cost a := by
    filter_upwards [twoHoleColumnMult_ae a u] with p hp
    simp [hp,cost,mul_pow,Real.norm_eq_abs]
  have hi (a : Rep n) : Integrable (cost a) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (twoHoleColumnMult S a u))).congr (rep a)
  have norm (a : Rep n) : ‖twoHoleColumnMult S a u‖^2 = ∫ p, cost a p ∂μ :=
    (norm_sq_column _).trans (integral_congr_ae (rep a))
  simp_rw [norm]
  rw [norm_sq_column u,←integral_const_mul]
  calc _ = ∫ p, ∑ i, ∑ j, cost (G.d i j) p ∂μ := by
             rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi (G.d i j)))]
             simp only [integral_finsetSum _ (fun j _ => hi (G.d _ j))]
       _ ≤ _ := by
         apply integral_mono (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi (G.d i j))))
           (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp u)).const_mul L)
         intro p
         simp only [cost,← Finset.sum_mul]
         exact mul_le_mul_of_nonneg_right (bound _) (sq_nonneg _)

private def complement (g : Rep n) : Rep n :=
  ⟨fun q => Real.sqrt (4-(g q)^2),by fun_prop⟩

private theorem complement_pos {g : Rep n} (hg : ∀ q, |g q|≤1) (q) : 0<4-(g q)^2 := by
  have := sq_le_sq' (abs_le.mp (hg q)).1 (abs_le.mp (hg q)).2
  nlinarith

private def complementD {g : Rep n} (G : FirstDerivatives S g) (hg : ∀ q, |g q|≤1) :
    FirstDerivatives S (complement g) where
  d i j := ⟨fun q => -(g q)/(complement g q)*G.d i j q,
    (g.continuous.neg.div (complement g).continuous
      (fun q => (Real.sqrt_pos.mpr (complement_pos hg q)).ne')).mul (G.d i j).continuous⟩
  first i j q t := by
    let z := shift S i j t q
    have h := (((G.first i j q t).pow 2).const_sub 4).sqrt (complement_pos hg z).ne'
    convert h using 1
    · rfl
    change -(g z)/Real.sqrt (4-(g z)^2)*G.d i j z = _
    change -(g z)/Real.sqrt (4-(g z)^2)*G.d i j z = -(2*(g z)^(2-1)*G.d i j z)/(2*Real.sqrt (4-(g z)^2))
    ring

private theorem complement_cost {g : Rep n} (G : FirstDerivatives S g) (hg : ∀ q, |g q|≤1)
    (q : SectorConfig n) :
    (∑ i, ∑ j, ((complementD G hg).d i j q)^2) ≤ ∑ i, ∑ j, (G.d i j q)^2 := by
  have hs := Real.sq_sqrt (complement_pos hg q).le
  have gs := sq_le_sq' (abs_le.mp (hg q)).1 (abs_le.mp (hg q)).2
  have hs' : (g q)^2≤(complement g q)^2 := by change _≤(Real.sqrt _)^2; nlinarith
  have coeff : (-(g q)/(complement g q))^2 ≤ 1 := by
    rw [div_pow,neg_sq]
    exact (div_le_one (sq_pos_of_pos (Real.sqrt_pos.mpr (complement_pos hg q)))).mpr hs'
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    change (-(g q)/(complement g q)*G.d i j q)^2 ≤ _
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) coeff

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "T" => Λ.supercell l hl
variable {hN : M.q*l^3=n+2} {c R : Cell} {δ C : ℝ}

private theorem eval_injective {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} (Q : Γ.NormingExteriorForm hN gr c R δ C) :
    Function.Injective Q.evaluation := by
  intro u v eq
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have h := Q.represents (u-v) (u-v)
  have z := Q.represents (0:Q.Carrier) (0:Q.Carrier)
  rw [map_sub,eq,sub_self] at h
  simp only [map_zero,inner_zero_left] at z
  exact h.trans z.symm

private theorem mult_ims {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} (Q : Γ.NormingExteriorForm hN gr c R δ C) {g : Rep n}
    (D : FirstDerivatives T g) (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (u v w : Q.Carrier) (vdef : Q.evaluation v=twoHoleColumnMult T g (Q.evaluation u))
    (wdef : Q.evaluation w=twoHoleColumnMult T g (Q.evaluation v)) :
    ‖v‖^2=(inner ℂ u w).re+1/2*∑ i, ∑ j, ‖twoHoleColumnMult T (D.d i j) (Q.evaluation u)‖^2 := by
  have dom : TwoHoleFormDomain c R δ (Q.evaluation u) := (Q.mem_domain_iff _).mpr ⟨u,rfl⟩
  have diag := congrArg Complex.re (Q.represents v v)
  rw [show (inner ℂ v v).re=_ from inner_self_eq_norm_sq (𝕜 := ℂ) v,column_diag,vdef] at diag
  have pair := congrArg Complex.re (Q.represents u w)
  simp only [twoHoleShiftedFormPair,Complex.add_re,Complex.re_ofReal_mul,wdef,vdef] at pair
  have sa := isSelfAdjoint_spectatorMul' (S := T) (g := fun p : ColumnIndex' n => g p.2.2.2)
    (g.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (fun p => g.norm_coe_le_norm p.2.2.2)
  have hs (x y : ColumnSpace' T n) : inner ℂ x (twoHoleColumnMult T g y)=inner ℂ (twoHoleColumnMult T g x) y :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp sa) x y).symm
  rw [hs,show (inner ℂ _ _).re=_ from inner_self_eq_norm_sq (𝕜 := ℂ) _] at pair
  have ims := Γ.twoHoleRegularForm_ims hN gr (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R)
    0 0 dom D symm
  dsimp only at ims
  linarith only [diag,pair,ims]

/-- A symmetric C¹ spectator gate of absolute value at most one costs at most its
full squared-gradient bound. The leading constant four comes from the smooth
partition g² + (√(4−g²))² = 4 and is independent of the physical system. -/
theorem normingExteriorForm_multiplier {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} (Q : Γ.NormingExteriorForm hN gr c R δ C)
    {g : Rep n} (G : FirstDerivatives T g) (range : ∀ q, |g q|≤1)
    (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    {L : ℝ} (bound : ∀ q, ∑ i, ∑ j, (G.d i j q)^2≤L) (u : Q.Carrier) :
    ∃ v : Q.Carrier, Q.evaluation v=twoHoleColumnMult T g (Q.evaluation u) ∧
      ‖v‖^2≤4*‖u‖^2+L*‖Q.evaluation u‖^2 := by
  let h := complement g
  let D := complementD G range
  have sy (π : Equiv.Perm (Fin n)) (q) : h (q ∘ π)=h q := by simp [h,complement,symm]
  have lift {f : Rep n} (F : FirstDerivatives T f) (sf : ∀ (π : Equiv.Perm (Fin n)) q, f (q ∘ π)=f q)
      (z : Q.Carrier) : ∃ v, Q.evaluation v = twoHoleColumnMult T f (Q.evaluation z) := by
    have hz := (Q.mem_domain_iff _).mpr ⟨z,rfl⟩
    exact (Q.mem_domain_iff _).mp (hz.mult F sf)
  obtain ⟨v,hv⟩ := lift G symm u
  obtain ⟨w,hw⟩ := lift G symm v
  obtain ⟨v',hv'⟩ := lift D sy u
  obtain ⟨w',hw'⟩ := lift D sy v'
  have part : w+w'=(4:ℂ)•u := by
    apply Γ.eval_injective Q
    rw [map_add,map_smul,hw,hw',hv,hv']
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (twoHoleColumnMult T g (twoHoleColumnMult T g (Q.evaluation u)))
        (twoHoleColumnMult T h (twoHoleColumnMult T h (Q.evaluation u))),
      Lp.coeFn_smul (4:ℂ) (Q.evaluation u),twoHoleColumnMult_ae g (twoHoleColumnMult T g (Q.evaluation u)),
      twoHoleColumnMult_ae h (twoHoleColumnMult T h (Q.evaluation u)),twoHoleColumnMult_ae g (Q.evaluation u),
      twoHoleColumnMult_ae h (Q.evaluation u)] with p ha hb h1 h2 h3 h4
    rw [ha,hb]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h1,h2,h3,h4]
    have eq : (g p.2.2.2)^2+(h p.2.2.2)^2=4 := by
      change _+(Real.sqrt _)^2=4
      rw [Real.sq_sqrt (complement_pos range _).le]
      ring
    have ec := congrArg Complex.ofReal eq
    push_cast at ec
    linear_combination (Q.evaluation u p)*ec
  have pairing := congrArg (fun z : Q.Carrier => (inner ℂ u z).re) part
  simp only [inner_add_right,Complex.add_re,inner_smul_right,inner_self_eq_norm_sq_to_K] at pairing
  norm_num [←Complex.ofReal_pow] at pairing
  exact ⟨v,hv,by
    have a := Γ.mult_ims Q G symm u v w hv hw
    have b := Γ.mult_ims Q D sy u v' w' hv' hw'
    have d := normingColumn_gradient_bound G (Q.evaluation u) bound
    have e := normingColumn_gradient_bound D (Q.evaluation u) (fun q => (complement_cost G range q).trans (bound q))
    linarith only [a,b,pairing,d,e,sq_nonneg ‖v'‖]⟩

end GroundCell
end ThermalCrystals.Ground

import ThermalCrystals.Ground.ShortFirstForm
import ThermalCrystals.Ground.ShortReceiver

/-! All first-tag Taylor tests and receiver gradient tests on the selected exterior form. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport GateKinetic
open private first_form_bound from ThermalCrystals.Ground.ShortFirstForm
open private lowerValue from ThermalCrystals.Ground.ShortTaylorTest
open private testedSymbol_inner from ThermalCrystals.Ground.ShortReceiverIntegral

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

def auxPlateau (η : NeutralSmear) (r s K : ℝ) (j : ℕ) (p : ColumnIndex' N(j)) : Prop :=
  twoHoleSymbol (cellPoint S(j) c) (cellPoint S(j) R) (16*s/(T.seq.size j:ℝ)) N(j) p = 1 ∧
  (T.seq.ensemble j).twoHoleCountSymbol c R p ≤ 3*K ∧
  (T.seq.ensemble j).twoHoleFieldSymbol η c R (centreCharge M c) (M.charge T.p.1) r p ≤ 3*K

def auxLift (green : T.TestGreen) (η : NeutralSmear) (r s β C K U B : ℝ) (j : ℕ)
    (Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
      (green j) (cellPoint S(j) c) (cellPoint S(j) R) (β/(T.seq.size j : ℝ)) C)
    (x : T.TestColumn j) : Prop :=
  (∃ θ : Q.Carrier, Q.evaluation θ = x ∧ ‖θ‖ ≤ B*U) ∧
  (∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → T.auxPlateau η r s K j p)

open Classical in
/-- A fixed physical column for the receiver derivative, also defined off the retained tail. -/
def auxReceiver (green : T.TestGreen) (j : ℕ) (ξ : T.TestColumn j) (i : Fin 3) :
    T.TestColumn j :=
  if h : MemLp (fun p => (T.receiverGradient green j i p : ℂ) * ξ p)
      2 (columnMeasure' S(j) N(j)) then h.toLp _ else 0

/-- The same form and bound work simultaneously for all auxiliary columns.
The positive orders include the three cusp tests even at degree zero. -/
def auxFormAt (green : T.TestGreen) (η : NeutralSmear) (r s β C K U B : ℝ)
    (j : ℕ) (ξ : T.TestColumn j) : Prop :=
  ∃ Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
      (green j) (cellPoint S(j) c) (cellPoint S(j) R) (β/(T.seq.size j : ℝ)) C,
    T.auxLift green η r s β C K U B j Q ξ ∧
    (∀ t, 1 ≤ t → t ≤ T.q+8 → ∀ ι : Fin t → Fin 3,
      T.auxLift green η r s β C K U B j Q (T.lowerTest green s j ξ t ι)) ∧
    (∀ i : Fin 3, T.auxLift green η r s β C K U B j Q (T.auxReceiver green j ξ i) ∧
      ⇑(T.auxReceiver green j ξ i) =ᵐ[columnMeasure' S(j) N(j)]
        fun p => (T.receiverGradient green j i p : ℂ) * ξ p)

/-- Restrict to the original four tests without changing the witness or the bound. -/
theorem aux_first {green : T.TestGreen} {η : NeutralSmear} {r s β C K U B : ℝ}
    {j : ℕ} {ξ : T.TestColumn j} (h : T.auxFormAt green η r s β C K U B j ξ) :
    T.firstFormAt green η r s β C K U B j ξ := by
  obtain ⟨Q,base,lower,_⟩ := h
  refine ⟨Q,?_⟩
  intro x hx
  rcases hx with rfl | ⟨k,rfl⟩
  · exact base
  · exact lower 1 le_rfl (by omega) (fun _ => k)

theorem aux_linear {green : T.TestGreen} {η : NeutralSmear} {r s β C K U B : ℝ}
    {j : ℕ} {ξ : T.TestColumn j} (h : T.auxFormAt green η r s β C K U B j ξ)
    (b : Fin (2*T.q+1)) (z : Chart T.q) (i : Fin 3) :
    T.linearRead green j ξ b z i = inner ℂ (T.auxReceiver green j ξ i)
      ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2) := by
  obtain ⟨_,_,_,grad⟩ := h
  rw [L2.inner_def]
  exact (integral_congr_ae (testedSymbol_inner
    ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2) (grad i).2)).symm

/-- Lift a real symbol that agrees on the detector support with a bounded
multiple of a symmetric gate. The evaluation retains the same physical support. -/
theorem aux_multiplier {green : T.TestGreen} {η : NeutralSmear} {r s β C K U B : ℝ}
    {j : ℕ} {ξ : T.TestColumn j}
    (Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
      (green j) (cellPoint S(j) c) (cellPoint S(j) R) (β/(T.seq.size j : ℝ)) C)
    (u : Q.Carrier) (eq : ξ = Q.evaluation u) (norm : ‖u‖ ≤ U)
    (supp : ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 → T.auxPlateau η r s K j p)
    (hB : 0 ≤ B) (f : ColumnIndex' N(j) → ℝ)
    {γ : Rep N(j)} (D : FirstDerivatives S(j) γ) (range : ∀ q, |γ q| ≤ 1)
    (perm : ∀ (π : Equiv.Perm (Fin N(j))) q, γ (q ∘ π) = γ q)
    (grad : ∀ q, ∑ i, ∑ k, (D.d i k q)^2 ≤ B)
    (agree : ∀ p, T.auxPlateau η r s K j p → f p = B * γ p.2.2.2) :
    ∃ x : T.TestColumn j,
      (⇑x =ᵐ[columnMeasure' S(j) N(j)] fun p => (f p : ℂ) * ξ p) ∧
      T.auxLift green η r s β C K U (max 1 (B * Real.sqrt (4+B))) j Q x := by
  obtain ⟨v,hv,cap⟩ := (T.seq.ensemble j).normingExteriorForm_multiplier Q D range perm grad u
  have ev : ‖Q.evaluation u‖ ≤ U :=
    (Q.evaluation.le_of_opNorm_le Q.contractive u).trans (by simpa using norm)
  let x := (B:ℂ) • twoHoleColumnMult S(j) γ ξ
  have act : ⇑x =ᵐ[columnMeasure' S(j) N(j)] fun p => (f p : ℂ) * ξ p := by
    filter_upwards [Lp.coeFn_smul (B:ℂ) (twoHoleColumnMult S(j) γ ξ),
      twoHoleColumnMult_ae γ ξ,supp] with p hmul hγ hp
    unfold x
    rw [hmul,Pi.smul_apply,smul_eq_mul,hγ]
    by_cases hz : ξ p = 0
    · simp [hz]
    rw [agree p (hp hz),Complex.ofReal_mul,mul_assoc]
  refine ⟨x,act,⟨(B:ℂ) • v,?_,?_⟩,?_⟩
  · change Q.evaluation ((B:ℂ) • v) = (B:ℂ) • twoHoleColumnMult S(j) γ ξ
    rw [map_smul,hv,← eq]
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
    exact first_form_bound hB (norm_nonneg _) norm (norm_nonneg _) ev (norm_nonneg _) cap
  · filter_upwards [act,supp] with p he hp nz
    exact hp fun hz => nz (he.trans (by rw [hz,mul_zero]))

/-- One application of the tag multiplier controls both families. -/
theorem aux_form (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ →
    ∃ ρ₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {ρ r : ℝ} (hη : GreenSmear ρ η.profile),
    ρ ≤ ρ₀ → 0 < r → r ≤ r₀ →
    ∀ K : ℝ, ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop,
    ∀ {green : T.TestGreen} {ε β C τ U : ℝ} {b : Fin (2*T.q+1)} {i : Fin 3}
      {ξ υ : T.TestColumn j}, T.sourcePair green η r s C K U j ξ υ →
      T.testAt green η hη r s ε β C K τ U b i j ξ →
    T.auxFormAt green η r s β C K U B j ξ := by
  obtain ⟨s₀,hs₀,tag⟩ := mult M c T.p T.r T.r T.pair (T.q+8) 1
  refine ⟨s₀,hs₀,?_⟩
  intro s hs small
  obtain ⟨_,_,ρ₀,hρ₀,r₀,hr₀,gate⟩ := tag s hs small
  refine ⟨ρ₀,hρ₀,r₀,hr₀,?_⟩
  intro η ρ r hη hρ hr cut K
  obtain ⟨J,B,hB,spec⟩ := gate η hη hρ r hr cut (3*K)
  refine ⟨max 1 (B * Real.sqrt (4+B)),zero_le_one.trans (le_max_left _ _),?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop J] with j hj
  intro green ε β C τ U b i ξ υ pair selected
  obtain ⟨Q,_,_,t,eq,_⟩ := selected
  have norm : ‖t.test‖ ≤ U := by
    have h := (le_add_of_nonneg_right (norm_nonneg t.image)).trans t.norm_bound
    have h' := (le_add_of_nonneg_right (norm_nonneg (Q.evaluation t.image))).trans h
    exact (le_add_of_nonneg_left (norm_nonneg (Q.evaluation t.test))).trans h'
  have supp : ∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 → T.auxPlateau η r s K j p :=
    pair.2.mono fun p hp nz => hp (Or.inl nz)
  have hU := (norm_nonneg _).trans norm
  obtain ⟨_,lower,receiver⟩ := spec _ hj (T.seq.size_pos j) (T.seq.ensemble j) (green j)
  refine ⟨Q,⟨⟨t.test,eq.symm,norm.trans (le_mul_of_one_le_left hU (le_max_left _ _))⟩,supp⟩,?_,?_⟩
  · intro d hd le ι
    obtain ⟨γ,D,range,perm,grad,agree⟩ := lower d hd le ι
    obtain ⟨x,act,hx⟩ := T.aux_multiplier (green := green) (β := β) (C := C)
      (j := j) Q t.test eq norm supp hB
      (fun p => T.lowerCoeff green j d ι p.2.2.2) D range perm grad agree
    have sharp : ⇑x =ᵐ[columnMeasure' S(j) N(j)] lowerValue T green s j ξ d ι := by
      filter_upwards [act,supp] with p hp h
      by_cases nz : ξ p = 0
      · exact hp.trans (by simp [lowerValue,nz])
      exact hp.trans (by rw [lowerValue,(h nz).1,Complex.ofReal_one,one_mul])
    have mem := (memLp_congr_ae sharp).mp (Lp.memLp x)
    have ident : T.lowerTest green s j ξ d ι = x := by
      rw [lowerTest,dite_eq_left mem]
      exact Lp.ext (mem.coeFn_toLp.trans sharp.symm)
    rw [ident]
    exact hx
  · intro k
    obtain ⟨γ,D,range,perm,grad,agree⟩ := receiver k
    obtain ⟨x,act,hx⟩ := T.aux_multiplier (green := green) (β := β) (C := C)
      (j := j) Q t.test eq norm supp hB
      (T.receiverGradient green j k) D range perm grad agree
    have mem := (memLp_congr_ae act).mp (Lp.memLp x)
    have ident : T.auxReceiver green j ξ k = x := by
      rw [auxReceiver,dite_eq_left mem]
      exact Lp.ext (mem.coeFn_toLp.trans act.symm)
    rw [ident]
    exact ⟨hx,act⟩

end ThermalCrystals.Ground.CFinalGDRetained

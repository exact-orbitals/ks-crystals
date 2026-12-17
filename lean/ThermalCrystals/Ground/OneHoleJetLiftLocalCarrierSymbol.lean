import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierWords
import ThermalCrystals.Ground.OneHoleJetLiftLocalTaylorSymbol

/-! # A uniform signed coefficient for every physical coordinate word

Localize the *form* multiplier before differencing. It is small on the
entire carrier, and on every half-gated input agrees with the original
signed physical increment after applying the adjoint. There is no
assumption on the ambient multiplication norm or on the weighted jet.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity
open private LiftRegularity.signed_rows from ThermalCrystals.Ground.OneHoleJetLiftLocalTaylorSymbol
attribute [local instance] InnerProductSpace.complexToReal

private theorem carrier_match {S : Lattice} {n : ℕ} {z : Cell} {a : ℝ} (ha : 0 < a)
    {b d : Rep n} (agree : ∀ p ∈ oneHoleSupport z a n, b p.2.2 = d p.2.2)
    {W : Rep n} {m : ℕ} {u : ColumnSpace S n}
    (gate : u ∈ Set.range (oneHoleLiftGateMap S z a W m)) :
    columnMult S b u = columnMult S d u := by
  by_contra hne1
  obtain ⟨f,rfl⟩ := gate
  apply hne1
  have eq : oneHoleLiftGateMap S z a W m f = oneHoleSmoothMask S n z a
      (gateCLM S n (oneHoleLiftPower (oneHoleSmoothRep z a n) W m) f) := by
    simp only [oneHoleLiftGateMap,ContinuousLinearMap.comp_apply,gateCLM_apply,
      oneHoleSmoothMask_eq_columnMult]
    exact columnMult_comm _ _ _
  rw [eq]
  let v := gateCLM S n (oneHoleLiftPower (oneHoleSmoothRep z a n) W m) f
  let u := oneHoleSmoothMask S n z a v
  apply Lp.ext
  filter_upwards [columnMult_ae b u,columnMult_ae d u,oneHoleSmoothMask_exterior S n z ha v]
    with p h g off
  change columnMult S b u p = columnMult S d u p
  rw [h,g]
  by_cases hp : p ∈ oneHoleSupport z a n
  · rw [agree p hp]
  · have zero : u p = 0 := off hp
    rw [zero,mul_zero,mul_zero]

/-- On a gated input the localized carrier row is the adjoint of the original signed
increment. Kept apart from the main statement so that its unifications have their own
budget. -/
private theorem carrier_symbol_read {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {S : Lattice} {n : ℕ} (I : F →L[ℝ] ColumnSpace S n)
    (G₀ Fw : Phys → F →L[ℝ] F) (χ : Phys → ℝ) (base : G₀ = fun x => (-χ x) • Fw x)
    (f : Phys → Rep n) (hF : ∀ x, Fw x = oneHoleCarrierMult I (f x))
    (x : Phys) (one : χ x = 1) (d : Rep n) (v : F)
    (eq : columnMult S (f x) (I v) = columnMult S d (I v)) :
    G₀ x v = I.adjoint (-columnMult S d (I v)) := by
  subst base
  change ((-χ x) • Fw x) v = _
  rw [one,neg_one_smul,ContinuousLinearMap.neg_apply,hF,oneHole_carrier_mult_apply,eq,map_neg]

theorem oneHole_carrier_symbol {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (R T : ℝ) (L : ℕ), 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs/4 ∧ 0 ≤ T ∧
    ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (shift : ℝ), T ≤ shift →
    ∀ Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
        (δ / 4 / (l : ℝ)) shift,
      let S := Λ.supercell l hl
      let z := cellPoint S c
      let a := δ / 2 / (l : ℝ)
      let I := Q.evaluation.restrictScalars ℝ
      ∃ G : List (Fin 3) → Phys → Q.Carrier →L[ℝ] Q.Carrier,
        OneHoleMatrixRows N B G ∧ G [] 0 = 0 ∧
        (∀ x v, ‖G [] x v‖ ≤ (1/4:ℝ)*‖v‖) ∧
        ∀ x ∈ ball (0:Phys) R, ∀ (W : Rep (spectators M l)) (m : ℕ) (v : Q.Carrier),
          I v ∈ Set.range (oneHoleLiftGateMap S z a W m) →
            G [] x v = I.adjoint (-columnMult S (E.oneHoleIncrementRep η hη c x) (I v)) := by
  by_contra hne2
  obtain ⟨θ,hθ,s,T,L,hs,sc,so,hT,jets⟩ := oneHole_carrier_pair_jets M c hc hδ η hη hr hfit hclear
  apply hne2
  let ψ : ContDiffBump (0 : Phys) := ⟨s/2,3*s/4,by positivity,by linarith⟩
  let χ : Cutoff 3 := ⟨⇑ψ,ψ.contDiff,ψ.hasCompactSupport,fun _ _ => trivial⟩
  have sub : tsupport (⇑χ) ⊆ ball (0:Phys) s := by
    change tsupport (⇑ψ) ⊆ _
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (show 3*s/4 < s by linarith)
  refine ⟨s/2,T,L,half_pos hs,(half_le_self hs.le).trans sc,(half_le_self hs.le).trans so,hT,?_⟩
  intro N
  choose D hD price using jets
  by_contra hne3
  obtain ⟨U,bd⟩ := (Set.finite_range (fun j : Fin (N+1) => D j.val)).bddAbove
  apply hne3
  let C := max (1/4:ℝ) U
  have hC : 0 ≤ C := le_trans (by norm_num : (0:ℝ) ≤ 1/4) (le_max_left _ _)
  by_contra hne4
  obtain ⟨A,hA,cap⟩ := oneHole_local_cap N χ
  apply hne4
  refine ⟨2^N*(A*C),by positivity,?_⟩
  intro l hl hL E g shift ht Q S z a I
  let f := E.oneHoleLowerWord θ hθ c
  let P := oneHoleCarrierMult I
  let F := fun w x => P (f w x)
  have nil : f [] = E.oneHoleIncrementRep θ hθ c := by
    funext x
    apply ContinuousMap.ext
    intro p
    rfl
  by_contra hne5
  obtain ⟨agree,root⟩ := price 0 l hl hL E g shift ht Q
  apply hne5
  have small (x : Phys) (hx : x ∈ ball (0:Phys) s) (v : Q.Carrier) :
      ‖F [] x v‖ ≤ (1/4:ℝ)*‖v‖ := by
    unfold F P
    rw [nil]
    apply oneHole_carrier_mult_bound I _ (by norm_num : (0:ℝ) ≤ 1/4)
    intro u y
    obtain ⟨p,h⟩ := root u y
    obtain ⟨_,_,eq,hp⟩ := h x (mem_ball_zero_iff.mp hx).le
    change ‖inner ℂ (Q.evaluation u) (columnMult S _ (Q.evaluation y))‖ ≤ _
    rw [eq]
    exact hp
  have paid (w : List (Fin 3)) (len : w.length ≤ N) (x : Phys) (hx : x ∈ ball (0:Phys) s)
      (v : Q.Carrier) : ‖F w x v‖ ≤ C*‖v‖ := by
    by_cases hw : w = []
    · subst w
      exact (small x hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    let j : Fin (N+1) := ⟨w.length,by omega⟩
    have le : D w.length ≤ C := (bd ⟨j,rfl⟩).trans (le_max_right _ _)
    apply oneHole_carrier_mult_bound I (f w x) hC
    intro u y
    obtain ⟨p,h⟩ := (price w.length l hl hL E g shift ht Q).2 u y
    have same (t : Phys) (hmem : t ∈ ball (0:Phys) s) := h t (mem_ball_zero_iff.mp hmem).le
    exact (oneHole_carrier_word_price E c θ hθ (Q.evaluation u) (Q.evaluation y) (P := p)
      (fun t hmem => ⟨(same t hmem).1,(same t hmem).2.2.1⟩) w hw x hx).trans
        ((same x hx).2.1.trans (mul_le_mul_of_nonneg_right le (by positivity)))
  by_contra hne6
  obtain ⟨G,base,rows⟩ := LiftRegularity.signed_rows (N := N) hC hA F
    (fun w => P.continuous.comp (E.oneHoleLowerWord_continuous θ hθ c w))
    (fun w x => oneHole_carrier_mult_sym I (f w x))
    (fun w i x => P.hasFDerivAt.comp_hasDerivAt 0 (E.oneHoleLowerWord_line θ hθ c w i x))
    paid N [] (by simp) χ sub cap
  apply hne6
  refine ⟨G,rows,?_,?_,?_⟩
  · have zero : E.oneHoleIncrementRep θ hθ c 0 = 0 := by
      apply ContinuousMap.ext
      intro q
      rw [GroundCell.oneHoleIncrementRep_apply,sub_self] <;> rfl
    have z0 : f [] 0 = 0 := (congrFun nil 0).trans zero
    rw [base]
    change (-χ 0) • P (f [] 0) = 0
    exact (congrArg (fun r => (-χ 0) • P r) z0).trans
      ((congrArg (fun T => (-χ 0) • T) (map_zero P)).trans (smul_zero _))
  · intro x v
    rw [base]
    change ‖((-χ x) • F [] x) v‖ ≤ _
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_neg]
    by_cases hx : x ∈ tsupport (⇑χ)
    · have le : |χ x| ≤ 1 := (abs_of_nonneg (show 0 ≤ ψ x from ψ.nonneg)).trans_le ψ.le_one
      exact (mul_le_of_le_one_left (norm_nonneg _) le).trans (small x (sub hx) v)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero,zero_mul]
      positivity
  intro x hx W m v hv
  have flat : χ x = 1 := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
    (mem_ball_zero_iff.mp hx).le)
  have ha : 0 < a := div_pos (half_pos hδ) (Nat.cast_pos.mpr (show 0 < l from hl))
  have eq := carrier_match ha (agree x ((mem_ball_zero_iff.mp hx).le.trans (half_le_self hs.le))) hv
  exact carrier_symbol_read I (G []) (F []) (⇑χ) base (E.oneHoleIncrementRep θ hθ c)
    (fun y => congrArg P (congrFun nil y)) x flat _ v eq

end ThermalCrystals.Ground

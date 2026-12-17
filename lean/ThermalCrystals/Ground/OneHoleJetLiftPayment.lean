import ThermalCrystals.Ground.OneHoleJetLiftProduct
import ThermalCrystals.Ground.OneHoleJetLiftTagBudget
import ThermalCrystals.Ground.OneHoleJetLiftRadialLower
import ThermalCrystals.Ground.OneHoleJetIncrementSplitAngular

/-! # Original tag payment for the first derivative of the gauged forcing

Each summand of the signed product rule uses one extra field power. The
differentiated symbol uses only value mass, and the differentiated ket
uses the matched original-tag kinetic estimate with an extra factor r².
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private power_apply from ThermalCrystals.Ground.OneHoleJetLiftPower
attribute [local instance] InnerProductSpace.complexToReal

private theorem tag_cost {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (r_obs : ℝ) (z : Cell) (a : ℝ) (p q m : ℕ)
    (β : Rep (spectators M l)) {C : ℝ}
    (hβ : ∀ t, oneHoleSmoothRep z a (spectators M l) t ≠ 0 →
      |β t| ≤ C * E.oneHoleFieldFn η c r_obs (fun j => (t j).1))
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) :
    let S := Λ.supercell l hl
    let W := E.oneHoleWeightRep η hη c r_obs p q
    let T := E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q
    ‖oneHoleLiftGateMap S z a W m (columnMult S β v)‖ ≤
      C * ‖oneHoleLiftGateMap S z a T m v‖ := by
  intro S W T
  let n := spectators M l
  let b := oneHoleSmoothRep z a n
  let X := oneHoleLiftPower b W m
  let Y := oneHoleLiftPower b T m
  change ‖gateCLM S n X (oneHoleSmoothMask S n z a (columnMult S β v))‖ ≤
    C * ‖gateCLM S n Y (oneHoleSmoothMask S n z a v)‖
  rw [gateCLM_apply,gateCLM_apply,oneHoleSmoothMask_eq_columnMult,
    oneHoleSmoothMask_eq_columnMult,columnMult_comm b β v,← columnMult_gate_mul X β]
  refine norm_columnMult_dominated ?_ v
  intro t ht
  let F := E.oneHoleFieldFn η c r_obs (fun j => (t j).1)
  have pos : 1 ≤ F := E.one_le_oneHoleFieldFn η c r_obs _
  have step : T t = W t * F := by
    dsimp only [W,T,F]
    rw [E.oneHoleWeightRep_apply,E.oneHoleWeightRep_apply,Real.rpow_natCast,
      Real.rpow_natCast,Real.rpow_natCast,pow_succ]
    ring
  have y : Y t = X t * F := by
    dsimp only [X,Y]
    rw [power_apply,power_apply,step,mul_assoc]
  change |X t * β t| ≤ C * |Y t|
  rw [abs_mul,y,abs_mul,abs_of_nonneg (zero_le_one.trans pos),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hβ t ht) (abs_nonneg _)

private theorem two_cost {H : Type*} [NormedAddCommGroup H] (u v w : Phys → H)
    {r C J U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (mv : AEStronglyMeasurable v volume)
    (val : (∫⁻ x in ball (0 : Phys) r, ‖v x‖ₑ^2) ≤ ENNReal.ofReal U)
    (grad : (∫⁻ x in ball (0 : Phys) r, ‖w x‖ₑ^2) ≤ ENNReal.ofReal V)
    (bound : ∀ᵐ x ∂volume, x ∈ ball 0 r → ‖u x‖ ≤ C*‖v x‖ + J*‖w x‖) :
    (∫⁻ x in ball (0 : Phys) r, ‖u x‖ₑ^2) ≤ ENNReal.ofReal (2*(C^2*U+J^2*V)) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_add (mul_nonneg (sq_nonneg C) hU) (mul_nonneg (sq_nonneg J) hV),
    ENNReal.ofReal_mul (sq_nonneg C), ENNReal.ofReal_mul (sq_nonneg J)]
  refine le_trans ?_ (mul_le_mul' le_rfl
    (add_le_add (mul_le_mul' le_rfl val) (mul_le_mul' le_rfl grad)))
  rw [← lintegral_const_mul' _ _ (show ENNReal.ofReal (C^2) ≠ ⊤ from ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ (show ENNReal.ofReal (J^2) ≠ ⊤ from ENNReal.ofReal_ne_top),
    ← lintegral_add_left' ((mv.restrict.eNorm.pow_const 2).const_mul _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae bound] with x hx h
  have est : ‖u x‖^2 ≤ 2*(C^2*‖v x‖^2 + J^2*‖w x‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (h hx) 2, sq_nonneg (C*‖v x‖-J*‖w x‖)]
  have e := ENNReal.ofReal_le_ofReal est
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_add (mul_nonneg (sq_nonneg C) (sq_nonneg _))
      (mul_nonneg (sq_nonneg J) (sq_nonneg _)),
    ENNReal.ofReal_mul (sq_nonneg C), ENNReal.ofReal_mul (sq_nonneg J)] at e
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using e

private theorem radial_of_axes {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (du : Fin 3 → Column 3 H) {r A : ℝ}
    (bound : ∀ i, (∫⁻ x in ball (0 : Phys) r, ‖du i x‖ₑ^2) ≤ ENNReal.ofReal A) :
    (∫⁻ x in ball (0 : Phys) r, ‖radialGradientField (fun i => du i) x‖ₑ^2) ≤
      ENNReal.ofReal (3*A) := by
  calc
    _ ≤ ∫⁻ x in ball (0 : Phys) r, ∑ i, ‖du i x‖ₑ^2 := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : Phys))] with x hx
      have est : ‖radialGradientField (fun i => du i) x‖^2 ≤ ∑ i, ‖du i x‖^2 := by
        rw [← radial_rotation_energy_pointwise (fun i => ⇑(du i)) hx]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have e := ENNReal.ofReal_le_ofReal est
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] at e
      simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using e
    _ ≤ _ := by
      rw [lintegral_finsetSum' _ (fun i _ => (Lp.memLp (du i)).aestronglyMeasurable.restrict.eNorm.pow_const 2),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat]
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)

/-- Radial square of the signed weighted physical increment on one concentric
ball, simultaneously for all fixed weight powers and all sufficiently large cells. -/
theorem oneHole_lift_radial_paid {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧ ∀ p q m : ℕ,
      ∃ (A : ℝ) (L : ℕ), 0 ≤ A ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+2)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        ∃ (u : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
          HasHilbertWeakGradientN u (fun i => du i) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 r →
            u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (b (E.chartColumn c x)))) ∧
          (∫⁻ x in ball (0 : Phys) r, ‖radialGradientField (fun i => du i) x‖ₑ^2) ≤
            ENNReal.ofReal A := by
  obtain ⟨r,hR,hrc,hro,kin⟩ := oneHole_tag_gradient_budget M c hc hδ η hη hr hfit hclear
  obtain ⟨C,L₂,hC,der⟩ := oneHole_lower_four_half M c hc hδ η hη hr hfit hclear
  obtain ⟨J,L₃,hJ,val⟩ := oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear
  refine ⟨r,hR,hrc,hro,?_⟩
  intro p q m
  obtain ⟨V,L₀,hV,gr⟩ := kin (p+1) q m
  obtain ⟨U,L₁,hU,ma⟩ := oneHole_tag_power_mass M c hc hδ η hη hr hfit hclear r (p+1) q
  refine ⟨3*(2*(C^2*U+(J*r)^2*V)), max (max L₀ L₁) (max L₂ L₃), by positivity, ?_⟩
  intro l hl hL E S n z W K b
  obtain ⟨h01,h23⟩ := max_le_iff.mp hL
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp h01
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h23
  obtain ⟨P,g,weak,read,pay⟩ := gr l hl h₀ E
  obtain ⟨u,du,w,rep,drep⟩ := oneHole_increment_product E η hη c hR K P g weak
  refine ⟨u,du,w,?_,?_⟩
  · filter_upwards [rep,read] with x hu hp hx
    rw [hu hx,hp hx]
  let a := δ / 2 / (l : ℝ)
  let T := E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q
  let N := (oneHoleLiftGateMap S z a T (m+2)).restrictScalars ℝ
  apply radial_of_axes du
  intro i
  refine two_cost (⇑(du i)) (fun x => N (P x)) (fun x => N (g i x))
    (C := C) (J := J*r) hU hV (N.comp_memLp' (Lp.memLp P)).aestronglyMeasurable
    (ma l hl h₁ E P read (m+2)) (pay i) ?_
  filter_upwards [drep i] with x h hx
  have rx : ‖x‖ < r := mem_ball_zero_iff.mp hx
  have ox := rx.trans_le hro
  rw [h hx,norm_neg,map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact tag_cost E η hη c r_obs z a p q (m+2)
      (E.oneHoleLowerWord η hη c [i] x)
      (C := C) (fun t ht => der l hl h₂ E t ht x ox [i] (by simp)) (P x)
  · refine tag_cost E η hη c r_obs z a p q (m+2)
      (E.oneHoleIncrementRep η hη c x) (C := J*r) ?_ (g i x)
    intro t ht
    exact (val l hl h₃ E t ht x ox).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left rx.le hJ) (zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _)))

/-- The complete cut forcing admits one weak derivative in the lifted space.
The bound is uniform in the cell, for any mode on a smaller concentric ball.
This supplies the forcing input for the second mixed graph estimate. -/
theorem oneHole_lift_higher_forcing_paid {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D : ℝ) (d p q m : ℕ),
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+2)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R → (∀ X, |φ X| ≤ D) →
            (∀ i X, |cutDeriv i φ X| ≤ D) → (∀ i j X, |cutDeriv j (cutDeriv i φ) X| ≤ D) →
              ∃ dg : Fin (2*d+3) → Column (2*d+3) (ColumnSpace S (spectators M l)),
                HasHilbertWeakGradientN (tagMaskedColumn φ K
                  (originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w)) (fun i => dg i) ∧ ∀ i, ‖dg i‖ ≤ B := by
  refine Exists.elim (oneHole_lift_radial_paid M c hc hδ η hη hr hfit hclear)
    (fun r radial => ?_)
  refine ⟨r,radial.1,radial.2.1,radial.2.2.1,?_⟩
  intro R hR hRr shift D d p q m
  have sub : ball (0 : Phys) R ⊆ ball 0 r := ball_subset_ball hRr
  refine Exists.elim (radial.2.2.2 p q m) (fun A byMass => ?_)
  refine Exists.elim byMass (fun L₀ pay => ?_)
  refine Exists.elim (oneHole_lift_higher_forcing_of_radial_gradient M c hc hδ η hη hr
    hfit hclear hR (hRr.trans radial.2.2.1) shift D d p q m pay.1) (fun B byForce => ?_)
  refine Exists.elim byForce (fun L₁ force => ?_)
  refine ⟨B,max L₀ L₁,force.1,?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode φ inside hφ hdφ hddφ
  have limits := max_le_iff.mp hL
  have applyRow := force.2 l hl limits.2 E g Q a χ w F mode φ inside hφ hdφ hddφ
  refine Exists.elim (pay.2 l hl limits.1 E) (fun u byGrad => ?_)
  refine Exists.elim byGrad (fun du row => ?_)
  let b := oneHoleSmoothMask S (spectators M l) z (δ / 4 / (l : ℝ))
  have rep : ∀ᵐ x ∂volume, x ∈ ball 0 R →
      u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (b (E.chartColumn c x))) :=
    row.2.1.mono fun _ h hx => h (sub hx)
  have mass : (∫⁻ x in ball (0 : Phys) R, ‖radialGradientField (fun i => du i) x‖ₑ^2) ≤
      ENNReal.ofReal A := (lintegral_mono_set sub).trans row.2.2
  exact applyRow u du row.1 rep mass

end ThermalCrystals.Ground

import ThermalCrystals.Ground.ColdWeightedHessian
import ThermalCrystals.Ground.GroundFieldBudget

/-! # Absorption of the count-weighted ground Hessian

A finite cover extends the ground count moment to every fixed physical radius.
The truncated ground integration-by-parts estimate controls the tagged kinetic
energy. The square-root term is absorbed after a second finite cover of the
collar by core windows. The field estimate uses the ground configuration law. -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate TaggedHessian

/-- A uniform pure polynomial count moment at any fixed radius, for all finite
truncations of the actual ground probabilities. -/
theorem ground_window_count_moment {Λ : Lattice} {M : NeutralMotif Λ}
    (moment : GroundCountExpMoment M) (ρ : ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, Γ.weight t *
        ∫ q, (1 + taggedCount (radialCoreBall (Λ.supercell l hl) y ρ) q)^p * ‖Γ.cell.ψ t q‖^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤ C := by
  classical
  obtain ⟨r, hr, c, hc, D, hD, mom⟩ := moment
  obtain ⟨V₀, hV₀⟩ := exists_finset_ball_cover ρ hr
  let V := insert (0:Phys) V₀
  have hV : closedBall (0:Phys) ρ ⊆ ⋃ v ∈ V, closedBall v r :=
    hV₀.trans (biUnion_subset_biUnion_left (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
  have hK : 1 ≤ V.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  have hden : 0 < 1 - Real.exp (-c/2) := by
    have : Real.exp (-c/2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let E := D / (1 - Real.exp (-c/2))
  have hE : 0 ≤ E := div_nonneg hD.le hden.le
  let b := c/2
  have hb : 0 < b := by positivity
  let Mb := ((p+1).factorial * Real.exp (2*b) / b^(p+1)) * E
  have hMb : 0 ≤ Mb := by positivity
  let K : ℝ := V.card
  refine ⟨K^p * (K * Mb), by positivity, fun {l} {hl} Γ y J => ?_⟩
  let S := Λ.supercell l hl
  let μ := fermionConfigMeasure S (M.q*l^3)
  let W := radialCoreBall S y ρ
  let n (v : Phys) (q : SectorConfig (M.q*l^3)) : ℝ := taggedCount (radialCoreBall S (y + v) r) q
  have hcov := radialCoreBall_cover S y hV
  have point (q : SectorConfig (M.q*l^3)) :
      (1 + taggedCount W q)^p ≤ K^p * ∑ v ∈ V, (1 + n v q)^(p+1) := by
    have h1 : 1 + taggedCount W q ≤ ∑ v ∈ V, (1 + n v q) := by
      have := (taggedCount_mono' hcov q).trans (taggedCount_biUnion_le V _ q)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (1:ℝ) ≤ V.card := by exact_mod_cast hK
      linarith
    have h0 : 1 ≤ 1 + taggedCount W q := by linarith [taggedCount_nonneg' W q]
    calc (1 + taggedCount W q)^p ≤ (1 + taggedCount W q)^(p+1) := pow_le_pow_right₀ h0 (by omega)
      _ ≤ (∑ v ∈ V, (1 + n v q))^(p+1) := pow_le_pow_left₀ (by linarith) h1 _
      _ ≤ _ := pow_sum_le_card_mul_sum_pow (fun v _ => by linarith [taggedCount_nonneg' (radialCoreBall S (y + v) r) q]) p
  have each (v : Phys) : ∑ t ∈ Finset.range J, Γ.weight t *
      ∫ q, (1 + n v q)^(p+1) * ‖Γ.cell.ψ t q‖^2 ∂μ ≤ Mb := by
    obtain ⟨sm, tb⟩ := Γ.window_moment_bound (p+1) (measurableSet_radialCoreBall S (y+v) r) hb
      subset_rfl (mom Γ (y+v)).2
    refine le_trans ?_ tb
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) (Summable.sum_le_tsum _
      (fun t _ => mul_nonneg (Γ.weight_nonneg _) (integral_nonneg fun q => by
        have : 0 ≤ WardPilot.patchN (radialCoreBall S (y+v) r) q := Nat.cast_nonneg _
        positivity)) sm)
    rfl
  have hint (v : Phys) (t : ℕ) := count_moment_integrable S (measurableSet_radialCoreBall S (y+v) r) (p+1) (Γ.cell.ψ t)
  calc ∑ t ∈ Finset.range J, Γ.weight t * ∫ q, (1 + taggedCount W q)^p * ‖Γ.cell.ψ t q‖^2 ∂μ
      ≤ ∑ t ∈ Finset.range J, Γ.weight t *
          (K^p * ∑ v ∈ V, ∫ q, (1 + n v q)^(p+1) * ‖Γ.cell.ψ t q‖^2 ∂μ) := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (Γ.weight_nonneg _)
        rw [← integral_finsetSum _ fun v _ => hint v t, ← integral_const_mul]
        refine integral_mono (count_moment_integrable S (measurableSet_radialCoreBall S y ρ) p _)
          ((integrable_finsetSum _ fun v _ => hint v t).const_mul _) fun q => ?_
        dsimp only
        calc (1 + taggedCount W q)^p * ‖Γ.cell.ψ t q‖^2
            ≤ (K^p * ∑ v ∈ V, (1 + n v q)^(p+1)) * ‖Γ.cell.ψ t q‖^2 :=
              mul_le_mul_of_nonneg_right (point q) (sq_nonneg _)
          _ = _ := by rw [mul_assoc, Finset.sum_mul]
    _ = K^p * ∑ v ∈ V, ∑ t ∈ Finset.range J, Γ.weight t *
          ∫ q, (1 + n v q)^(p+1) * ‖Γ.cell.ψ t q‖^2 ∂μ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => by ring
    _ ≤ K^p * ∑ _v ∈ V, Mb := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => each v) (by positivity)
    _ = K^p * (K * Mb) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The diagonal Hessian part of the weighted ground bound. -/
def GroundWeightedTagHessBound {Λ : Lattice} (M : NeutralMotif Λ) (m : ℕ) : Prop :=
  ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
    (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, Γ.weight t *
        weightedTagHess (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
          (countWindow (Λ.supercell l hl) y R) m (Γ.cell.ψ t) ≤ H

/-- Transfer after the local gradient and field terms have been estimated. -/
def GroundWeightedHessianPreAbsorption {Λ : Lattice} (M : NeutralMotif Λ) (m : ℕ) : Prop :=
  ∀ (a R : ℝ) (ha : 0 < a), 0 < R → ∃ (b : ℝ) (hb : 0 < b) (A D : ℝ), 0 ≤ D ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl) (y : Phys) (J : ℕ),
      ∑ t ∈ Finset.range J, Γ.weight t *
          weightedTagHess (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
            (countWindow (Λ.supercell l hl) y R) m (Γ.cell.ψ t) ≤
        A + D * Real.sqrt (∑ t ∈ Finset.range J, Γ.weight t *
          weightedTagHess (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y hb).val ∅ 0 (Γ.cell.ψ t))

/-- A finite cover bounds the collar Hessian by a multiple of the supremum over core
centres, giving a scalar quadratic inequality uniform in both the cell and truncation. -/
theorem groundWeightedTagHessBound_of_preAbsorption {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    (pre : GroundWeightedHessianPreAbsorption M m) : GroundWeightedTagHessBound M m := by
  classical
  intro a R ha hR
  obtain ⟨b, hb, A, D, hD, ev⟩ := pre a R ha hR
  obtain ⟨V₀, hV₀⟩ := exists_finset_ball_cover (2*b) ha
  let V := insert (0:Phys) V₀
  have hV : closedBall (0:Phys) (2*b) ⊆ ⋃ v ∈ V, closedBall v a :=
    hV₀.trans (biUnion_subset_biUnion_left (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
  let K : ℝ := V.card
  have hK : 0 < K := by
    have : 0 < V.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
    exact Nat.cast_pos.mpr this
  refine ⟨2*|A| + D^2*K, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show 0 < 2*(a+b) by positivity)] with l hev hfit hl Γ y J
  let S := Λ.supercell l hl
  have fita : 2*a < greenInjectivityRadius S := by have := hfit hl; linarith
  have fitb : 2*b < greenInjectivityRadius S := by have := hfit hl; linarith
  let p := Γ.weight
  have hp (t : ℕ) : 0 ≤ p t := (Γ.weight_nonneg _)
  let Nn : ℝ := ((M.q*l^3 : ℕ) : ℝ)
  let F : Phys → ℝ := fun z => ∑ t ∈ Finset.range J, p t *
    weightedTagHess S (physicalCountProfile S z ha).val (countWindow S z R) m (Γ.cell.ψ t)
  let one : C(Cell, ℝ) := ContinuousMap.const Cell ((1 + Nn)^m)
  let T : ℝ := ∑ t ∈ Finset.range J, p t * weightedTagHess S one ∅ 0 (Γ.cell.ψ t)
  have F0 (z : Phys) : 0 ≤ F z := Finset.sum_nonneg fun t _ => mul_nonneg (hp t)
    (weightedTagHess_nonneg S _ (profile_nonneg S z ha fita) _ _ _)
  have FT (z : Phys) : F z ≤ T := by
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp t)
    refine weightedTagHess_le S _ (profile_nonneg S z ha fita) _ _ one MeasurableSet.empty 0
      (fun q i => ?_) _
    have h := taggedCount_le (countWindow S z R) q
    simp only [one, ContinuousMap.const_apply, pow_zero, mul_one]
    calc _ ≤ 1 * (1 + Nn)^m := mul_le_mul (profile_le_one S z ha fita _)
          (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_nonneg (by linarith) _) zero_le_one
      _ = _ := one_mul _
  have bdd : BddAbove (Set.range F) := ⟨T, by rintro _ ⟨z, rfl⟩; exact FT z⟩
  let s := ⨆ z, F z
  have Fs (z : Phys) : F z ≤ s := le_ciSup bdd z
  have s0 : 0 ≤ s := (F0 y).trans (Fs y)
  -- the collar Hessian about any centre is at most `K s`
  have collar (z : Phys) : (∑ t ∈ Finset.range J, p t *
      weightedTagHess S (physicalCountProfile S z hb).val ∅ 0 (Γ.cell.ψ t)) ≤ K * s := by
    let θs : C(Cell, ℝ) := ∑ v ∈ V, (physicalCountProfile S (z + v) ha).val
    have hθs : ⇑θs = fun x => ∑ v ∈ V, (physicalCountProfile S (z + v) ha).val x := by
      funext x; simp [θs, ContinuousMap.sum_apply]
    have step (t : ℕ) : weightedTagHess S (physicalCountProfile S z hb).val ∅ 0 (Γ.cell.ψ t) ≤
        ∑ v ∈ V, weightedTagHess S (physicalCountProfile S (z + v) ha).val (countWindow S (z + v) R) m
          (Γ.cell.ψ t) := by
      calc _ ≤ weightedTagHess S θs ∅ 0 (Γ.cell.ψ t) :=
            weightedTagHess_le S _ (profile_nonneg S z hb fitb) _ _ θs MeasurableSet.empty 0
              (fun q i => by
                simp only [pow_zero, mul_one, hθs]
                exact profile_le_cover_sum S z ha hb hV fitb fita _) _
        _ = ∑ v ∈ V, weightedTagHess S (physicalCountProfile S (z + v) ha).val ∅ 0 (Γ.cell.ψ t) := by
            rw [hθs]; exact weightedTagHess_sum S V _ MeasurableSet.empty 0 _
        _ ≤ _ := Finset.sum_le_sum fun v _ =>
            weightedTagHess_le S _ (profile_nonneg S (z + v) ha fita) _ _ _
              (measurableSet_radialCoreBall S (z + v) (2*R)) m (fun q i => by
                simp only [pow_zero, mul_one]
                exact le_mul_of_one_le_right (profile_nonneg S (z + v) ha fita _)
                  (one_le_pow₀ (by linarith [(taggedCount_le (countWindow S (z + v) R) q).1]))) _
    calc _ ≤ ∑ t ∈ Finset.range J, p t * ∑ v ∈ V, weightedTagHess S (physicalCountProfile S (z + v) ha).val
          (countWindow S (z + v) R) m (Γ.cell.ψ t) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (step t) (hp t)
      _ = ∑ v ∈ V, F (z + v) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ _v ∈ V, s := Finset.sum_le_sum fun v _ => Fs (z + v)
      _ = K * s := by rw [Finset.sum_const, nsmul_eq_mul]
  have each (z : Phys) : F z ≤ A + D * Real.sqrt (K * s) :=
    (hev hl Γ z J).trans (by gcongr; exact collar z)
  have hs : s ≤ A + D * Real.sqrt (K * s) := ciSup_le each
  have hKs : 0 ≤ K * s := mul_nonneg hK.le s0
  set r := Real.sqrt (K * s) with hr
  have r2 : r^2 = K * s := Real.sq_sqrt hKs
  have amgm : 2*D*r ≤ D^2*K + s := by
    have h1 : 0 ≤ K * (D^2*K + s - 2*D*r) := by nlinarith [sq_nonneg (D*K - r)]
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hK (by linarith : D^2*K + s - 2*D*r < 0)
    linarith
  have fin : s ≤ 2*|A| + D^2*K := by nlinarith [le_abs_self A]
  exact (Fs y).trans fin

/-- Use the ground moment, ground integration by parts and unweighted ground field bound. -/
theorem groundPreAbsorption_of_transfer {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ} {η : NeutralSmear}
    (moment : GroundCountExpMoment M) (transfer : GroundWeightedShellTransfer M m η)
    (field : ∀ b : ℝ, GroundUniformCollarEnergy M η (closedBall 0 b)) :
    GroundWeightedHessianPreAbsorption M m := by
  obtain ⟨k, T⟩ := transfer
  intro a R ha hR
  obtain ⟨b, hb, A₀, C₀, hC₀, ev⟩ := T a R ha hR
  obtain ⟨Bd, hBd, bound⟩ := ballCount_derivative_bound hb
  let mk := 2*(k+2)+1
  obtain ⟨Mb, hMb, mom⟩ := ground_window_count_moment moment (2*b) mk
  obtain ⟨Df, cap⟩ := field b
  let cc := WardPilot.cutoffCost k Bd
  have hcc : 0 ≤ cc := by dsimp only [cc, WardPilot.cutoffCost]; have := hBd; positivity
  have h2b : 0 < 2*b := by positivity
  refine ⟨2*b, h2b, A₀ + C₀*((3/2)*(cc+1)*Mb + 1/2 + Mb + Df), C₀*((3/2)*Mb + 1/2), by positivity, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show 0 < 2*(2*b) by positivity)] with l hev hfit hl Γ y J
  let S := Λ.supercell l hl
  have fit2 : 2*(2*b) < greenInjectivityRadius S := hfit hl
  have fit : 2*b < greenInjectivityRadius S := by linarith
  let P := windowProfiles S y hb hBd (bound y) fit
  let U := countWindow S y b
  let p := Γ.weight
  have hp (t : ℕ) : 0 ≤ p t := (Γ.weight_nonneg _)
  let WK := ∑ t ∈ Finset.range J, p t *
    WardPilot.weightedKinetic S (physicalCountProfile S y hb).val (physicalCountProfile S y hb).val k (Γ.cell.ψ t)
  let Mo := ∑ t ∈ Finset.range J, p t * WardPilot.moment S U mk (Γ.cell.ψ t)
  let H := ∑ t ∈ Finset.range J, p t * WardPilot.localHess S U (Γ.cell.ψ t)
  let Hc := ∑ t ∈ Finset.range J, p t * weightedTagHess S (physicalCountProfile S y h2b).val ∅ 0 (Γ.cell.ψ t)
  let Fld := (∫⁻ x, ENNReal.ofReal (WardShell.fieldEnergy (closedBall 0 b)
    (fullSmearChart Γ.cell η x (toCoord S y))) ∂Γ.configurationLaw).toReal
  have core_bd : (∑ t ∈ Finset.range J, p t *
      weightedTagHess S (physicalCountProfile S y ha).val (countWindow S y R) m (Γ.cell.ψ t)) ≤
      A₀ + C₀*((WK + Mo) + Fld) := by
    have h := hev hl Γ y J
    rw [Finset.sum_congr rfl (fun t _ => mul_add (p t) _ _), Finset.sum_add_distrib] at h
    exact h
  have plateau : ∀ x ∈ U, (physicalCountProfile S y h2b).val x = 1 := fun x hx =>
    countProfile_plateau S y h2b fit2 x (by rwa [show 2*b/2 = b by ring])
  have HHc : H ≤ Hc := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (localHess_le_weightedTagHess S (Γ.cell.ψ t) (measurableSet_radialCoreBall S y (2*b)) _
      (profile_nonneg S y h2b fit2) plateau) (hp t)
  have hH : 0 ≤ H := Finset.sum_nonneg fun t _ => mul_nonneg (hp t)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun q => by
      classical
      show 0 ≤ (if (q i).1 ∈ U then (1:ℝ) else 0) * _
      split_ifs <;> positivity)
  have hHc : 0 ≤ Hc := hH.trans HHc
  have hMo : 0 ≤ Mo := Finset.sum_nonneg fun t _ => mul_nonneg (hp t)
    (integral_nonneg fun q => by
      have : 0 ≤ WardPilot.patchN U q := Nat.cast_nonneg _
      positivity)
  have MoMb : Mo ≤ Mb := mom Γ y J
  have hFld : Fld ≤ Df := ENNReal.toReal_le_of_le_ofReal Df.coe_nonneg
    ((cap l hl Γ _).trans_eq ENNReal.ofReal_coe_nnreal.symm)
  let τ := 1 + Real.sqrt Hc
  have hτ : 1 ≤ τ := by dsimp only [τ]; linarith [Real.sqrt_nonneg Hc]
  have hτsq : Hc ≤ τ^2 := by
    dsimp only [τ]; nlinarith [Real.sq_sqrt hHc, Real.sqrt_nonneg Hc]
  have ibp := Γ.ground_count_energy P k (Finset.range J) τ (by linarith)
  change 2*τ*WK ≤ 3*(τ*cc + τ^2)*Mo + H at ibp
  have WKb : WK ≤ (3/2)*(cc+τ)*Mb + τ/2 := by
    have h1 : 3*(τ*cc + τ^2)*Mo ≤ 3*(τ*cc + τ^2)*Mb :=
      mul_le_mul_of_nonneg_left MoMb (by positivity)
    have h2 : 2*τ*WK ≤ 2*τ*((3/2)*(cc+τ)*Mb + τ/2) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  calc _ ≤ A₀ + C₀*((WK + Mo) + Fld) := core_bd
    _ ≤ A₀ + C₀*((((3/2)*(cc+τ)*Mb + τ/2) + Mb) + Df) := by gcongr
    _ = _ := by dsimp only [τ]; ring

/-- The weighted diagonal Hessian at each pair of radii. -/
theorem groundWeightedTagHessBound_of_transfer {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    {η : NeutralSmear} (moment : GroundCountExpMoment M) (transfer : GroundWeightedShellTransfer M m η)
    (field : ∀ b : ℝ, GroundUniformCollarEnergy M η (closedBall 0 b)) :
    GroundWeightedTagHessBound M m :=
  groundWeightedTagHessBound_of_preAbsorption (groundPreAbsorption_of_transfer moment transfer field)

/-- The full weighted directional mass, gradient and Hessian from the diagonal Hessian bound. -/
theorem groundWeightedTaggedHessian_of_hessBound {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    (moment : GroundCountExpMoment M) (hess : GroundWeightedTagHessBound M m) :
    GroundWeightedTaggedHessian M m := by
  intro a R ha hR
  let c := 2*a + 2*R
  have hc : 0 < c := by positivity
  have h2c : 0 < 2*c := by positivity
  obtain ⟨H₁, ev₁⟩ := hess a R ha hR
  obtain ⟨H₂, ev₂⟩ := hess (2*c) R h2c hR
  obtain ⟨Bd, hBd, bound⟩ := ballCount_derivative_bound hc
  let mk := 2*(m+2)+1
  obtain ⟨M₁, hM₁, mom₁⟩ := ground_window_count_moment moment (2*c) (m+1)
  obtain ⟨M₂, hM₂, mom₂⟩ := ground_window_count_moment moment (2*c) mk
  let cc := WardPilot.cutoffCost m Bd
  refine ⟨M₁ + (3*(cc+1)*M₂ + H₂)/2 + H₁, ?_⟩
  filter_upwards [ev₁, ev₂, eventually_fit Λ (show 0 < 2*(2*c) by positivity)] with l h₁ h₂ hfit hl Γ y J
  let S := Λ.supercell l hl
  have fit2 : 2*(2*c) < greenInjectivityRadius S := hfit hl
  have fit : 2*c < greenInjectivityRadius S := by linarith
  have fita : 2*a < greenInjectivityRadius S := by dsimp only [c] at fit; linarith [hR.le]
  let p := Γ.weight
  have hp (t : ℕ) : 0 ≤ p t := (Γ.weight_nonneg _)
  let θ := physicalCountProfile S y ha
  let W := countWindow S y R
  have hW : MeasurableSet W := measurableSet_radialCoreBall S y (2*R)
  let U := countWindow S y c
  let P := windowProfiles S y hc hBd (bound y) fit
  let mass (t : ℕ) := ∑ i, ∫ q, θ.val (q i).1 * (1 + taggedCount W q)^m * ‖Γ.cell.ψ t q‖^2
    ∂fermionConfigMeasure S (M.q*l^3)
  let grad (t : ℕ) := ∑ i, ∫ q, θ.val (q i).1 * (1 + taggedCount W q)^m *
    ∑ j, ‖WardPilot.first S (Γ.cell.ψ t) i j q‖^2 ∂fermionConfigMeasure S (M.q*l^3)
  let WK := ∑ t ∈ Finset.range J, p t *
    WardPilot.weightedKinetic S (physicalCountProfile S y hc).val (physicalCountProfile S y hc).val m (Γ.cell.ψ t)
  let Mo := ∑ t ∈ Finset.range J, p t * WardPilot.moment S U mk (Γ.cell.ψ t)
  let H := ∑ t ∈ Finset.range J, p t * WardPilot.localHess S U (Γ.cell.ψ t)
  have massB : ∑ t ∈ Finset.range J, p t * mass t ≤ M₁ :=
    le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (weighted_mass_le S y ha (by linarith) (by linarith) fita m (Γ.cell.ψ t)) (hp t)) (mom₁ Γ y J)
  have gradWK : ∑ t ∈ Finset.range J, p t * grad t ≤ WK :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (weighted_gradient_le S y ha hc (by linarith) (by linarith) fit m (Γ.cell.ψ t)) (hp t)
  have MoB : Mo ≤ M₂ := mom₂ Γ y J
  have plateau : ∀ x ∈ U, (physicalCountProfile S y h2c).val x = 1 := fun x hx =>
    countProfile_plateau S y h2c fit2 x (by rwa [show 2*c/2 = c by ring])
  have HB : H ≤ H₂ := by
    refine le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp t)) (h₂ hl Γ y J)
    refine (localHess_le_weightedTagHess S (Γ.cell.ψ t) (measurableSet_radialCoreBall S y (2*c)) _
      (profile_nonneg S y h2c fit2) plateau).trans ?_
    exact weightedTagHess_le S _ (profile_nonneg S y h2c fit2) _ _ _ hW m (fun q i => by
      simp only [pow_zero, mul_one]
      exact le_mul_of_one_le_right (profile_nonneg S y h2c fit2 _)
        (one_le_pow₀ (by linarith [(taggedCount_le W q).1]))) _
  have ibp := Γ.ground_count_energy P m (Finset.range J) 1 zero_le_one
  change 2*1*WK ≤ 3*(1*cc + 1^2)*Mo + H at ibp
  have hcc : 0 ≤ cc := by dsimp only [cc, WardPilot.cutoffCost]; have := hBd; positivity
  have WKB : WK ≤ (3*(cc+1)*M₂ + H₂)/2 := by
    have : 3*(1*cc + 1^2)*Mo ≤ 3*(cc+1)*M₂ := by
      rw [one_mul, one_pow]; exact mul_le_mul_of_nonneg_left MoB (by positivity)
    linarith
  have split (t : ℕ) : weightedTagH2 S θ.val W m (Γ.cell.ψ t) =
      mass t + grad t + weightedTagHess S θ.val W m (Γ.cell.ψ t) := weightedTagH2_split S θ.val hW m (Γ.cell.ψ t)
  have hessB := h₁ hl Γ y J
  calc ∑ t ∈ Finset.range J, p t * weightedTagH2 S θ.val W m (Γ.cell.ψ t)
      = (∑ t ∈ Finset.range J, p t * mass t) + (∑ t ∈ Finset.range J, p t * grad t) +
          ∑ t ∈ Finset.range J, p t * weightedTagHess S θ.val W m (Γ.cell.ψ t) := by
        simp_rw [split, mul_add, Finset.sum_add_distrib]
    _ ≤ M₁ + (3*(cc+1)*M₂ + H₂)/2 + H₁ := by
        have := gradWK.trans WKB
        exact add_le_add (add_le_add massB this) hessB

/-- The fixed-smear ground shell transfer with its local field estimate. -/
theorem groundWeightedTaggedHessian_of_transfer {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    {η : NeutralSmear} (moment : GroundCountExpMoment M) (transfer : GroundWeightedShellTransfer M m η)
    (field : ∀ b : ℝ, GroundUniformCollarEnergy M η (closedBall 0 b)) :
    GroundWeightedTaggedHessian M m :=
  groundWeightedTaggedHessian_of_hessBound moment (groundWeightedTagHessBound_of_transfer moment transfer field)

/-- The unweighted collar estimate chooses one Green smear to which the ground
shell transfer applies. The exponential count moment and this transfer suffice. -/
theorem groundWeightedTaggedHessian_of_moment_transfer {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    (moment : GroundCountExpMoment M)
    (transfer : ∀ (η : NeutralSmear) (ρ : ℝ), GreenSmear ρ η.profile → GroundWeightedShellTransfer M m η) :
    GroundWeightedTaggedHessian M m := by
  obtain ⟨η, ρ, hη, _, _, collar⟩ := ground_canonical_field_of_weyl M (d := 1) one_pos
  exact groundWeightedTaggedHessian_of_transfer moment (transfer η ρ hη)
    fun r => collar (closedBall 0 r) (isCompact_closedBall _ _)

end ThermalCrystals.Ground

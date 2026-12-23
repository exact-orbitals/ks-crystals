module

public import ThermalCrystals.WeightedShellCubeProfile
public import ThermalCrystals.TaggedHessianCutoffResidual

/-!
# The kinetic term of the cutoffs of the cubes

The commutator of the kinetic energy with the cutoff of a cube contains the gradient of the state.
The sum over the cubes and shells is bounded by the weighted kinetic energy and a moment of the
electron count. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-- The weighted squared derivative of an antisymmetric state is the same for every electron. -/
theorem first_count_perm {S : Lattice} {N : ℕ} (u : FermionSpace S N)
    (hu : sectorMemH1 S u.val) (χ : C(Cell,ℝ)) (k : ℕ) (d : Fin 3) (i t : Fin N) :
    (∫ q, WeightedDerivatives.weight χ χ k i q * ‖WeightedDerivatives.first S u.val i d q‖^2 ∂fermionConfigMeasure S N) =
      ∫ q, WeightedDerivatives.weight χ χ k t q * ‖WeightedDerivatives.first S u.val t d q‖^2 ∂fermionConfigMeasure S N := by
  let σ := Equiv.swap i t
  let D := fun i => WeightedDerivatives.first S u.val i d
  have pres := measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    σ.symm (MeasurableEquiv.refl (Cell × Fin 2)) (fun _ => MeasurePreserving.id _)
  have same : ∀ q : SectorConfig N, MeasurableEquiv.arrowCongr' σ.symm
      (MeasurableEquiv.refl (Cell × Fin 2)) q = q ∘ σ := fun _ => rfl
  have ae : ∀ᵐ q ∂fermionConfigMeasure S N, D t (q ∘ σ) = permSign σ * D i q := by
    have e := fermionPerm_apply_ae σ (D t)
    rw [tag_jet_perm S u.prop D (fun p => Complex.I * (S.momentum 0 p d : ℂ))
      (fun v s n => ForceBalance.first_coefficient S u.val hu v d s n) σ t] at e
    filter_upwards [e, Lp.coeFn_smul (permSign σ) (D (σ t))] with q eq mul
    rw [← eq,mul]
    simp [σ]
  have sgn : ‖permSign σ‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [permSign,e]
  calc
    _ = ∫ q, WeightedDerivatives.weight χ χ k t (q ∘ σ) * ‖D t (q ∘ σ)‖^2 ∂fermionConfigMeasure S N := by
      refine integral_congr_ae ?_
      filter_upwards [ae] with q eq
      rw [eq,norm_mul,sgn,one_mul,weight_eq,weight_eq]
      have cnt : (∑ j, χ ((q ∘ σ) j).1) = ∑ j, χ (q j).1 := Equiv.sum_comp σ (fun j => χ (q j).1)
      rw [cnt]; simp [σ,D]
    _ = _ := by
      have eq := pres.integral_comp' (g := fun q : SectorConfig N => WeightedDerivatives.weight χ χ k t q * ‖D t q‖^2)
      simpa only [same] using eq

/-- The squared gradients of one electron, summed over the shells with a power of the count, are
bounded by the weighted kinetic energy. -/
theorem shell_gradient_weight_sum {S : Lattice} {N : ℕ} (u : FermionSpace S N)
    (hu : sectorMemH1 S u.val) (χ : C(Cell,ℝ)) (hχ : ∀ x, 0 ≤ χ x)
    (i : Fin N) (k : ℕ) (F : Finset ℕ) :
    let μ := fermionConfigMeasure S N
    (N:ℝ) * (∑ d, ∑ j ∈ F, (weightedShellCap j)^k *
      ∫ q, shellCutoff j (∑ t, χ (q t).1)^2 * (χ (q i).1 * ‖WeightedDerivatives.first S u.val i d q‖^2) ∂μ) ≤
      (5*8^k) * WeightedDerivatives.weightedKinetic S χ χ k u.val := by
  intro μ
  let D := fun t d => WeightedDerivatives.first S u.val t d
  have itag (d : Fin 3) : Integrable (fun q : SectorConfig N => χ (q i).1 * ‖D i d q‖^2) μ :=
    ((Lp.memLp _).norm.integrable_sq).bdd_mul
      (χ.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable
      (c := ‖χ‖) (.of_forall fun q => χ.norm_coe_le_norm _)
  have step (d : Fin 3) :
      (∑ j ∈ F, (weightedShellCap j)^k *
        ∫ q, shellCutoff j (∑ t, χ (q t).1)^2 * (χ (q i).1 * ‖D i d q‖^2) ∂μ) ≤
        (5*8^k) * ∫ q, WeightedDerivatives.weight χ χ k i q * ‖D i d q‖^2 ∂μ := by
    let Y := fun q : SectorConfig N => χ (q i).1 * ‖D i d q‖^2
    let f := fun j (q : SectorConfig N) => (weightedShellCap j)^k *
      (shellCutoff j (∑ t, χ (q t).1)^2 * Y q)
    have int (j) : Integrable (f j) μ := (truncated_integrable (S := S) χ j (itag d)).const_mul _
    have eq : (∑ j ∈ F, (weightedShellCap j)^k *
        ∫ q, shellCutoff j (∑ t, χ (q t).1)^2 * Y q ∂μ) = ∫ q, ∑ j ∈ F, f j q ∂μ := by
      rw [integral_finsetSum _ fun j _ => int j]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [eq,← integral_const_mul]
    apply integral_mono (integrable_finsetSum _ fun j _ => int j)
      ((weight_integrable χ χ k i (D i d)).const_mul _)
    intro q
    let n := ∑ t, χ (q t).1
    have hn : 0 ≤ n := Finset.sum_nonneg fun t _ => hχ _
    have cost := dyadic_shell_weight_sum hn k F
    have pow : (1+n)^k ≤ (1+n)^(k+2) := pow_le_pow_right₀ (by linarith) (by omega)
    have y0 : 0 ≤ Y q := mul_nonneg (hχ _) (sq_nonneg _)
    calc
      _ = (∑ j ∈ F, (4*(2:ℝ)^j)^k * shellCutoff j n ^ 2) * Y q := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => (mul_assoc ..).symm
      _ ≤ ((5*8^k)*(1+n)^(k+2)) * Y q := by
        apply mul_le_mul_of_nonneg_right _ y0
        exact cost.trans (mul_le_mul_of_nonneg_left pow (by positivity))
      _ = _ := by dsimp only [Y,n]; rw [weight_eq]; ring
  calc _ ≤ (N:ℝ) * (∑ d, (5*8^k) * ∫ q, WeightedDerivatives.weight χ χ k i q * ‖D i d q‖^2 ∂μ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => step d) (Nat.cast_nonneg _)
    _ = (5*8^k) * WeightedDerivatives.weightedKinetic S χ χ k u.val := by
        rw [← Finset.mul_sum,mul_left_comm,Finset.mul_sum]
        unfold WeightedDerivatives.weightedKinetic
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
        apply congrArg ((5*8^k:ℝ)*·)
        refine Finset.sum_congr rfl fun d _ => ?_
        simp_rw [pair_self]
        exact (sum_window_perm (fun v t => first_count_perm u hu χ k d v t) i).symm

/-- The mass with one electron near `y`, summed over the shells with a power of the count, is
bounded by a moment of the electron count. -/
theorem shell_tagged_mass_weight_sum {S : Lattice} {N : ℕ} (u : FermionSpace S N)
    (y : Phys) {a : ℝ} (ha : 0 < a) (fit : 2*a < greenInjectivityRadius S)
    (i : Fin N) (k : ℕ) (F : Finset ℕ) :
    let χ := (countProfile_cartesian S y ha).val
    let U := countWindow S y a
    (N:ℝ) * (∑ j ∈ F, (weightedShellCap j)^k *
      ∫ q, shellCutoff j (∑ t, χ (q t).1)^2 * (U.indicator 1 (q i).1 * ‖u.val q‖^2)
        ∂fermionConfigMeasure S N) ≤ (5*8^k) * WeightedDerivatives.moment S U (k+1) u.val := by
  intro χ U
  let μ := fermionConfigMeasure S N
  let v := fun j => countShell S N χ j u
  have mU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have each (j) : (N:ℝ) * (∫ q, shellCutoff j (∑ t, χ (q t).1)^2 *
      (U.indicator 1 (q i).1 * ‖u.val q‖^2) ∂μ) ≤ WeightedDerivatives.moment S U 1 (v j).val := by
    have eq : (∫ q, shellCutoff j (∑ t, χ (q t).1)^2 *
        (U.indicator 1 (q i).1 * ‖u.val q‖^2) ∂μ) = ∫ q, U.indicator 1 (q i).1 * ‖(v j).val q‖^2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [shell_sq_ae χ j u] with q hq
      change _ = _ * ‖(countShell S N χ j u).val q‖^2
      rw [hq]; ring
    rw [eq,← sum_window_perm (fun t t' => mass_window_perm (v j).val (v j).prop (U.indicator 1) t t') i]
    have ints (t : Fin N) : Integrable (fun q : SectorConfig N => U.indicator 1 (q t).1 * ‖(v j).val q‖^2) μ :=
      ((Lp.memLp _).norm.integrable_sq).bdd_mul
        ((measurable_const.indicator mU).comp (measurable_fst.comp (measurable_pi_apply t))).aestronglyMeasurable
        (c := 1) (.of_forall fun q => by
          by_cases mem : (q t).1 ∈ U <;> simp [indicator_of_mem,indicator_of_notMem,mem])
    rw [← integral_finsetSum _ fun t _ => ints t]
    apply integral_mono (integrable_finsetSum _ fun t _ => ints t) (WeightedDerivatives.moment_integrable _ mU 1 (v j).val)
    intro q
    dsimp only
    rw [← Finset.sum_mul,pow_one,show electronCount U q = ∑ i, U.indicator 1 (q i).1 from electronCount_eq_sum U q]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine le_trans ?_ (shell_moment_weight_sum S y ha fit k F u)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (each j) (pow_nonneg ((zero_le_one.trans (weightedShellCap_one_le j))) k)

/-- The mass on the shell `j` with electron `i` in `U`. -/
private def shellCutoffMass {S : Lattice} {N : ℕ} (χ : C(Cell,ℝ)) (U : Set Cell)
    (i : Fin N) (u : SpaceSpinL2 S N) (j : ℕ) :=
  ∫ q, shellCutoff j (∑ t, χ (q t).1)^2 * (U.indicator 1 (q i).1 * ‖u q‖^2) ∂fermionConfigMeasure S N

/-- The squared gradient in electron `i` on the shell `j`, with the cutoff `χ`. -/
private def shellCutoffGrad {S : Lattice} {N : ℕ} (χ : C(Cell,ℝ)) (i : Fin N)
    (u : SpaceSpinL2 S N) (j : ℕ) :=
  ∑ d, ∫ q, shellCutoff j (∑ t, χ (q t).1)^2 * (χ (q i).1 * ‖WeightedDerivatives.first S u i d q‖^2)
    ∂fermionConfigMeasure S N

/-- The squared norm of the commutator on one shell is bounded by the mass and the squared
gradient on this shell. -/
private theorem shell_cube_correction_le {S : Lattice} {N : ℕ} (hN : 1 ≤ N)
    (χ P : WeightedDerivatives.Profile S) (U : Set Cell) (hU : MeasurableSet U) (j : ℕ)
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) (B₁ B₂ : ℝ)
    (geom : ∀ d x, ((χ.d d x = 0 ∧ χ.dd d x = 0) ∨ (P.val x = 0 ∧ P.d d x = 0)) ∧
      P.d d x ^ 2 ≤ B₁ * χ.val x ∧ P.dd d x ^ 2 ≤ B₂ * U.indicator 1 x) :
    let i : Fin N := ⟨0,hN⟩
    ‖correction S (ForceBalance.tagCutJet i P)
      (mult S (mapRep (shellCutoff j) (shellCutoff_smooth j).continuous (profileCount χ.val)) u)‖^2 ≤
      (9/2) * B₂ * shellCutoffMass χ.val U i u j + 6*B₁*shellCutoffGrad χ.val i u j := by
  intro i
  let μ := fermionConfigMeasure S N
  let G := fun q : SectorConfig N => shellCutoff j (∑ t, χ.val (q t).1)^2
  let mass := fun q : SectorConfig N => U.indicator 1 (q i).1 * ‖u q‖^2
  let grad := fun d (q : SectorConfig N) => χ.val (q i).1 * ‖WeightedDerivatives.first S u i d q‖^2
  have im : Integrable mass μ :=
    ((Lp.memLp _).norm.integrable_sq).bdd_mul
      ((measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable
      (c := 1) (.of_forall fun q => by
        by_cases mem : (q i).1 ∈ U <;> simp [indicator_of_mem,indicator_of_notMem,mem])
  have ig (d) : Integrable (grad d) μ :=
    ((Lp.memLp _).norm.integrable_sq).bdd_mul
      (χ.val.continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable
      (c := ‖χ.val‖) (.of_forall fun q => χ.val.norm_coe_le_norm _)
  have gm : Integrable (fun q => G q * mass q) μ := truncated_integrable χ.val j im
  have gg (d) : Integrable (fun q => G q * grad d q) μ := truncated_integrable χ.val j (ig d)
  have each (d : Fin 3) :
      (∫ q, G q * (P.dd d (q i).1^2 * ‖u q‖^2 +
        4*(P.d d (q i).1^2 * ‖WeightedDerivatives.first S u i d q‖^2)) ∂μ) ≤
      B₂ * (∫ q, G q * mass q ∂μ) + (4*B₁) * ∫ q, G q * grad d q ∂μ := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add (gm.const_mul _) ((gg d).const_mul _)]
    apply integral_mono (truncated_integrable χ.val j
      ((cut_sq_integrable (P.dd d) i u).add ((cut_sq_integrable (P.d d) i _).const_mul 4)))
      ((gm.const_mul B₂).add ((gg d).const_mul (4*B₁)))
    intro q
    dsimp only [mass,grad,Pi.add_apply]
    have e0 := mul_le_mul_of_nonneg_right ((geom d (q i).1).2.2) (sq_nonneg ‖u q‖)
    have e1 := mul_le_mul_of_nonneg_right ((geom d (q i).1).2.1) (sq_nonneg ‖WeightedDerivatives.first S u i d q‖)
    have e := mul_le_mul_of_nonneg_left (add_le_add e0 (mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ)≤4)))
      (show 0 ≤ G q from sq_nonneg _)
    linarith only [e]
  refine (shell_correction_le hN χ P (fun d x => (geom d x).1) j u hu).trans ?_
  calc
    _ ≤ (3/2) * ∑ d, (B₂ * (∫ q, G q * mass q ∂μ) + (4*B₁) * ∫ q, G q * grad d q ∂μ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => each d) (by norm_num)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum _ _ (4*B₁)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      change _ = 9/2*B₂*(∫ q, G q*mass q ∂μ) + 6*B₁*∑ d, ∫ q, G q*grad d q ∂μ
      ring

/-- The squared norm of the commutator of the kinetic energy with the cutoff `P` on the shell `j`.
-/
def shellCubeKineticResidual {S : Lattice} {N : ℕ} (hN : 1 ≤ N) (χ P : WeightedDerivatives.Profile S)
    (j : ℕ) (u : SpaceSpinL2 S N) : ℝ :=
  ‖correction S (ForceBalance.tagCutJet ⟨0,hN⟩ P)
    (mult S (mapRep (shellCutoff j) (shellCutoff_smooth j).continuous (profileCount χ.val)) u)‖^2

/-- The commutators, summed over all cubes and shells, are bounded by a moment of the electron
count and the weighted kinetic energy, uniformly in the supercell. -/
theorem weighted_shell_cutoff_kinetic (Λ : Lattice) {R h₀ a : ℝ}
    (hR : 0 ≤ R) (hh₀ : 0 < h₀) (ha : 0 < a) (cover : 3*(R+5*h₀) < a) (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (y : Phys)
      {N : ℕ} (hN : 1 ≤ N) (u : FermionSpace (Λ.supercell l hl) N),
      sectorMemH2 (Λ.supercell l hl) u.val → ∀ F : Finset ℕ,
      let S := Λ.supercell l hl
      let χ := countProfile_cartesian S y ha
      let U := countWindow S y a
      let k := weightedShellDegree m
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let hh j := (weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m).1
      (N:ℝ) * (∑ j ∈ F, (weightedShellCap j)^m * ∑ c ∈ labels R (h j),
        shellCubeKineticResidual hN χ (shellCubeProfile S y (hh j) c) j u.val) ≤
        A * WeightedDerivatives.moment S U (k+1) u.val + B * WeightedDerivatives.weightedKinetic S χ.val χ.val k u.val := by
  obtain ⟨C,_,geometry⟩ := shell_cube_cutoff_geometry
  obtain ⟨A₁,hA₁,weight₁⟩ := weighted_shell_cutoff_bound hR hh₀ C m 1 (by decide)
  obtain ⟨A₂,hA₂,weight₂⟩ := weighted_shell_cutoff_bound hR hh₀ C m 2 (by decide)
  let D := (5:ℝ)*8^(weightedShellDegree m)
  refine ⟨(9/2)*A₂*D,6*A₁*D,by dsimp [D]; positivity,by dsimp [D]; positivity,?_⟩
  filter_upwards [eventually_shell_cube_chart Λ hR hh₀,eventually_fit Λ (ρ := 4 * h₀),
    eventually_fit Λ (ρ := 2 * a)] with l chart micro outerFit
  intro hl y N hN u hu F S χ U k h hh
  let i : Fin N := ⟨0,hN⟩
  let X := shellCutoffMass χ.val U i u.val
  let Y := shellCutoffGrad χ.val i u.val
  have nχ (x : Cell) : 0 ≤ χ.val x := profile_nonneg S y ha (outerFit hl) x
  have nX (j) : 0 ≤ X j := integral_nonneg fun q => mul_nonneg (sq_nonneg _) (mul_nonneg
    (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))
  have nY (j) : 0 ≤ Y j := Finset.sum_nonneg fun d _ => integral_nonneg fun q =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (nχ _) (sq_nonneg _))
  have each (j : ℕ) :
      (weightedShellCap j)^m * (∑ c ∈ labels R (h j),
        shellCubeKineticResidual hN χ (shellCubeProfile S y (hh j) c) j u.val) ≤
        (9/2)*A₂*((weightedShellCap j)^k*X j) + 6*A₁*((weightedShellCap j)^k*Y j) := by
    let K := weightedShellCap j
    let H := h j
    let L := labels R H
    have cap := weightedShellCap_one_le j
    have kn : 0 ≤ K := zero_le_one.trans cap
    have small : H ≤ h₀ := (weightedShellSpacing_bounds cap hh₀ m).2
    have fit : 4*H < greenInjectivityRadius S := lt_of_le_of_lt (by linarith) (micro hl)
    have cube (c) (hc : c ∈ L) :
        shellCubeKineticResidual hN χ (shellCubeProfile S y (hh j) c) j u.val ≤
          (9/2)*(H⁻¹^2*C)^2*X j + 6*(H⁻¹*C)^2*Y j := by
      obtain ⟨_,g⟩ := geometry S y R h₀ a H (hh j) ha c hc small cover fit (outerFit hl)
        (chart hl y H (hh j) small c hc)
      exact shell_cube_correction_le hN χ _ U (measurableSet_radialCoreBall _ _ _) j u.val hu _ _ g
    have p₁ : K^m*(L.card:ℝ)*(H⁻¹*C)^2 ≤ A₁*K^k := by simpa only [pow_one] using weight₁ K cap
    have p₂ : K^m*(L.card:ℝ)*(H⁻¹^2*C)^2 ≤ A₂*K^k := weight₂ K cap
    calc
      _ ≤ K^m * ∑ _c ∈ L, ((9/2)*(H⁻¹^2*C)^2*X j + 6*(H⁻¹*C)^2*Y j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum cube) (pow_nonneg kn _)
      _ = (K^m*(L.card:ℝ)*(H⁻¹^2*C)^2)*((9/2)*X j) +
            (K^m*(L.card:ℝ)*(H⁻¹*C)^2)*(6*Y j) := by
          rw [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by
          have m0 : 0 ≤ (9/2)*X j := mul_nonneg (by norm_num) (nX j)
          have g0 : 0 ≤ 6*Y j := mul_nonneg (by norm_num) (nY j)
          have bound := add_le_add (mul_le_mul_of_nonneg_right p₂ m0) (mul_le_mul_of_nonneg_right p₁ g0)
          dsimp only [K,k] at bound ⊢
          linarith only [bound]
  have mass := shell_tagged_mass_weight_sum u y ha (outerFit hl) i k F
  have grad0 := shell_gradient_weight_sum u hu.memH1 χ.val nχ i k F
  have grad : (N:ℝ)*(∑ j ∈ F, (weightedShellCap j)^k *Y j) ≤ D * WeightedDerivatives.weightedKinetic S χ.val χ.val k u.val := by
    unfold Y shellCutoffGrad
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [Finset.mul_sum] using grad0
  calc
    _ ≤ (N:ℝ) * ∑ j ∈ F, ((9/2)*A₂*((weightedShellCap j)^k * X j) +
              6*A₁*((weightedShellCap j)^k * Y j)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => each j) (Nat.cast_nonneg _)
    _ = ((9/2)*A₂) * ((N:ℝ)*∑ j ∈ F, (weightedShellCap j)^k *X j) +
        (6*A₁) * ((N:ℝ)*∑ j ∈ F, (weightedShellCap j)^k *Y j) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]; ring
    _ ≤ _ := by
      change (N:ℝ)*(∑ j ∈ F, (weightedShellCap j)^k *X j) ≤ D * WeightedDerivatives.moment S U (k+1) u.val at mass
      have bound := add_le_add (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ (9/2)*A₂))
        (mul_le_mul_of_nonneg_left grad (by positivity : 0 ≤ 6*A₁))
      simpa only [mul_assoc] using bound

/-- The Fourier mode `e` of the commutator of the kinetic energy with the cutoff `P`, for the
replacing orbital `g`. -/
def shellCubeCutoffMode {S : Lattice} {N : ℕ} (P : WeightedDerivatives.Profile S)
    (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)) (v : FermionSpace S N) (e : Fin 2 × (Fin 3 → ℤ)) :=
  (S.kin 0 e.2 : ℂ) • taggedReplacement S (cutoffPlaneWave S P.val e.1 e.2) (g e.1) N v -
    taggedReplacement S (kineticOrbital S (cutoffPlaneWave S P.val e.1 e.2) (clipped_mode_graph S P e.1 e.2)) (g e.1) N v

/-- The squared norms of these modes, summed over the frequencies and averaged over the orbitals,
are bounded by the squared norm of the commutator. -/
theorem shell_cube_cutoff_modes {S : Lattice} {N L : ℕ} (hN : 1 ≤ N) (hL : 0 < L)
    (χ P : WeightedDerivatives.Profile S) (g : Fin L → Fin 2 → Lp ℂ 2 (spaceSpinMeasure S))
    (unit : ∀ t s, ‖g t s‖ = 1) (u : FermionSpace S N) (hu : sectorMemH2 S u.val) (j : ℕ) :
    let v := countShell S N χ.val j u
    (∀ t, Summable (fun e => ‖shellCubeCutoffMode P (g t) v e‖^2)) ∧
      (L:ℝ)⁻¹ * (∑ t, ∑' e, ‖shellCubeCutoffMode P (g t) v e‖^2) ≤ (N:ℝ)*shellCubeKineticResidual hN χ P j u.val := by
  intro v
  have hv : sectorMemH2 S v.val := (countMultiplier_graph S χ (shellCutoff j) (shellCutoff_smooth j) u hu).choose
  have bound (t) := cutoff_commutator_modes hN P (g t) (unit t) v hv
  refine ⟨fun t => (bound t).1,?_⟩
  have eq : ‖correction S (ForceBalance.tagCutJet ⟨0,hN⟩ P) v.val‖^2 = shellCubeKineticResidual hN χ P j u.val := by
    dsimp only [v,shellCubeKineticResidual]; rw [countShell_val]
  have each (t) : (∑' e, ‖shellCubeCutoffMode P (g t) v e‖^2) ≤ (N:ℝ)*shellCubeKineticResidual hN χ P j u.val :=
    (bound t).2.trans_eq (congrArg ((N:ℝ)*·) eq)
  calc
    _ ≤ (L:ℝ)⁻¹ * ∑ _t : Fin L, (N:ℝ)*shellCubeKineticResidual hN χ P j u.val :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => each t) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

/-- The commutator term, summed over the cubes and shells and over finitely many levels of the
mixture, is bounded by a moment of the electron count and the weighted kinetic energy. -/
theorem weighted_cutoff_kinetic (Λ : Lattice) {R h₀ a : ℝ}
    (hR : 0 ≤ R) (hh₀ : 0 < h₀) (ha : 0 < a) (cover : 3*(R+5*h₀) < a) (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (y : Phys)
      (M : NeutralMotif Λ) (β : ℝ) (D : StateMixture M β l hl) {Z : ℝ}
      (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ Z m) (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let χ := countProfile_cartesian S y ha
      let U := countWindow S y a
      let k := weightedShellDegree m
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let hh j := (weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m).1
      let v j t := countShell S (M.q*l^3) χ.val j (D.fermionKet t)
      (∑ t ∈ Finset.range J, D.weight t * ∑ j ∈ F, (weightedShellCap j)^m *
        ∑ c ∈ labels R (h j), (((8*2^j:ℕ):ℝ))⁻¹ * (∑ b, ∑' e,
          ‖shellCubeCutoffMode (shellCubeProfile S y (hh j) c) (fun s => (Q.cube j c s).g b) (v j t) e‖^2)) ≤
        ∑ t ∈ Finset.range J, D.weight t * (A * WeightedDerivatives.moment S U (k+1) (D.ψ t) +
          B * WeightedDerivatives.weightedKinetic S χ.val χ.val k (D.ψ t)) := by
  obtain ⟨A,B,ha₀,hb₀,ev⟩ := weighted_shell_cutoff_kinetic Λ hR hh₀ ha cover m
  refine ⟨A,B,ha₀,hb₀,?_⟩
  filter_upwards [ev] with l col
  intro hl y M β D Z Q F J S χ U k h hh v
  let N := M.q*l^3
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (by positivity))
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (D.weight_nonneg t)
  refine le_trans ?_ (col hl y hN (D.fermionKet t) (D.graph t) F)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm,Finset.mul_sum _ _ (N:ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) _)
  exact (shell_cube_cutoff_modes hN (by positivity : 0 < 8*2^j) χ (shellCubeProfile S y (hh j) c)
    (fun b s => (Q.cube j c s).g b) (fun b s => (Q.cube j c s).unit b) (D.fermionKet t) (D.graph t) j).2

end ThermalCrystals.Interacting

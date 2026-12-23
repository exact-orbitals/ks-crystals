module

public import ThermalCrystals.WeightedShellCutoffKinetic
public import ThermalCrystals.TaggedHessianCutoffTerm

/-!
# The kinetic term of the cutoff of the electron count

The state on a shell is multiplied by a smooth function of the smooth electron count. Its
derivatives are supported on at most five neighbouring shells at every configuration. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Classical
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-- The constant of the mass term in the bound of the commutator. -/
private def cutoffMassFactor (G B : ℝ) := (9/2)*(G*B^2+G*B)^2
/-- The constant of the gradient term in the bound of the commutator. -/
private def cutoffGradFactor (G B : ℝ) := 6*G^2*B^2

/-- The commutator of the kinetic energy with this function vanishes outside the enlarged shell
and is bounded there, uniformly in the shell. -/
private theorem cutoffJet_point_bound {S : Lattice} {N : ℕ} (χ : WeightedDerivatives.Profile S)
    (W : Set Cell) {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hd : ∀ d x, |χ.d d x| ≤ B ∧ |χ.dd d x| ≤ B)
    (out : ∀ d x, x ∉ W → χ.d d x = 0 ∧ χ.dd d x = 0)
    (der : ∀ j n, |deriv (shellCutoff j) n| ≤ (if padded j n then G/2^j else 0) ∧
      |deriv (deriv (shellCutoff j)) n| ≤ (if padded j n then G/(2^j)^2 else 0))
    (u : SpaceSpinL2 S N) :
    ∀ᵐ q ∂fermionConfigMeasure S N, ∀ j : ℕ,
      let n := ∑ t, χ.val (q t).1
      let w := electronCount W q
      let Y := ∑ i, ∑ d, W.indicator 1 (q i).1 * ‖WeightedDerivatives.first S u i d q‖^2
      let v := correction S (scalarJet (profileCountJet (N := N) χ) (shellCutoff_smooth j)) u
      ‖v q‖^2 ≤ (if padded j n then 1 else 0) *
        (cutoffMassFactor G B * (w^2 * ‖u q‖^2) + cutoffGradFactor G B * (w * Y)) := by
  apply ae_all_iff.mpr
  intro j
  filter_upwards [correction_ae S (scalarJet (profileCountJet (N := N) χ) (shellCutoff_smooth j)) u] with q eq
  intro n w Y v
  let s := deriv (shellCutoff j) n
  let r := deriv (deriv (shellCutoff j)) n
  have g := cutoff_point W q (fun i d => χ.d d (q i).1) (fun i d => χ.dd d (q i).1)
    (fun i d => hd d _) (fun i d h => out d _ h) s r (u q) (fun i d => WeightedDerivatives.first S u i d q)
  have ident : v q = (-(1/2:ℂ))*∑ i, ∑ d, ((((r*χ.d d (q i).1*χ.d d (q i).1 +
      s*χ.dd d (q i).1 : ℝ)) : ℂ)*u q + 2*((s*χ.d d (q i).1 : ℝ) : ℂ)*WeightedDerivatives.first S u i d q) := by
    rw [show v q = _ from eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
    rw [cutoff_jet_dd,cutoff_jet_d]
  rw [ident]
  refine g.trans ?_
  have W0 := electronCount_nonneg W q
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
  rw [show ∑ i, W.indicator 1 (q i).1 = electronCount W q from (electronCount_eq_sum W q).symm]
  change (1/2)*(3*w*(|r| * B^2+|s| * B))^2 * ‖u q‖^2 + 2*s^2*(3*B^2*w)*Y ≤ _
  have ⟨ds,dr⟩ := der j n
  change |s| ≤ _ at ds
  change |r| ≤ _ at dr
  by_cases hp : padded j n
  · simp only [hp,↓reduceIte] at ds dr ⊢
    have one : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have sd := ds.trans (div_le_self hG one)
    have rd := dr.trans (div_le_self hG (one_le_pow₀ one))
    have bnd : |r| * B^2+|s| * B ≤ G*B^2+G*B := by gcongr
    have s2 : s^2 ≤ G^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) sd 2
    have w0 : 0 ≤ w := W0
    rw [one_mul]
    calc
      _ ≤ (1/2)*(3*w*(G*B^2+G*B))^2 * ‖u q‖^2 + 2*G^2*(3*B^2*w)*Y := by gcongr
      _ = _ := by dsimp only [cutoffMassFactor,cutoffGradFactor]; ring
  · simp only [hp,↓reduceIte] at ds dr ⊢
    rw [abs_nonpos_iff.mp ds,abs_nonpos_iff.mp dr]
    simp

/-- The sum over the enlarged shells of a power of the count bound is at most a constant times the
power of one plus the count. -/
private theorem padded_weight_sum {n : ℝ} (hn : 0 ≤ n) (m : ℕ) (F : Finset ℕ) :
    ∑ j ∈ F, (weightedShellCap j)^m * (if padded j n then 1 else 0) ≤
      5*8^m*(1+n)^m := by
  calc
    _ ≤ ∑ j ∈ F, (8*(1+n))^m * (if padded j n then 1 else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hp : padded j n
      · simp only [hp,↓reduceIte,mul_one]
        apply pow_le_pow_left₀ (zero_le_one.trans (weightedShellCap_one_le j))
        unfold weightedShellCap
        linarith [hp.1]
      · simp [hp]
    _ = (8*(1+n))^m * ∑ j ∈ F, (if padded j n then 1 else 0) := (Finset.mul_sum ..).symm
    _ ≤ (8*(1+n))^m * 5 := mul_le_mul_of_nonneg_left (padded_sum_le hn F) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem cutoff_weight_sum {n w X Y A B : ℝ} (hn : 0 ≤ n) (nw : n ≤ w)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (T Z : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j ∧ T j ≤ 125*n)
    (hZ : ∀ j, 0 ≤ Z j ∧ Z j ≤ (if padded j n then 1 else 0) * (A*(w^2*X)+B*(w*Y)))
    (m : ℕ) (F : Finset ℕ) :
    ∑ j ∈ F, (weightedShellCap j)^m * (T j * Z j) ≤
      (125*(5*8^m)) * (A*((1+w)^(m+3)*X) + B*((1+w)^(m+2)*Y)) := by
  let P := 1+w
  have hw := hn.trans nw
  have wp : w ≤ P := by dsimp [P]; linarith
  have np : n ≤ P := nw.trans wp
  have hP : 0 ≤ P := hw.trans wp
  let M := A*(P^2*X)+B*(P*Y)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have mm : A*(w^2*X)+B*(w*Y) ≤ M := by dsimp only [M]; gcongr
  let σ (j : ℕ) : ℝ := if padded j n then 1 else 0
  have σ0 (j) : 0 ≤ σ j := by dsimp [σ]; split <;> norm_num
  have cost (j) : T j * Z j ≤ σ j * (125*P*M) := by
    have t := (hT j).2.trans (mul_le_mul_of_nonneg_left np (by norm_num : (0:ℝ) ≤ 125))
    have z := (hZ j).2.trans (mul_le_mul_of_nonneg_left mm (σ0 j))
    exact (mul_le_mul t z (hZ j).1 (by positivity)).trans_eq (by ring)
  have gateSum := (padded_weight_sum hn m F).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ 1+n) (by dsimp [P]; linarith : 1+n ≤ P) m) (by positivity))
  calc _ ≤ ∑ j ∈ F, ((weightedShellCap j)^m * σ j) * (125*P*M) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (cost j) (pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) _)
    _ = (∑ j ∈ F, (weightedShellCap j)^m * σ j) * (125*P*M) := (Finset.sum_mul ..).symm
    _ ≤ (5*8^m*P^m) * (125*P*M) := mul_le_mul_of_nonneg_right gateSum (by positivity)
    _ = _ := by dsimp only [M,P]; rw [pow_add,pow_add]; ring

private theorem window_kinetic_weight {N : ℕ} (W : Set Cell) (η : C(Cell,ℝ))
    (η0 : ∀ x, 0 ≤ η x) (flat : ∀ x ∈ W, η x = 1) (m : ℕ) (q : SectorConfig N)
    (Y : Fin N → Fin 3 → ℝ) (hY : ∀ i d, 0 ≤ Y i d) :
    (1+electronCount W q)^(m+2) * (∑ i, ∑ d, W.indicator 1 (q i).1 * Y i d) ≤
      ∑ i, ∑ d, WeightedDerivatives.weight η η m i q * Y i d := by
  have tag (i : Fin N) : W.indicator 1 (q i).1 ≤ η (q i).1 := by
    by_cases mem : (q i).1 ∈ W
    · rw [indicator_of_mem mem,flat _ mem]; rfl
    · rw [indicator_of_notMem mem]; exact η0 _
  have cnt : electronCount W q ≤ ∑ i, η (q i).1 := by
    rw [electronCount_eq_sum]; exact Finset.sum_le_sum fun i _ => tag i
  have w0 := electronCount_nonneg W q
  have power := pow_le_pow_left₀ (by linarith : 0 ≤ 1+electronCount W q)
    (by linarith : 1+electronCount W q ≤ 1+∑ i, η (q i).1) (m+2)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => ?_
  rw [weight_eq,← mul_assoc,mul_comm _ (W.indicator 1 (q i).1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (tag i) power (by positivity) (η0 _)) (hY i d)

/-- The commutator terms, summed over the cubes and shells, are bounded by a moment of the
electron count and the weighted kinetic energy with a wider cutoff. -/
theorem weighted_shell_countCutoff_column (Λ : Lattice) {R h₀ a : ℝ} (hh₀ : 0 < h₀) (ha : 0 < a)
    (cover : 3*(R+3*h₀) ≤ a) (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (y : Phys) {N : ℕ}
      (u : SpaceSpinL2 (Λ.supercell l hl) N) (F : Finset ℕ),
      let S := Λ.supercell l hl
      let χ := countProfile_cartesian S y ha
      let η := (countProfile_cartesian S y (mul_pos two_pos ha)).val
      let μ := fermionConfigMeasure S N
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let corr j := correction S (scalarJet (profileCountJet (N := N) χ) (shellCutoff_smooth j)) u
      (∑ j ∈ F, (weightedShellCap j)^m * ∑ c ∈ labels R (h j),
        ∫ q, tagWeight S (toCell (toCoord S y)) (h j) c q * ‖corr j q‖^2 ∂μ) ≤
        A * WeightedDerivatives.moment S (countWindow S y a) (m+3) u + B * WeightedDerivatives.weightedKinetic S η η m u := by
  obtain ⟨G,hG,der⟩ := shellCutoff_derivatives
  obtain ⟨D,hD,bd⟩ := ballCount_derivative_bound ha
  let a₁ := cutoffMassFactor G D
  let a₂ := cutoffGradFactor G D
  let scale := (125:ℝ)*(5*8^m)
  have D0 : 0 ≤ D := by linarith
  have a₁0 : 0 ≤ a₁ := by dsimp [a₁,cutoffMassFactor]; positivity
  have a₂0 : 0 ≤ a₂ := by dsimp [a₂,cutoffGradFactor]; positivity
  have s0 : 0 ≤ scale := by dsimp [scale]; positivity
  refine ⟨scale*a₁,scale*a₂,mul_nonneg s0 a₁0,mul_nonneg s0 a₂0,?_⟩
  filter_upwards [eventually_fit Λ (ρ := 2 * (2 * a))] with l fitW
  intro hl y N u F S χ η μ h corr
  let W := countWindow S y a
  let p := toCell (toCoord S y)
  have fit : 2*a < greenInjectivityRadius S := by have := fitW hl; dsimp only [S]; linarith
  have η0 (x : Cell) : 0 ≤ η x := profile_nonneg S y (mul_pos two_pos ha) (fitW hl) _
  have Wm : MeasurableSet W := measurableSet_radialCoreBall _ _ _
  let Pr := windowProfiles S y ha hD (bd y) fit
  have jets := cutoffJet_point_bound χ W D0 hG (fun d x => ⟨(Pr.bound d x).2.2.1,(Pr.bound d x).2.2.2⟩)
    (fun d x off => (Pr.outside x off).2.2 d) der u
  let tag := fun j (q : SectorConfig N) => ∑ c ∈ labels R (h j), tagWeight S p (h j) c q
  let work := fun j (q : SectorConfig N) => tag j q * ‖corr j q‖^2
  let kin := fun q : SectorConfig N => ∑ i, ∑ d, WeightedDerivatives.weight η η m i q * ‖WeightedDerivatives.first S u i d q‖^2
  let mass := fun q : SectorConfig N => (1+electronCount W q)^(m+3) * ‖u q‖^2
  have cost : ∀ᵐ q ∂μ, ∑ j ∈ F, (weightedShellCap j)^m * work j q ≤
      (scale*a₁)*mass q + (scale*a₂)*kin q := by
    filter_upwards [jets] with q hq
    let n := ∑ t, χ.val (q t).1
    let w := electronCount W q
    let Y := ∑ i, ∑ d, W.indicator 1 (q i).1 * ‖WeightedDerivatives.first S u i d q‖^2
    have nn : 0 ≤ n := Finset.sum_nonneg fun i _ => profile_nonneg S y ha fit _
    have nw : n ≤ w := by
      dsimp only [w,n]; rw [electronCount_eq_sum]
      exact Finset.sum_le_sum fun i _ => (countProfile_le_window S y ha fit _).2
    have Y0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
    have T (j : ℕ) : 0 ≤ tag j q ∧ tag j q ≤ 125*n := by
      have hs := weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m
      exact ⟨Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,
        (tags_overlap S p R (h j) h₀ hs.1 hs.2 q).trans (mul_le_mul_of_nonneg_left
          (electronCount_le_physicalProfile S y ha cover fit q) (by norm_num))⟩
    have weighted := cutoff_weight_sum nn nw (sq_nonneg ‖u q‖) Y0 a₁0 a₂0 (fun j => tag j q)
      (fun j => ‖corr j q‖^2) T (fun j => ⟨sq_nonneg _,hq j⟩) m F
    have weights := window_kinetic_weight W η η0 (wideProfile_plateau S y ha (fitW hl)) m q
      (fun i d => ‖WeightedDerivatives.first S u i d q‖^2) (fun _ _ => sq_nonneg _)
    refine weighted.trans ?_
    change scale*(a₁*mass q+a₂*((1+w)^(m+2)*Y)) ≤ _
    rw [mul_add,← mul_assoc scale a₁,← mul_assoc scale a₂]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left weights (mul_nonneg s0 a₂0))
  have it (j c) : Integrable (fun q : SectorConfig N => tagWeight S p (h j) c q * ‖corr j q‖^2) μ :=
    tagSum_integrable (shellCubeCutoff S p (h j) c) _
  have pt (j) (q : SectorConfig N) : work j q =
      ∑ c ∈ labels R (h j), tagWeight S p (h j) c q * ‖corr j q‖^2 := Finset.sum_mul ..
  have iw (j) : Integrable (work j) μ := by
    simp_rw [funext (pt j)]; exact integrable_finsetSum _ fun c _ => it j c
  have ik : Integrable kin μ := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun d _ => weight_integrable η η m i _
  have im : Integrable mass μ := WeightedDerivatives.moment_integrable _ Wm (m+3) u
  have intK : (∫ q, kin q ∂μ) = WeightedDerivatives.weightedKinetic S η η m u := by
    unfold kin WeightedDerivatives.weightedKinetic
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun d _ => weight_integrable η η m i _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun d _ => weight_integrable η η m i _]
    exact Finset.sum_congr rfl fun d _ => (pair_self _ _).symm
  have eq (j) : (∑ c ∈ labels R (h j), ∫ q, tagWeight S p (h j) c q * ‖corr j q‖^2 ∂μ) =
      ∫ q, work j q ∂μ := by
    simp_rw [pt]; rw [integral_finsetSum _ fun c _ => it j c]
  calc
    _ = ∫ q, ∑ j ∈ F, (weightedShellCap j)^m * work j q ∂μ := by
      rw [integral_finsetSum _ fun j _ => (iw j).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eq,integral_const_mul]
    _ ≤ ∫ q, ((scale*a₁)*mass q + (scale*a₂)*kin q) ∂μ :=
      integral_mono_ae (integrable_finsetSum _ fun j _ => (iw j).const_mul _)
        ((im.const_mul _).add (ik.const_mul _)) cost
    _ = _ := by rw [integral_add (im.const_mul _) (ik.const_mul _),integral_const_mul,integral_const_mul,intK]; rfl

/-- The commutator of the kinetic energy with the function of the electron count, applied to `u`. -/
def shellCountCutoffKineticKet {S : Lattice} {N : ℕ} (χ : WeightedDerivatives.Profile S) (j : ℕ)
    (u : FermionSpace S N) (hu : sectorMemH2 S u.val) : FermionSpace S N :=
  fermionKin S (countShell S N χ.val j u) (countMultiplier_graph S χ (shellCutoff j) (shellCutoff_smooth j) u hu).choose -
    countShell S N χ.val j (fermionKin S u hu)

/-- The commutator term, summed over the Fourier modes, cubes and shells and over finitely many
levels of the mixture, is bounded by a moment of the electron count and the weighted kinetic
energy. -/
theorem weighted_countCutoff_kinetic (Λ : Lattice) {R h₀ a : ℝ} (hh₀ : 0 < h₀) (ha : 0 < a)
    (cover : 3*(R+3*h₀) ≤ a) (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (y : Phys) (M : NeutralMotif Λ)
      (β : ℝ) (D : StateMixture M β l hl) {Z : ℝ} (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ Z m)
      (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let N := M.q*l^3
      let χ := countProfile_cartesian S y ha
      let η := (countProfile_cartesian S y (mul_pos two_pos ha)).val
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let θ j c := shellCubeCutoff S (toCell (toCoord S y)) (h j) c
      let v j t := shellCountCutoffKineticKet χ j (D.fermionKet t) (D.graph t)
      (∑ t ∈ Finset.range J, D.weight t * ∑ j ∈ F, (weightedShellCap j)^m *
        ∑ c ∈ labels R (h j), (((8*2^j:ℕ):ℝ))⁻¹ * (∑ b, ∑' e : Fin 2 × (Fin 3 → ℤ),
          ‖taggedReplacement S (cutoffPlaneWave S (θ j c) e.1 e.2) ((Q.cube j c e.1).g b) N (v j t)‖^2)) ≤
        ∑ t ∈ Finset.range J, D.weight t * (A * WeightedDerivatives.moment S (countWindow S y a) (m+3) (D.ψ t) +
          B * WeightedDerivatives.weightedKinetic S η η m (D.ψ t)) := by
  obtain ⟨A,B,hA,hB,ev⟩ := weighted_shell_countCutoff_column Λ hh₀ ha cover m
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [ev] with l col
  intro hl y M β D Z Q F J S N χ η h θ v
  have hN := particles_pos M hl
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (D.weight_nonneg t)
  refine le_trans ?_ (col hl y (D.ψ t) F)
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_)
    (pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) _)
  let C := ∫ q, tagWeight S (toCell (toCoord S y)) (h j) c q *
    ‖correction S (scalarJet (profileCountJet (N := N) χ) (shellCutoff_smooth j)) (D.ψ t) q‖^2 ∂fermionConfigMeasure S N
  have each (b : Fin (8*2^j)) :
      (∑' e : Fin 2 × (Fin 3 → ℤ), ‖taggedReplacement S (cutoffPlaneWave S (θ j c) e.1 e.2)
        ((Q.cube j c e.1).g b) N (v j t)‖^2) ≤ C := by
    have modes := kinetic_modes hN (θ j c) (fun s => (Q.cube j c s).g b) (D := 1)
      (fun s => by rw [(Q.cube j c s).unit b]; norm_num) (v j t)
    refine modes.2.trans_eq ?_
    rw [one_mul]
    change (∫ q, (∑ i, θ j c (q i).1^2) * ‖(shellCountCutoffKineticKet χ j (D.fermionKet t) (D.graph t)).val q‖^2
      ∂fermionConfigMeasure S N) = C
    unfold shellCountCutoffKineticKet
    rw [cutoff_error_val χ j (D.fermionKet t) (D.graph t)]
    rfl
  calc
    _ ≤ (((8*2^j:ℕ):ℝ))⁻¹ * ∑ _b : Fin (8*2^j), C := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => each b) (by positivity)
    _ = C := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

end ThermalCrystals.Interacting

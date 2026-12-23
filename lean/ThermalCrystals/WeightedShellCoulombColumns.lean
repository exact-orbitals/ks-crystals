module

public import ThermalCrystals.WeightedShellCoulombSum
public import ThermalCrystals.L2Norm

/-!
# The Coulomb term as a square-summable family of Fourier modes

The kernel of the Coulomb term is square integrable for each cube and orbital. Its Fourier
coefficients in the position of the replaced electron are states whose squared norms have a finite
sum. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

private theorem term_ne_top_of_sum {ι : Type*} (L : Finset ι) {i : ι} (hi : i ∈ L)
    (f : ι → ℝ≥0∞) (h : (∑ j ∈ L, f j) ≠ ⊤) : f i ≠ ⊤ :=
  (lt_of_le_of_lt (Finset.single_le_sum (f := f) (fun _ _ => zero_le) hi) h.lt_top).ne

private theorem right_ne_top_of_mul {a b : ℝ≥0∞} (ha : a ≠ 0) (h : a*b ≠ ⊤) : b ≠ ⊤ := by
  rintro rfl
  exact h (ENNReal.mul_top ha)

private theorem cubeCoulombMass_ne_top {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : StateMixture M β l hl) {y : Phys} {a R h₀ A : ℝ} (ha : 0 < a) {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2)
    (trace : ∀ (F : Finset ℕ) (J : ℕ), (∑ t ∈ Finset.range J, ENNReal.ofReal (B.weight t) *
      (((M.q*l^3:ℕ):ℝ≥0∞)*∑ j ∈ F, shellCoulombMass B.toGibbsCell ha Q s j t)) ≠ ⊤)
    (j : ℕ) {t : ℕ} (ht : B.weight t ≠ 0) {c : FourierMode}
    (hc : c ∈ labels R (weightedShellSpacing h₀ (weightedShellCap j) m))
    (k : Fin (8*2^j)) : cubeCoulombMass B.toGibbsCell ha Q s j t c k ≠ ⊤ := by
  let N := M.q*l^3
  have n0 : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (show 0 < N from particles_pos M hl))
  have p0 := (ENNReal.ofReal_pos.mpr ((B.weight_nonneg t).lt_of_ne' ht)).ne'
  have e := term_ne_top_of_sum _ (Finset.self_mem_range_succ t) _ (trace {j} (t+1))
  simp only [Finset.sum_singleton] at e
  have finite := right_ne_top_of_mul n0 (right_ne_top_of_mul p0 e)
  have cap : ENNReal.ofReal ((weightedShellCap j)^m) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos (zero_lt_one.trans_le (weightedShellCap_one_le j)) _)).ne'
  have sum := right_ne_top_of_mul cap finite
  have one := term_ne_top_of_sum _ hc _ sum
  have inv : (((8*2^j:ℕ):ℝ≥0∞))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact term_ne_top_of_sum _ (Finset.mem_univ k) _ (right_ne_top_of_mul inv one)

/-- The Fourier coefficients of the kernel for one cube and one orbital, with a bound of the sum
of their squared norms. -/
theorem cube_coulomb_columns {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) {y : Phys} {a R h₀ A : ℝ} (ha : 0 < a) (hh₀ : 0 < h₀)
    (cover : 3*(R+5*h₀) ≤ a) {m : ℕ} (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m)
    (s : Fin 2) (j t : ℕ) {c : FourierMode} (hc : c ∈ labels R (weightedShellSpacing h₀ (weightedShellCap j) m))
    (k : Fin (8*2^j)) (fin : cubeCoulombMass B ha Q s j t c k ≠ ⊤) :
    let S := Λ.supercell l hl
    let N := M.q*l^3
    let g := (Q.cube j c s).g k
    let θ := shellCubeCutoff S (toCell (toCoord S y)) (weightedShellSpacing h₀ (weightedShellCap j) m) c
    let u := countShell S N (countProfile_cartesian S y ha).val j (B.fermionKet t)
    ∃ X : (Fin 3 → ℤ) → FermionSpace S N,
      (∀ p v, inner ℂ v (X p) = replacementKernel S (cutoffPlaneWave S θ s p) g (coulomb M l hl B.green) v u) ∧
      Summable (fun p => ‖X p‖^2) ∧ ENNReal.ofReal (∑' p, ‖X p‖^2) ≤
        (N:ℝ≥0∞)*cubeCoulombMass B ha Q s j t c k := by
  intro S N g θ u
  let U := countWindow S y (a/2)
  let μ := fermionConfigMeasure S N
  let ν := spaceSpinMeasure S
  let V := coulomb M l hl B.green
  let K := relocKernel S (particles_pos M hl) V g θ u
  let mass := cubeCoulombMass B ha Q s j t c k
  have mk : AEStronglyMeasurable K (μ.prod ν) :=
    relocKernel_aestronglyMeasurable S (particles_pos M hl)
      (coulomb_aestronglyMeasurable M l hl B.green_eq.1.aestronglyMeasurable) g θ u
  have hc1 (q : SectorConfig N) : 1 ≤ ENNReal.ofReal (max 1 (electronCount U q)) :=
    ENNReal.one_le_ofReal.mpr (le_max_left ..)
  have joint : MemLp K 2 (μ.prod ν) := by
    refine (memLp_two_iff_integrable_sq_norm mk).mpr ⟨mk.norm.pow 2,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    simp only [← enorm_sq_eq_ofReal]
    rw [lintegral_prod _ (mk.aemeasurable.eNorm.pow_const 2)]
    refine lt_of_le_of_lt (b := mass) (lintegral_mono fun q => ?_) fin.lt_top
    calc _ = 1*(∫⁻ r, ‖K (q,r)‖ₑ^2 ∂ν) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (hc1 q) le_rfl
  have supp : ∀ᵐ r ∂ν, r.1 ∉ U → g r = 0 := by
    filter_upwards [(Q.cube j c s).vanishes k] with r off out
    apply off
    intro hit
    have hs := weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m
    exact out (shell_cube_ball_subset S y hs.1 hs.2 cover hc ((Q.cube j c s).subset_ball k hit))
  obtain ⟨X,rep,summ,bd⟩ := coulomb_columns (particles_pos M hl) V g θ s u U
    (measurableSet_radialCoreBall _ _ _) supp joint
  refine ⟨X,rep,summ,(ENNReal.ofReal_le_ofReal bd).trans ?_⟩
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  apply mul_le_mul' le_rfl
  refine (ofReal_integral_le_lintegral_of_ae_nonneg _ (.of_forall fun q =>
    mul_nonneg (electronCount_le U q).1 (integral_nonneg fun _ => sq_nonneg _))).trans ?_
  apply lintegral_mono
  intro q
  change ENNReal.ofReal (electronCount U q * ∫ r, ‖K (q,r)‖^2 ∂ν) ≤
    ENNReal.ofReal (max 1 (electronCount U q)) * ∫⁻ r, ‖K (q,r)‖ₑ^2 ∂ν
  rw [ENNReal.ofReal_mul (electronCount_le U q).1]
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..))
  refine (ofReal_integral_le_lintegral_of_ae_nonneg _ (.of_forall fun _ => sq_nonneg _)).trans_eq ?_
  exact lintegral_congr fun r => (enorm_sq_eq_ofReal (K (q,r))).symm

private theorem real_coulomb_sum_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) {y : Phys} {a R h₀ A : ℝ} (ha : 0 < a) {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (j t : ℕ)
    (v : FourierMode → Fin (8*2^j) → ℝ) (nn : ∀ c k, 0 ≤ v c k)
    (bd : ∀ c ∈ labels R (weightedShellSpacing h₀ (weightedShellCap j) m), ∀ k,
      ENNReal.ofReal (v c k) ≤ ((M.q*l^3:ℕ):ℝ≥0∞)*cubeCoulombMass B ha Q s j t c k) :
    let L := labels R (weightedShellSpacing h₀ (weightedShellCap j) m)
    ENNReal.ofReal ((weightedShellCap j)^m * ∑ c ∈ L, (((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, v c k) ≤
      ((M.q*l^3:ℕ):ℝ≥0∞)*shellCoulombMass B ha Q s j t := by
  intro L
  let n := 8*2^j
  let N := ((M.q*l^3:ℕ):ℝ≥0∞)
  let K := weightedShellCap j
  have kp := pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) m
  have np : 0 < (n:ℝ) := by dsimp [n]; positivity
  change ENNReal.ofReal (K^m * ∑ c ∈ L, (n:ℝ)⁻¹*∑ k, v c k) ≤
    N*(ENNReal.ofReal (K^m)*∑ c ∈ L, (n:ℝ≥0∞)⁻¹*∑ k, cubeCoulombMass B ha Q s j t c k)
  rw [ENNReal.ofReal_mul kp,mul_left_comm N,ENNReal.ofReal_sum_of_nonneg
    (fun c _ => mul_nonneg (inv_nonneg.mpr np.le) (Finset.sum_nonneg fun k _ => nn c k)),Finset.mul_sum _ _ N]
  apply mul_le_mul' le_rfl
  refine Finset.sum_le_sum fun c hc => ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr np.le),ENNReal.ofReal_inv_of_pos np,ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => nn c k),mul_left_comm N,Finset.mul_sum _ _ N]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => bd c hc k)

/-- The Fourier coefficients exist for all cubes and orbitals and all levels of positive weight.
Their squared norms, summed over the frequencies and spins, the cubes and shells and finitely many
levels of the mixture, are bounded by the weighted kinetic energy, a moment of the electron count
and the mean field energy in a larger ball. -/
theorem weighted_coulomb_columns (Λ : Lattice) (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ R h₀ A a : ℝ} (hη : GreenSmear ρ η.profile)
    (hρa : 2*ρ ≤ a) (ha : 0 < a) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a) (m : ℕ) :
    ∃ b₀ H C : ℝ, 0 < b₀ ∧ 0 ≤ H ∧ 0 ≤ C ∧ ∀ (b : ℝ) (hb : 0 < b), b₀ ≤ b → ∀ᶠ l in atTop,
      ∀ (hl : 1 ≤ l) (β : ℝ) (B : StateMixture M β l hl) (y : Phys) (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m),
      let S := Λ.supercell l hl
      let N := M.q*l^3
      let k := weightedShellDegree m
      let ζ := (countProfile_cartesian S y hb).val
      let χ := (countProfile_cartesian S y ha).val
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let θ j c := shellCubeCutoff S (toCell (toCoord S y)) (h j) c
      ∃ X : (j t : ℕ) → FourierMode → Fin (8*2^j) → Fin 2 × (Fin 3 → ℤ) → FermionSpace S N,
        (∀ j t, B.weight t ≠ 0 → ∀ c ∈ labels R (h j), ∀ k e v, inner ℂ v (X j t c k e) =
          replacementKernel S (cutoffPlaneWave S (θ j c) e.1 e.2) ((Q.cube j c e.1).g k)
            (coulomb M l hl B.green) v (countShell S N χ j (B.fermionKet t))) ∧
        (∀ j t c k, Summable (fun e => ‖X j t c k e‖^2)) ∧
        ∀ (F : Finset ℕ) (J : ℕ), (∑ t ∈ Finset.range J, B.weight t * ∑ j ∈ F,
          (weightedShellCap j)^m * ∑ c ∈ labels R (h j), (((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, ∑' e, ‖X j t c k e‖^2) ≤
          H+C*((∑ t ∈ Finset.range J, B.weight t * (WeightedDerivatives.weightedKinetic S ζ ζ k (B.ψ t) +
             WeightedDerivatives.moment S (countWindow S y b) (2*(k+2)+1) (B.ψ t))) +
            (∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 b) (fullSmearChart B.toGibbsCell η x (toCoord S y)))
              ∂B.configurationLaw).toReal) := by
  obtain ⟨b₀,H,C,hb₀,hH,hC,work⟩ := weighted_coulomb_sum Λ M η hη hρa ha hR hA hh₀ cover m
  refine ⟨b₀,2*H,2*C,hb₀,by positivity,by positivity,?_⟩
  intro b hb bb
  filter_upwards [work b hb bb,eventually_fit Λ (ρ := 2 * b)] with l coulombBound fit
  intro hl β B y Q S N k ζ χ h θ
  let p := B.weight
  let G (J : ℕ) := (∑ t ∈ Finset.range J, p t*(WeightedDerivatives.weightedKinetic S ζ ζ k (B.ψ t) +
    WeightedDerivatives.moment S (countWindow S y b) (2*(k+2)+1) (B.ψ t))) +
    (∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 b) (fullSmearChart B.toGibbsCell η x (toCoord S y))) ∂B.configurationLaw).toReal
  have G0 (J) : 0 ≤ G J := by
    have z0 (x) : 0 ≤ ζ x := profile_nonneg S y hb (fit hl) x
    exact add_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (B.weight_nonneg _)
      (add_nonneg (weightedKinetic_nonneg _ _ _ z0 z0 _) (moment_nonneg _ _ _))) ENNReal.toReal_nonneg
  let u (j t) := countShell S N χ j (B.fermionKet t)
  have build (j t : ℕ) (c : FourierMode) (s : Fin 2) (v : Fin (8*2^j)) :
      ∃ Y : (Fin 3 → ℤ) → FermionSpace S N, Summable (fun q => ‖Y q‖^2) ∧
        (B.weight t ≠ 0 → c ∈ labels R (h j) → (∀ q z, inner ℂ z (Y q) =
          replacementKernel S (cutoffPlaneWave S (θ j c) s q) ((Q.cube j c s).g v)
            (coulomb M l hl B.green) z (u j t)) ∧
          ENNReal.ofReal (∑' q, ‖Y q‖^2) ≤ (N:ℝ≥0∞)*cubeCoulombMass B.toGibbsCell ha Q s j t c v) := by
    by_cases hc : B.weight t ≠ 0 ∧ c ∈ labels R (h j)
    · have fin := cubeCoulombMass_ne_top B ha Q s
        (fun F J => (lt_of_le_of_lt (coulombBound hl β B y Q s F J) ENNReal.ofReal_lt_top).ne) j hc.1 hc.2 v
      obtain ⟨Y,rep,sm,bd⟩ := cube_coulomb_columns B.toGibbsCell ha hh₀ cover Q s j t hc.2 v fin
      exact ⟨Y,sm,fun _ _ => ⟨rep,bd⟩⟩
    · exact ⟨0,by simp,fun ht hc' => (hc ⟨ht,hc'⟩).elim⟩
  choose Y sm prop using build
  let X (j t : ℕ) (c : FourierMode) (v : Fin (8*2^j)) (e : Fin 2 × (Fin 3 → ℤ)) := Y j t c e.1 v e.2
  have spins (j t c v) := fin_prod_tsum (fun e => ‖X j t c v e‖^2) (fun _ => sq_nonneg _) (fun s => sm j t c s v)
  refine ⟨X,fun j t ht c hc v e => (prop j t c e.1 v ht hc).1 e.2,fun j t c v => (spins j t c v).1,?_⟩
  intro F J
  let value (s : Fin 2) (j t : ℕ) (c : FourierMode) (v : Fin (8*2^j)) := ∑' q, ‖Y j t c s v q‖^2
  let shell (s : Fin 2) (j t : ℕ) := (weightedShellCap j)^m * ∑ c ∈ labels R (h j),
    (((8*2^j:ℕ):ℝ))⁻¹ * ∑ v, value s j t c v
  let total (s : Fin 2) := ∑ t ∈ Finset.range J, p t*∑ j ∈ F, shell s j t
  have v0 (s j t c v) : 0 ≤ value s j t c v := tsum_nonneg fun _ => sq_nonneg _
  have s0 (s j t) : 0 ≤ shell s j t := by
    have pos := zero_le_one.trans (weightedShellCap_one_le j)
    dsimp only [shell]
    exact mul_nonneg (pow_nonneg pos _) (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun v _ => v0 s j t c v))
  have fixed (s) : total s ≤ H+C*G J := by
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hH (mul_nonneg hC (G0 J)))).mp
    refine le_trans ?_ (coulombBound hl β B y Q s F J)
    dsimp only [total]
    rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (B.weight_nonneg _)
      (Finset.sum_nonneg fun j _ => s0 s j t))]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ht : B.weight t = 0
    · simp [ht]
    rw [ENNReal.ofReal_mul (B.weight_nonneg _),ENNReal.ofReal_sum_of_nonneg (fun j _ => s0 s j t),Finset.mul_sum _ _ (N:ℝ≥0∞)]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact real_coulomb_sum_le B.toGibbsCell ha Q s j t (value s j t) (v0 s j t) (fun c hc v => (prop j t c s v ht hc).2)
  have eq (j t c v) : ∑' e, ‖X j t c v e‖^2 = value 0 j t c v + value 1 j t c v := by
    rw [(spins j t c v).2,Fin.sum_univ_two]
  calc _ = total 0 + total 1 := by
         simp_rw [eq]
         simp only [total,shell,Finset.sum_add_distrib,mul_add,p]
       _ ≤ (H+C*G J)+(H+C*G J) := add_le_add (fixed 0) (fixed 1)
       _ = _ := by change _ = 2*H+2*C*G J; ring

end ThermalCrystals.Interacting

module

public import ThermalCrystals.WeightedShellShortDensity
public import ThermalCrystals.TaggedHessianShortTagCost
public import ThermalCrystals.WeightedShellCutoffKinetic
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.L2Norm

/-!
# The short-range part at the old position

The squared short-range potential at the position of an electron is bounded by its kinetic energy,
by Hardy's inequality in the position of this electron. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

private theorem tagPolePowerWeight_bound {N : ℕ} (W : Set Cell) {Z : ℝ} (hZ : 0 ≤ Z)
    (d : ℕ) (q : SectorConfig N) :
    tagPolePowerWeight W Z d q ≤ ENNReal.ofReal
      ((2*(2:ℝ)^d*(1+Z)^2) * (1+electronCount W q)^(d+2)) := by
  let w := electronCount W q
  have wn : 0 ≤ w := (electronCount_le W q).1
  apply ENNReal.ofReal_le_ofReal
  have e := pow_le_pow_left₀ (by linarith : 0 ≤ 2+w) (by linarith : 2+w ≤ 2*(1+w)) d
  have sq := pow_le_pow_left₀ (by linarith : 0 ≤ w+Z) (by nlinarith [mul_nonneg hZ wn] : w+Z ≤ (1+Z)*(1+w)) 2
  change 2*(2+w)^d*(w+Z)^2 ≤ _
  calc _ ≤ 2*(2*(1+w))^d*((1+Z)*(1+w))^2 := by gcongr
    _ = _ := by dsimp only [w]; rw [pow_add,mul_pow,mul_pow]; ring

private theorem first_weight_integral {S : Lattice} {N : ℕ} (η : C(Cell,ℝ)) (hη : ∀ x, 0 ≤ η x)
    (i : Fin N) (d : ℕ) (u : FermionSpace S N) (hu : sectorMemH1 S u.val) :
    let μ := fermionConfigMeasure S N
    (N:ℝ≥0∞) * (∫⁻ q, ∑ j, ENNReal.ofReal (WeightedDerivatives.weight η η d i q) *
      ‖WeightedDerivatives.first S u.val i j q‖ₑ^2 ∂μ) = ENNReal.ofReal (WeightedDerivatives.weightedKinetic S η η d u.val) := by
  intro μ
  let g (t : Fin N) (j : Fin 3) (q : SectorConfig N) := WeightedDerivatives.weight η η d t q * ‖WeightedDerivatives.first S u.val t j q‖^2
  have nn (t : Fin N) (q : SectorConfig N) : 0 ≤ WeightedDerivatives.weight η η d t q :=
    (hη _).trans (weight_lower η η hη hη d t q)
  have pos (t : Fin N) (j : Fin 3) (q : SectorConfig N) : 0 ≤ g t j q := mul_nonneg (nn t q) (sq_nonneg _)
  have it (t j) : Integrable (g t j) μ := weight_integrable η η d t _
  have real : (N:ℝ) * (∫ q, ∑ j, g i j q ∂μ) = WeightedDerivatives.weightedKinetic S η η d u.val := by
    rw [integral_finsetSum _ fun j _ => it i j,Finset.mul_sum]
    unfold WeightedDerivatives.weightedKinetic
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [pair_self]
    exact (sum_window_perm (fun t t' => first_count_perm u hu η d j t t') i).symm
  rw [← real,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  apply congrArg ((N:ℝ≥0∞)*·)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun j _ => it i j)
    (.of_forall fun q => Finset.sum_nonneg fun j _ => pos i j q)]
  refine lintegral_congr fun q => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => pos i j q]
  exact Finset.sum_congr rfl fun j _ => by
    dsimp [g]; rw [ENNReal.ofReal_mul (nn i q),← sq_enorm_eq_ofReal]

/-- The squared short-range potential at the position of one electron, weighted by a power of the
count, is bounded by a moment of the count and the weighted kinetic energy in a larger ball. -/
theorem WindowFit.weighted_tag_pole_column {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : GibbsCell M β l hl) {a : ℝ} (ha : 0 < a) (hW : WindowFit (Λ.supercell l hl) a)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hρa : 2*ρ ≤ a)
    (y : Phys) {Z L : ℝ} (hZ : 0 ≤ Z) (Zbd : windowNuclearCharge M l hl (countWindow (Λ.supercell l hl) y a) ≤ Z)
    (Lbd : ∀ p, ‖fderiv ℝ (ballCount y (a/4)) p‖ ≤ L) (d t : ℕ) :
    let S := Λ.supercell l hl
    let N := M.q*l^3
    let i := (⟨0,particles_pos M hl⟩ : Fin N)
    let V := countWindow S y (a/2)
    let W := countWindow S y a
    let χ := (countProfile_cartesian S y (div_pos ha four_pos)).val
    let ζ := (countProfile_cartesian S y (mul_pos two_pos ha)).val
    let μ := fermionConfigMeasure S N
    let C := 2*(2:ℝ)^d*(1+Z)^2
    (N:ℝ≥0∞) * (∫⁻ q, ENNReal.ofReal ((1+electronCount V q)^d * χ (q i).1^2 *
      (shortPole M l hl (positiveShort S η) q (q i).1)^2) * ‖B.ψ t q‖ₑ^2 ∂μ) ≤
      ENNReal.ofReal ((8*C*L^2) * WeightedDerivatives.moment S W (d+2+1) (B.ψ t) +
        8*C*WeightedDerivatives.weightedKinetic S ζ ζ d (B.ψ t)) := by
  intro S N i V W χ ζ μ C
  let U := countWindow S y (a/4)
  let P (q : SectorConfig N) := chartLift S (windowChartBase S y) (q i).1
  let f := ballCount y (a/4)
  let G := tagPolePowerWeight (N := N) W Z d
  let u := B.fermionKet t
  let ψ := B.ψ t
  let z (q : SectorConfig N) := W.indicator (1 : Cell → ℝ) (q i).1
  let power (q : SectorConfig N) := (1+electronCount W q)^(d+2)
  let D (q : SectorConfig N) := ENNReal.ofReal (z q) * ENNReal.ofReal (power q) * ‖ψ q‖ₑ^2
  let K (q : SectorConfig N) := ∑ j, ENNReal.ofReal (WeightedDerivatives.weight ζ ζ d i q) * ‖WeightedDerivatives.first S ψ i j q‖ₑ^2
  have wm : MeasurableSet W := measurableSet_radialCoreBall _ _ _
  have z0 (q) : 0 ≤ z q := indicator_nonneg (fun _ _ => zero_le_one) _
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have L0 : 0 ≤ L := (norm_nonneg _).trans (Lbd 0)
  have usub : U ⊆ W := countWindow_mono S y (by linarith : a/4 ≤ a)
  have fit : 2*(2*a) < greenInjectivityRadius S := by have := hW.fit; linarith
  have fit4 : 2*(a/4) < greenInjectivityRadius S := by linarith
  have ζ0 (x) : 0 ≤ ζ x := profile_nonneg S y (mul_pos two_pos ha) fit _
  have ind (x : Cell) : W.indicator 1 x ≤ ζ x := by
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx,show ζ x = 1 from wideProfile_plateau S y ha fit x hx]; rfl
    · rw [indicator_of_notMem hx]; exact ζ0 x
  have ds (q) : ‖fderiv ℝ f (P q)‖^2 ≤ L^2*z q := by
    by_cases mem : (q i).1 ∈ W
    · rw [show z q = 1 from indicator_of_mem mem _,mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (Lbd _) 2
    · have off : (q i).1 ∉ U := fun h => mem (usub h)
      rw [show z q = 0 from indicator_of_notMem mem _,mul_zero,
        fderiv_of_notMem_tsupport (𝕜 := ℝ) (chartLift_notMem_tsupport_ballCount ha y off)]; simp
  have gs (q) : (f (P q))^2 * power q ≤ WeightedDerivatives.weight ζ ζ d i q := by
    have eq : f (P q) = χ (q i).1 := (hW.profile_eq_chart ha y _).symm
    have ran := countProfile_le_window S y (div_pos ha four_pos) fit4 (q i).1
    have le := (ran.2.trans (indicator_le_indicator_of_subset usub (fun _ => zero_le_one) _)).trans (ind _)
    have A : f (P q)^2 ≤ ζ (q i).1 := by
      rw [eq,pow_two]; exact (mul_le_of_le_one_right ran.1.1 ran.1.2).trans le
    have cnt : electronCount W q ≤ ∑ j, ζ (q j).1 := by rw [electronCount_eq_sum]; exact Finset.sum_le_sum fun j _ => ind _
    have nn := (electronCount_le W q).1
    rw [weight_eq]
    exact mul_le_mul A (pow_le_pow_left₀ (by linarith) (by linarith) _) (by dsimp [power]; positivity) (ζ0 _)
  have dmeas : Measurable D := by
    have zm : Measurable z := (measurable_const.indicator wm).comp (measurable_fst.comp (measurable_pi_apply i))
    have pm : Measurable power := ((measurable_electronCount wm).const_add 1).pow_const _
    exact (zm.ennreal_ofReal.mul pm.ennreal_ofReal).mul ((Lp.stronglyMeasurable ψ).measurable.eNorm.pow_const 2)
  have mass (q) : G q * (ENNReal.ofReal (2*‖fderiv ℝ f (P q)‖^2)*ENNReal.ofReal (‖ψ q‖^2)) ≤
      ENNReal.ofReal (2*C*L^2) * D q := by
    rw [sq_enorm_eq_ofReal]
    have bd : (C*power q)*(2*‖fderiv ℝ f (P q)‖^2) ≤ (2*C*L^2)*(z q*power q) := by
      have pp : 0 ≤ power q := by have := (electronCount_le W q).1; dsimp [power]; positivity
      calc _ ≤ (C*power q)*(2*(L^2*z q)) := by gcongr; exact ds q
        _ = _ := by ring
    refine (mul_le_mul' (tagPolePowerWeight_bound W hZ d q) le_rfl).trans ?_
    change ENNReal.ofReal (C*power q) * (_ * _) ≤ _
    rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg C0 (pow_nonneg (by linarith [(electronCount_le W q).1]) _))]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal bd) le_rfl).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C*L^2),ENNReal.ofReal_mul (z0 q)]
    dsimp only [D]; ring
  have grad (q) : G q * (ENNReal.ofReal (2*(f (P q))^2) *
      ENNReal.ofReal (∑ j, ‖hardySectorGradient S ψ i j q‖^2)) ≤ ENNReal.ofReal (2*C) * K q := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _),Finset.mul_sum,Finset.mul_sum]
    unfold K
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have bd : (C*power q)*(2*(f (P q))^2) ≤ (2*C)*WeightedDerivatives.weight ζ ζ d i q := by
      calc _ = (2*C)*((f (P q))^2*power q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (gs q) (by positivity)
    refine (mul_le_mul' (tagPolePowerWeight_bound W hZ d q) le_rfl).trans ?_
    change ENNReal.ofReal (C*power q)*(_ * _) ≤ _
    rw [← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg C0 (pow_nonneg (by linarith [(electronCount_le W q).1]) _))]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal bd) le_rfl).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C),mul_assoc]
    congr 2
    exact sq_enorm_eq_ofReal (fun x => WeightedDerivatives.first S ψ i j x) q
  have H := hW.tagPole_hardy_power B ha η hη hρa y d Zbd t
  have I : (∫⁻ q, ENNReal.ofReal ((1+electronCount V q)^d*χ (q i).1^2*
      (shortPole M l hl (positiveShort S η) q (q i).1)^2) * ‖ψ q‖ₑ^2 ∂μ) ≤
      4*(ENNReal.ofReal (2*C*L^2)*(∫⁻ q, D q ∂μ) + ENNReal.ofReal (2*C)*(∫⁻ q, K q ∂μ)) := by
    refine H.trans (mul_le_mul' le_rfl ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (dmeas.const_mul _)]
    exact lintegral_mono fun q => by rw [mul_add]; exact add_le_add (mass q) (grad q)
  have mD := tagged_window_moment B t wm wm (Subset.rfl) (d+2)
  have mK := first_weight_integral ζ ζ0 i d u (B.graph t).memH1
  have hm := moment_nonneg W (d+2+1) ψ
  have hk := weightedKinetic_nonneg ψ ζ ζ ζ0 ζ0 d
  calc
    _ ≤ (N:ℝ≥0∞)*(4*(ENNReal.ofReal (2*C*L^2)*(∫⁻ q, D q ∂μ)+ENNReal.ofReal (2*C)*(∫⁻ q, K q ∂μ))) := mul_le_mul' le_rfl I
    _ = 4*(ENNReal.ofReal (2*C*L^2)*((N:ℝ≥0∞)*(∫⁻ q, D q ∂μ)) + ENNReal.ofReal (2*C)*((N:ℝ≥0∞)*(∫⁻ q, K q ∂μ))) := by ring
    _ ≤ 4*(ENNReal.ofReal (2*C*L^2)*ENNReal.ofReal (WeightedDerivatives.moment S W (d+2+1) ψ) +
          ENNReal.ofReal (2*C)*ENNReal.ofReal (WeightedDerivatives.weightedKinetic S ζ ζ d ψ)) :=
      mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl mD) (mul_le_mul' le_rfl mK.le))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C*L^2),← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C),
        ← ENNReal.ofReal_add (by positivity) (by positivity),show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      apply congrArg ENNReal.ofReal
      dsimp only [ψ]
      ring

/-- The squared short-range potential at the old position, averaged over the orbitals and summed
over the cubes with the weight `K^{m+1}`. -/
def shortTagEnergy {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (η : NeutralSmear) {y : Phys} {R h₀ A : ℝ} {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (j : ℕ)
    (x : SectorConfig (M.q*l^3)) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let K := weightedShellCap j
  let h := weightedShellSpacing h₀ K m
  let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
  ENNReal.ofReal (K^(m+1)) * ∑ c ∈ labels R h,
    ENNReal.ofReal ((theta S (toCell (toCoord S y)) h c (x i).1)^2) *
    ((((8*2^j:ℕ):ℝ≥0∞))⁻¹ * ∑ b, ∫⁻ r, ENNReal.ofReal (‖(Q.cube j c s).g b r‖^2) *
        ENNReal.ofReal ((shortPole M l hl (positiveShort S η) x (x i).1)^2) ∂spaceSpinMeasure S)

private theorem shortTagEnergy_le {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (η : NeutralSmear) {y : Phys} {R h₀ A a : ℝ} {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (hh₀ : 0 < h₀)
    (ha : 0 < a) (cover : 3*(R+5*h₀) ≤ a/4) (fit : 2*(a/4) < greenInjectivityRadius (Λ.supercell l hl))
    (s : Fin 2) (j : ℕ) (x : SectorConfig (M.q*l^3)) :
    let S := Λ.supercell l hl
    let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
    let θ := (countProfile_cartesian S y (div_pos ha four_pos)).val
    shortTagEnergy M hl η Q s j x ≤ ENNReal.ofReal (125 * (weightedShellCap j)^(m+1) *
      (θ (x i).1^2 * (shortPole M l hl (positiveShort S η) x (x i).1)^2)) := by
  intro S i θ
  let K := weightedShellCap j
  let h := weightedShellSpacing h₀ K m
  let n := 8*2^j
  let p := toCell (toCoord S y)
  let P := (shortPole M l hl (positiveShort S η) x (x i).1)^2
  have P0 : 0 ≤ P := sq_nonneg _
  have nn : 0 < n := by dsimp [n]; positivity
  have ne : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast nn.ne'
  have K0 : 0 ≤ K := zero_le_one.trans (weightedShellCap_one_le j)
  have avg (c : FourierMode) :
      (n:ℝ≥0∞)⁻¹ * (∑ b, ∫⁻ r, ENNReal.ofReal (‖(Q.cube j c s).g b r‖^2) *
        ENNReal.ofReal P ∂spaceSpinMeasure S) = ENNReal.ofReal P := by
    simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_ofReal_norm_sq_Lp,(Q.cube j c s).unit]
    simp only [one_pow,ENNReal.ofReal_one,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc,ENNReal.inv_mul_cancel ne (ENNReal.natCast_ne_top n),one_mul]
  have overlap : ∑ c ∈ labels R h, (theta S p h c (x i).1)^2 ≤ 125 * θ (x i).1^2 := by
    by_cases hit : θ (x i).1 = 1
    · simpa only [hit,one_pow,mul_one] using (cube_overlap S p h (labels R h) (x i).1)
    · have hs := weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m
      have zero (c) (hc : c ∈ labels R h) : theta S p h c (x i).1 = 0 :=
        by_contra fun nz => hit (shell_cube_cutoff_plateau S y (div_pos ha four_pos) hs.1 hs.2 cover fit hc nz)
      rw [Finset.sum_eq_zero (fun c hc => by rw [zero c hc]; norm_num)]
      positivity
  change ENNReal.ofReal (K^(m+1)) * (∑ c ∈ labels R h, ENNReal.ofReal ((theta S p h c (x i).1)^2) *
    ((n:ℝ≥0∞)⁻¹ * ∑ b, ∫⁻ r, ENNReal.ofReal (‖(Q.cube j c s).g b r‖^2) * ENNReal.ofReal P ∂spaceSpinMeasure S)) ≤ _
  simp_rw [avg]
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun c _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun c _ => sq_nonneg _),← ENNReal.ofReal_mul (pow_nonneg K0 _)]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ K^(m+1)*((125*θ (x i).1^2)*P) := by gcongr
    _ = _ := by dsimp only [K,P]; ring

/-- The sum over the shells and finitely many levels of the mixture is bounded by a moment of
the electron count and the weighted kinetic energy, uniformly in the supercell. -/
theorem weighted_short_tag (Λ : Lattice) (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ R h₀ A a b : ℝ} (hη : GreenSmear ρ η.profile)
    (hρa : 2*ρ ≤ a) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a/2)
    (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a/4) (m : ℕ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ l in Filter.atTop, ∀ (hl : 1 ≤ l) (β : ℝ) (B : StateMixture M β l hl)
      (y : Phys) (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let μ := fermionConfigMeasure S (M.q*l^3)
      let χ := (countProfile_cartesian S y hb).val
      let ζ := (countProfile_cartesian S y (mul_pos two_pos ha)).val
      (∑ t ∈ Finset.range J, ENNReal.ofReal (B.weight t) * (((M.q*l^3:ℕ):ℝ≥0∞) *
        ∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellCutoff j (∑ i, χ (x i).1)^2) *
          shortTagEnergy M hl η Q s j x * ‖B.ψ t x‖ₑ^2 ∂μ)) ≤
        ENNReal.ofReal (∑ t ∈ Finset.range J, B.weight t *
          (C * WeightedDerivatives.moment S (countWindow S y a) (m+1+2+1) (B.ψ t) +
           D * WeightedDerivatives.weightedKinetic S ζ ζ (m+1) (B.ψ t))) := by
  obtain ⟨Z,hZ,Zbd⟩ := windowNuclearCharge_bound M (ρ := 2*a) (by positivity)
  obtain ⟨L,hL,Lbd⟩ := ballCount_fderiv_bound (div_pos ha four_pos)
  let d := m+1
  let T := 125*(5*(8:ℝ)^d)
  let H := 2*(2:ℝ)^d*(1+Z)^2
  let C := T*(8*H*L^2)
  let D := T*(8*H)
  have T0 : 0 ≤ T := by dsimp [T]; positivity
  have H0 : 0 ≤ H := by dsimp [H]; positivity
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C,D,C0,D0,?_⟩
  filter_upwards [eventually_windowFit Λ (a := a)] with l fits
  intro hl β B y Q s F J S μ χ ζ
  let V := countWindow S y (a/2)
  let W := countWindow S y a
  let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
  let θ := (countProfile_cartesian S y (div_pos ha four_pos)).val
  let P (x : SectorConfig (M.q*l^3)) := (shortPole M l hl (positiveShort S η) x (x i).1)^2
  let f (x : SectorConfig (M.q*l^3)) := (1+electronCount V x)^d * θ (x i).1^2 * P x
  have fit : 4*a < greenInjectivityRadius S := by have := (fits hl).fit; dsimp only [S]; linarith
  have fitb : 2*b < greenInjectivityRadius S := by linarith
  have pw (x : SectorConfig (M.q*l^3)) :
      (∑ j ∈ F, ENNReal.ofReal (shellCutoff j (∑ k, χ (x k).1)^2) * shortTagEnergy M hl η Q s j x) ≤
      ENNReal.ofReal (T*f x) := by
    have hn : 0 ≤ ∑ k, χ (x k).1 := Finset.sum_nonneg fun k _ => profile_nonneg S y hb fitb _
    have nw : ∑ k, χ (x k).1 ≤ electronCount V x := by
      refine le_trans ?_ (electronCount_mono (countWindow_mono S y hba) x)
      rw [electronCount_eq_sum]
      exact Finset.sum_le_sum fun k _ => (countProfile_le_window S y hb fitb _).2
    have e := shell_weight_sum_le hn nw (by norm_num : (0:ℝ) ≤ 125)
      (mul_nonneg (sq_nonneg (θ (x i).1)) (sq_nonneg _)) d 0 F (fun j => shortTagEnergy M hl η Q s j x)
      (fun j => by simpa only [pow_zero,mul_one] using shortTagEnergy_le M hl η Q hh₀ ha cover (by linarith) s j x)
    refine e.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp only [T,f,P, Nat.add_zero]
    ring
  let mass (t : ℕ) := WeightedDerivatives.moment S W (d+2+1) (B.ψ t)
  let kin (t : ℕ) := WeightedDerivatives.weightedKinetic S ζ ζ d (B.ψ t)
  have ζ0 (z) : 0 ≤ ζ z := profile_nonneg S y (mul_pos two_pos ha) (by linarith) _
  have mk0 (t) : 0 ≤ C*mass t+D*kin t :=
    add_nonneg (mul_nonneg C0 (moment_nonneg _ _ _)) (mul_nonneg D0 (weightedKinetic_nonneg _ _ _ ζ0 ζ0 _))
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (B.weight_nonneg _) (mk0 t))]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [ENNReal.ofReal_mul (B.weight_nonneg _)]
  apply mul_le_mul' le_rfl
  have sums : (∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellCutoff j (∑ k, χ (x k).1)^2) *
      shortTagEnergy M hl η Q s j x * ‖B.ψ t x‖ₑ^2 ∂μ) ≤
      ENNReal.ofReal T * ∫⁻ x, ENNReal.ofReal (f x) * ‖B.ψ t x‖ₑ^2 ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (finset_sum_lintegral_le F _).trans (lintegral_mono fun x => ?_)
    rw [← Finset.sum_mul]
    exact (mul_le_mul' (pw x) le_rfl).trans_eq (by rw [ENNReal.ofReal_mul T0,mul_assoc])
  refine (mul_le_mul' le_rfl sums).trans ?_
  rw [mul_left_comm]
  have hardy := (fits hl).weighted_tag_pole_column B.toGibbsCell ha η hη hρa y hZ (Zbd l hl y) (Lbd y) d t
  refine (mul_le_mul' le_rfl hardy).trans_eq ?_
  rw [← ENNReal.ofReal_mul T0]
  apply congrArg ENNReal.ofReal
  change T*((8*H*L^2)*mass t+8*H*kin t) = C*mass t+D*kin t
  dsimp only [C,D]
  ring

end ThermalCrystals.Interacting

import ThermalCrystals.Ground.ColdWeightedShellLongField
import ThermalCrystals.WeightedShellCoulombBank

/-! # Short and long Coulomb costs on the shrinking physical banks of a ground ensemble -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary WardShell TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

open private tagged_window_moment shell_window_price_point from ThermalCrystals.WeightedShellShortDensity
open private shortTagBankWork_le from ThermalCrystals.WeightedShellShortTag
open private smearedTagBankWork_measurable from ThermalCrystals.WeightedShellRelocation
open private measurable_pole_bank from ThermalCrystals.WeightedShellCoulombBank

/-- Short poles at the new anchor positions are bounded by the moment of each ground column. -/
theorem weighted_ground_short_anchor (Λ : Lattice) (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ R h₀ A a : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hρa : 2*ρ ≤ a) (ha : 0 < a) (hA : 0 ≤ A) (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in Filter.atTop, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl) (y : Phys)
      (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let μ := fermionConfigMeasure S (M.q*l^3)
      let χ := (physicalCountProfile S y ha).val
      let d := weightedShellDegree m
      (∑ t ∈ Finset.range J, ENNReal.ofReal (Γ.weight t) * (((M.q*l^3:ℕ):ℝ≥0∞) *
        ∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellGate j (∑ i, χ (x i).1)^2) *
          shortAnchorBankWork M hl η Q s j x * ‖Γ.cell.ψ t x‖ₑ^2 ∂μ)) ≤
        ENNReal.ofReal (C * ∑ t ∈ Finset.range J, Γ.weight t *
          WardPilot.moment S (countWindow S y a) (d+2+1) (Γ.cell.ψ t)) := by
  obtain ⟨Z,hZ,Zbd⟩ := windowNuclearCharge_bound M (ρ := 2*a) (by positivity)
  let c := 2*A*(2*poleMass a).toReal*(1+Z)^2
  let C := c*(5*8^(weightedShellDegree m))
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,C0,?_⟩
  filter_upwards [eventually_windowFit Λ ha] with l fits
  intro hl Γ y Q s F J S μ χ d
  let U := countWindow S y (a/2)
  let W := countWindow S y a
  let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
  have fit : 2*a < greenInjectivityRadius S := by have := (fits hl).fit; dsimp only [S]; linarith
  have pw (x : SectorConfig (M.q*l^3)) :
      (∑ j ∈ F, ENNReal.ofReal (shellGate j (∑ k, χ (x k).1)^2) * shortAnchorBankWork M hl η Q s j x) ≤
        ENNReal.ofReal (C*U.indicator 1 (x i).1*(1+taggedCount W x)^(d+2)) := by
    have hn : 0 ≤ ∑ k, χ (x k).1 := Finset.sum_nonneg fun k _ => profile_nonneg S y ha fit _
    have nw : ∑ k, χ (x k).1 ≤ taggedCount W x := by
      rw [taggedCount_eq_sum]; exact Finset.sum_le_sum fun k _ => (countProfile_le_window S y ha fit _).2
    exact shell_window_price_point hn nw c0 (indicator_nonneg (fun _ _ => zero_le_one) _) d 2 F _
      (fun j => shortAnchorBankWork_le M hl η hη hN hρa ha (fits hl) Q hA hh₀ cover hZ (Zbd l hl y) s j x)
  have col (t : ℕ) :
      ((M.q*l^3:ℕ):ℝ≥0∞) * (∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellGate j (∑ k, χ (x k).1)^2) *
        shortAnchorBankWork M hl η Q s j x * ‖Γ.cell.ψ t x‖ₑ^2 ∂μ) ≤
      ENNReal.ofReal C * ENNReal.ofReal (WardPilot.moment S W (d+2+1) (Γ.cell.ψ t)) := by
    let f := fun x : SectorConfig (M.q*l^3) => ENNReal.ofReal (U.indicator 1 (x i).1) *
      ENNReal.ofReal ((1+taggedCount W x)^(d+2)) * ‖Γ.cell.ψ t x‖ₑ^2
    have sums : (∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellGate j (∑ k, χ (x k).1)^2) *
        shortAnchorBankWork M hl η Q s j x * ‖Γ.cell.ψ t x‖ₑ^2 ∂μ) ≤
        ENNReal.ofReal C * ∫⁻ x, f x ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (finset_sum_lintegral_le F _).trans (lintegral_mono fun x => ?_)
      rw [← Finset.sum_mul]
      refine (mul_le_mul' (pw x) le_rfl).trans_eq ?_
      have z0 : 0 ≤ U.indicator (1 : Cell → ℝ) (x i).1 := indicator_nonneg (fun _ _ => zero_le_one) _
      rw [ENNReal.ofReal_mul (mul_nonneg C0 z0),ENNReal.ofReal_mul C0]
      dsimp only [f]; ring
    refine (mul_le_mul' le_rfl sums).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (tagged_window_moment Γ.cell t (measurableSet_radialCoreBall _ _ _)
      (measurableSet_radialCoreBall _ _ _) (countWindow_mono S y (by linarith : a/2 ≤ a)) _)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg C0
    (mul_nonneg (Γ.weight_nonneg _) (moment_nonneg _ _ _)))]
  refine Finset.sum_le_sum fun t _ => (mul_le_mul' le_rfl (col t)).trans_eq ?_
  rw [ENNReal.ofReal_mul C0,ENNReal.ofReal_mul (Γ.weight_nonneg _)]; ring

/-- Short poles at the original tag positions are paid by the local kinetic and moment costs. -/
theorem weighted_ground_short_tag (Λ : Lattice) (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ R h₀ A a b : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hρa : 2*ρ ≤ a) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a/2)
    (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a/4) (m : ℕ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ l in Filter.atTop, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (y : Phys) (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let μ := fermionConfigMeasure S (M.q*l^3)
      let χ := (physicalCountProfile S y hb).val
      let ζ := (physicalCountProfile S y (mul_pos two_pos ha)).val
      (∑ t ∈ Finset.range J, ENNReal.ofReal (Γ.weight t) * (((M.q*l^3:ℕ):ℝ≥0∞) *
        ∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellGate j (∑ i, χ (x i).1)^2) *
          shortTagBankWork M hl η Q s j x * ‖Γ.cell.ψ t x‖ₑ^2 ∂μ)) ≤
        ENNReal.ofReal (∑ t ∈ Finset.range J, Γ.weight t *
          (C * WardPilot.moment S (countWindow S y a) (m+1+2+1) (Γ.cell.ψ t) +
           D * WardPilot.weightedKinetic S ζ ζ (m+1) (Γ.cell.ψ t))) := by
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
  filter_upwards [eventually_windowFit Λ ha] with l fits
  intro hl Γ y Q s F J S μ χ ζ
  let V := countWindow S y (a/2)
  let W := countWindow S y a
  let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
  let θ := (physicalCountProfile S y (div_pos ha four_pos)).val
  let P (x : SectorConfig (M.q*l^3)) := (shortPole M l hl (positiveShort S η) x (x i).1)^2
  let f (x : SectorConfig (M.q*l^3)) := (1+taggedCount V x)^d * θ (x i).1^2 * P x
  have fit : 4*a < greenInjectivityRadius S := by have := (fits hl).fit; dsimp only [S]; linarith
  have fitb : 2*b < greenInjectivityRadius S := by linarith
  have pw (x : SectorConfig (M.q*l^3)) :
      (∑ j ∈ F, ENNReal.ofReal (shellGate j (∑ k, χ (x k).1)^2) * shortTagBankWork M hl η Q s j x) ≤
      ENNReal.ofReal (T*f x) := by
    have hn : 0 ≤ ∑ k, χ (x k).1 := Finset.sum_nonneg fun k _ => profile_nonneg S y hb fitb _
    have nw : ∑ k, χ (x k).1 ≤ taggedCount V x := by
      refine le_trans ?_ (taggedCount_mono (countWindow_mono S y hba) x)
      rw [taggedCount_eq_sum]
      exact Finset.sum_le_sum fun k _ => (countProfile_le_window S y hb fitb _).2
    have e := shell_window_price_point hn nw (by norm_num : (0:ℝ) ≤ 125)
      (mul_nonneg (sq_nonneg (θ (x i).1)) (sq_nonneg _)) d 0 F (fun j => shortTagBankWork M hl η Q s j x)
      (fun j => by simpa only [pow_zero,mul_one] using shortTagBankWork_le M hl η Q hh₀ ha cover (by linarith) s j x)
    refine e.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp only [T,f,P, Nat.add_zero]
    ring
  let mass (t : ℕ) := WardPilot.moment S W (d+2+1) (Γ.cell.ψ t)
  let kin (t : ℕ) := WardPilot.weightedKinetic S ζ ζ d (Γ.cell.ψ t)
  have ζ0 (z) : 0 ≤ ζ z := profile_nonneg S y (mul_pos two_pos ha) (by linarith) _
  have mk0 (t) : 0 ≤ C*mass t+D*kin t :=
    add_nonneg (mul_nonneg C0 (moment_nonneg _ _ _)) (mul_nonneg D0 (weightedKinetic_nonneg _ _ _ ζ0 ζ0 _))
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (Γ.weight_nonneg _) (mk0 t))]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [ENNReal.ofReal_mul (Γ.weight_nonneg _)]
  apply mul_le_mul' le_rfl
  have sums : (∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellGate j (∑ k, χ (x k).1)^2) *
      shortTagBankWork M hl η Q s j x * ‖Γ.cell.ψ t x‖ₑ^2 ∂μ) ≤
      ENNReal.ofReal T * ∫⁻ x, ENNReal.ofReal (f x) * ‖Γ.cell.ψ t x‖ₑ^2 ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (finset_sum_lintegral_le F _).trans (lintegral_mono fun x => ?_)
    rw [← Finset.sum_mul]
    exact (mul_le_mul' (pw x) le_rfl).trans_eq (by rw [ENNReal.ofReal_mul T0,mul_assoc])
  refine (mul_le_mul' le_rfl sums).trans ?_
  rw [mul_left_comm]
  have hardy := (fits hl).weighted_tag_pole_column Γ.cell ha η hη hN hρa y hZ (Zbd l hl y) (Lbd y) d t
  refine (mul_le_mul' le_rfl hardy).trans_eq ?_
  rw [← ENNReal.ofReal_mul T0]
  apply congrArg ENNReal.ofReal
  change T*((8*H*L^2)*mass t+8*H*kin t) = C*mass t+D*kin t
  dsimp only [C,D]
  ring

/-- The finite weighted trace of a family of shrinking-bank observables. -/
def GroundCell.shellBankTrace {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {y : Phys} {a : ℝ} (ha : 0 < a) (F : Finset ℕ) (J : ℕ)
    (f : ℕ → SectorConfig (M.q*l^3) → ℝ≥0∞) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let χ := (physicalCountProfile S y ha).val
  ∑ t ∈ Finset.range J, ENNReal.ofReal (Γ.weight t) * (((M.q*l^3:ℕ):ℝ≥0∞) * ∑ j ∈ F,
    ∫⁻ x, ENNReal.ofReal (shellGate j (∑ k, χ (x k).1)^2) * f j x * ‖Γ.cell.ψ t x‖ₑ^2
      ∂fermionConfigMeasure S (M.q*l^3))

/-- The short and smeared bank costs dominate the full physical Coulomb change under the ground weights. -/
theorem ground_coulombBankMass_split {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (hN : NewtonEnclosedMassLaw) {y : Phys} {a R h₀ A : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl)) {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (F : Finset ℕ) (J : ℕ) :
    let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
    let trace := Γ.shellBankTrace (y := y) ha F J
    (∑ t ∈ Finset.range J, ENNReal.ofReal (Γ.weight t) * (((M.q*l^3:ℕ):ℝ≥0∞) *
      ∑ j ∈ F, coulombBankMass Γ.cell ha Q s j t)) ≤
      3*(trace (fun j => smearedTagBankWork Γ.cell η Q s j i) +
        trace (shortAnchorBankWork M hl η Q s) + trace (shortTagBankWork M hl η Q s)) := by
  intro i tr
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let χ := (physicalCountProfile S y ha).val
  let gate (j : ℕ) (x : SectorConfig N) := ENNReal.ofReal (shellGate j (∑ k, χ (x k).1)^2)
  let p (t : ℕ) := ENNReal.ofReal (Γ.weight t)
  let long := fun j => smearedTagBankWork Γ.cell η Q s j i
  let newPole := shortAnchorBankWork M hl η Q s
  let oldPole := shortTagBankWork M hl η Q s
  let obs (f : ℕ → SectorConfig N → ℝ≥0∞) (j t : ℕ) :=
    ∫⁻ x, gate j x*f j x*‖Γ.cell.ψ t x‖ₑ^2 ∂μ
  have mg (j : ℕ) : Measurable (gate j) := by
    have cnt : Continuous (fun x : SectorConfig N => ∑ k, χ (x k).1) := by fun_prop
    exact (((shellGate_smooth j).continuous.comp cnt).pow 2).measurable.ennreal_ofReal
  have part (j t) : coulombBankMass Γ.cell ha Q s j t ≤ 3*(obs long j t+obs newPole j t+obs oldPole j t) := by
    refine (coulombBankMass_split Γ.cell η hη hN ha fit Q s j t).trans_eq (congrArg (3*·) ?_)
    have mψ := (Lp.stronglyMeasurable (Γ.cell.ψ t)).measurable.eNorm.pow_const 2
    have m1 : Measurable (fun x => gate j x*long j x*‖Γ.cell.ψ t x‖ₑ^2) :=
      ((mg j).mul (smearedTagBankWork_measurable Γ.cell η Q s j i)).mul mψ
    have m2 : Measurable (fun x => gate j x*newPole j x*‖Γ.cell.ψ t x‖ₑ^2) :=
      ((mg j).mul (measurable_pole_bank η hη Q s j (fun p => p.2.1) (measurable_fst.comp measurable_snd))).mul mψ
    dsimp only [obs]
    rw [← lintegral_add_left m1]
    have m12 : Measurable (fun x => gate j x*long j x*‖Γ.cell.ψ t x‖ₑ^2+gate j x*newPole j x*‖Γ.cell.ψ t x‖ₑ^2) := m1.add m2
    rw [← lintegral_add_left m12]
    exact lintegral_congr fun x => by dsimp only [gate,long,newPole,oldPole,χ,S]; ring
  change (∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, coulombBankMass Γ.cell ha Q s j t)) ≤ _
  refine (Finset.sum_le_sum (fun t (_ : t ∈ Finset.range J) => mul_le_mul' (le_refl (p t))
    (mul_le_mul' (le_refl (N:ℝ≥0∞)) (Finset.sum_le_sum (fun j (_ : j ∈ F) => part j t))))).trans_eq ?_
  change (∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, 3*(obs long j t+obs newPole j t+obs oldPole j t))) =
    3*((∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, obs long j t)) +
      (∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, obs newPole j t)) +
      ∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, obs oldPole j t))
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]
  simp only [mul_add,Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  ac_rfl

/-- Uniform scalar bound on the actual squared joint Coulomb kernels, with both short endpoints
and one unweighted physical field collar in the same ground ensemble. -/
theorem weighted_ground_coulomb_bank (Λ : Lattice) (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ R h₀ A a : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hρa : 2*ρ ≤ a) (ha : 0 < a) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a) (m : ℕ) :
    ∃ b₀ H C : ℝ, 0 < b₀ ∧ 0 ≤ H ∧ 0 ≤ C ∧ ∀ (b : ℝ) (hb : 0 < b), b₀ ≤ b → ∀ᶠ l in atTop,
      ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl) (y : Phys)
        (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let k := weightedShellDegree m
      let ζ := (physicalCountProfile S y hb).val
      (∑ t ∈ Finset.range J, ENNReal.ofReal (Γ.weight t) * (((M.q*l^3:ℕ):ℝ≥0∞) *
        ∑ j ∈ F, coulombBankMass Γ.cell ha Q s j t)) ≤ ENNReal.ofReal (H + C *
          ((∑ t ∈ Finset.range J, Γ.weight t *
            (WardPilot.weightedKinetic S ζ ζ k (Γ.cell.ψ t) +
             WardPilot.moment S (countWindow S y b) (2*(k+2)+1) (Γ.cell.ψ t))) +
           (∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 b) (fullSmearChart Γ.cell η x (toCoord S y)))
             ∂Γ.configurationLaw).toReal)) := by
  obtain ⟨L,hL,bank⟩ := weighted_ground_smeared_tag_bank Λ η
  obtain ⟨r,hr,long⟩ := bank hR hh₀
  obtain ⟨D,hD,anchor⟩ := weighted_ground_short_anchor Λ M η hη hN hρa ha hA hh₀ cover m
  have ha4 : 0 < 4*a := by positivity
  obtain ⟨U,V,hU,hV,tag⟩ := weighted_ground_short_tag Λ M η (A := A) hη hN (by linarith : 2*ρ ≤ 4*a)
    ha4 ha (by linarith) hh₀ (by linarith : 3*(R+5*h₀) ≤ (4*a)/4) m
  let q := 125*L*h₀^4
  let z := 125*128*h₀^2*smearMass η.profile
  let C := 15*z+3*(D+U+V)
  have mass0 : 0 ≤ smearMass η.profile := integral_nonneg fun _ => sq_nonneg _
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have z0 : 0 ≤ z := by dsimp [z]; positivity
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  let b₀ := max (16*a) r
  have b₀p : 0 < b₀ := hr.trans_le (le_max_right ..)
  refine ⟨b₀,15*q,C,b₀p,by positivity,C0,?_⟩
  intro b hb bb
  have ab : 16*a ≤ b := (le_max_left ..).trans bb
  have rb : r ≤ b := (le_max_right ..).trans bb
  filter_upwards [anchor,tag,eventually_fit Λ (mul_pos two_pos hb)] with l anc old fits
  intro hl Γ y Q s F J S k ζ
  let N := M.q*l^3
  let i := (⟨0,particles_pos M hl⟩ : Fin N)
  let tr := Γ.shellBankTrace (y := y) ha F J
  let p := Γ.weight
  let ξ := (physicalCountProfile S y (mul_pos two_pos ha4)).val
  let E (r' : ℝ) := ∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 r')
    (fullSmearChart Γ.cell η x (toCoord S y))) ∂Γ.configurationLaw
  let g (t : ℕ) := WardPilot.weightedKinetic S ζ ζ k (Γ.cell.ψ t) +
    WardPilot.moment S (countWindow S y b) (2*(k+2)+1) (Γ.cell.ψ t)
  let G := ∑ t ∈ Finset.range J, p t*g t
  have fit : 2*b < greenInjectivityRadius S := fits hl
  have fitA : 2*a < greenInjectivityRadius S := by linarith
  have ζ0 (x) : 0 ≤ ζ x := profile_nonneg S y hb fit _
  have ξ0 (x) : 0 ≤ ξ x := profile_nonneg S y (mul_pos two_pos ha4) (by linarith) _
  have deg : 4*m+9 ≤ k := le_max_left _ _
  have mom (t) {d : ℕ} (dk : d ≤ 2*(k+2)+1) {v : ℝ} (vb : v ≤ b) :
      WardPilot.moment S (countWindow S y v) d (Γ.cell.ψ t) ≤ g t :=
    (shell_moment_mono (countWindow_mono S y vb) (measurableSet_radialCoreBall _ _ _) dk _).trans
      (le_add_of_nonneg_left (weightedKinetic_nonneg _ _ _ ζ0 ζ0 _))
  have kin (t) : WardPilot.weightedKinetic S ξ ξ (m+1) (Γ.cell.ψ t) ≤ g t :=
    (shell_kinetic_mono (Γ.cell.ψ t) ξ0 (shell_profile_enlarge S y (mul_pos two_pos ha4) hb (by linarith) fit)
      (show m+1 ≤ k by omega)).trans (le_add_of_nonneg_right (moment_nonneg _ _ _))
  have g0 (t) : 0 ≤ g t := add_nonneg (weightedKinetic_nonneg _ _ _ ζ0 ζ0 _) (moment_nonneg _ _ _)
  have G0 : 0 ≤ G := Finset.sum_nonneg fun t _ => mul_nonneg (Γ.weight_nonneg _) (g0 t)
  have ns : tr (shortAnchorBankWork M hl η Q s) ≤ ENNReal.ofReal (D*G) := by
    refine (anc hl Γ y Q s F J).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hD))
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (mom t (by omega) (by linarith)) (Γ.weight_nonneg _)
  have ts : tr (shortTagBankWork M hl η Q s) ≤ ENNReal.ofReal ((U+V)*G) := by
    refine (old hl Γ y Q s F J).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [G]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    calc _ ≤ p t*(U*g t+V*g t) := mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (mom t (by omega) (by linarith)) hU)
            (mul_le_mul_of_nonneg_left (kin t) hV)) (Γ.weight_nonneg _)
      _ = _ := by ring
  obtain ⟨ef,efin⟩ := Γ.field_collar_enlarge η y rb
  have er : E r ≤ ENNReal.ofReal (E b).toReal := ef.trans_eq (ENNReal.ofReal_toReal efin).symm
  have ls : tr (fun j => smearedTagBankWork Γ.cell η Q s j i) ≤ ENNReal.ofReal (5*(q+z*(E b).toReal)) := by
    refine (long M l hl Γ y ha m J F s (by linarith) fitA (by linarith) Q).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5),ENNReal.ofReal_add q0 (mul_nonneg z0 ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul z0,ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl er))
  refine (ground_coulombBankMass_split Γ η hη hN ha fitA Q s F J).trans
    ((mul_le_mul' le_rfl (add_le_add (add_le_add ls ns) ts)).trans ?_)
  have E0 := ENNReal.toReal_nonneg (a := E b)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 5*(q+z*(E b).toReal)) (mul_nonneg hD G0),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (add_nonneg hU hV) G0),
    show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  apply ENNReal.ofReal_le_ofReal
  change 3*((5*(q+z*(E b).toReal)+D*G)+(U+V)*G) ≤ 15*q+C*(G+(E b).toReal)
  calc _ = 15*q+3*(D+U+V)*G+(15*z)*(E b).toReal := by ring
    _ ≤ 15*q+C*G+C*(E b).toReal := add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : 3*(D+U+V) ≤ C) G0) _)
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : 15*z ≤ C) E0)
    _ = _ := by ring

end ThermalCrystals.Ground

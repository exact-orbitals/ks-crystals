import ThermalCrystals.WeightedShellCubeProfile
import ThermalCrystals.SharedTaggedHessianShortAnchorCost

/-! # The physical short-range anchor kernel

The adaptive bank's density estimate includes the number of cubes and
the extra local count from the Coulomb column bound. Both endpoint tags
belong to a single fixed window. This estimate can be tested against a
nonnegative singular kernel without any pointwise cutoff at the pole.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
open WardShell TaggedHessian PhysicalSpectator RadialCountGate
open private sum_le_of_card_mul from ThermalCrystals.WeightedShellAnchorKinetic

private theorem input_in_count_window (S : Lattice) (y : Phys) {R h h₀ a : ℝ} (hh : 0 < h)
    (small : h ≤ h₀) (cover : 3*(R+5*h₀) ≤ a) {c : Index} (hc : c ∈ labels R h) (x : Cell)
    (hit : theta S (toCell (toCoord S y)) h c x ≠ 0) : x ∈ countWindow S y (a/2) := by
  let v := inputPoint S (toCell (toCoord S y)) x
  have hv : v ∈ closedBall (center h c) (4*h) := input_in_ball hh hit
  apply shell_cube_ball_subset S y hh small cover hc
  refine ⟨y+v,by simpa [mem_closedBall] using hv,?_⟩
  change toCell (toCoord S (y+v)) = x
  rw [show toCoord S (y+v) = toCoord S y + toCoord S v from Matrix.mulVec_add _ _ _]
  exact chart_inputPoint S (toCoord S y) x

/-- Native anchor density after squaring the input cutoff, averaging the
bank, and summing all cubes. The shell price includes a local count K in
addition to the target weight Kᵐ. -/
def WeightedShellBanks.shortDensity {S : Lattice} {y : Phys} {R h₀ A : ℝ} {m : ℕ}
    (Q : WeightedShellBanks S y R h₀ A m) (j : ℕ) (s : Fin 2) (x : Cell) (r : Cell × Fin 2) : ℝ :=
  let K := weightedShellCap j
  let h := weightedShellSpacing h₀ K m
  K^(m+1) * ∑ c ∈ labels R h, (theta S (toCell (toCoord S y)) h c x)^2 *
    ((((8*2^j:ℕ):ℝ))⁻¹ * ∑ b, ‖(Q.cube j c s).g b r‖^2)

theorem WeightedShellBanks.shortDensity_le {S : Lattice} {y : Phys} {R h₀ A a : ℝ} {m : ℕ}
    (Q : WeightedShellBanks S y R h₀ A m) (hA : 0 ≤ A) (hh₀ : 0 < h₀)
    (cover : 3*(R+5*h₀) ≤ a) (j : ℕ) (s : Fin 2) :
    let K := weightedShellCap j
    let U := countWindow S y (a/2)
    ∀ᵐ r ∂spaceSpinMeasure S, ∀ x, Q.shortDensity j s x r ≤
      A*K^(weightedShellDegree m) * U.indicator 1 x * U.indicator 1 r.1 := by
  intro K U
  let h := weightedShellSpacing h₀ K m
  let L := labels R h
  let θ := theta S (toCell (toCoord S y)) h
  have cap := weightedShellCap_one_le j
  have kn : 0 ≤ K := zero_le_one.trans cap
  have hs := weightedShellSpacing_bounds cap hh₀ m
  have cs : K ≤ K^3 := le_self_pow₀ cap (by decide)
  have allD := ae_all_iff.mpr fun c => Q.density j c s
  have off := ae_all_iff.mpr fun c => ae_all_iff.mpr fun b => (Q.cube j c s).vanishes b
  filter_upwards [allD,off] with r hr hrOff x
  have cut (c) (hc : c ∈ L) (out : x ∉ U) : θ c x = 0 := by
    by_contra nz
    exact out (input_in_count_window S y hs.1 hs.2 cover hc x nz)
  have anchorOff (c) (hc : c ∈ L) (b) (out : r.1 ∉ U) : (Q.cube j c s).g b r = 0 := by
    apply hrOff c b
    intro supp
    exact out (shell_cube_ball_subset S y hs.1 hs.2 cover hc ((Q.cube j c s).subset_ball b supp))
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx,Pi.one_apply,mul_one]
    by_cases hm : r.1 ∈ U
    · rw [indicator_of_mem hm,Pi.one_apply,mul_one]
      unfold WeightedShellBanks.shortDensity
      rw [Finset.mul_sum]
      apply sum_le_of_card_mul _ _ (mul_nonneg hA (pow_nonneg kn _))
      intro c hc
      let D := (((8*2^j:ℕ):ℝ))⁻¹ * ∑ b, ‖(Q.cube j c s).g b r‖^2
      have dn : 0 ≤ D := by dsimp [D]; positivity
      have cut1 : θ c x ^ 2 ≤ 1 := pow_le_one₀ (theta_range ..).1 (theta_range ..).2
      have B : K^m*(L.card:ℝ)*K^3*D ≤ A*K^(weightedShellDegree m) := hr c
      change (L.card:ℝ)*(K^(m+1)*(θ c x^2 * D)) ≤ _
      calc _ = (K^m*(L.card:ℝ)*K) * (θ c x^2*D) := by rw [pow_succ]; ring
        _ ≤ (K^m*(L.card:ℝ)*K^3)*D := by
          have fac : K^m*(L.card:ℝ)*K ≤ K^m*(L.card:ℝ)*K^3 := by gcongr
          exact mul_le_mul fac ((mul_le_mul_of_nonneg_right cut1 dn).trans_eq (one_mul D))
            (mul_nonneg (sq_nonneg _) dn) (by positivity)
        _ ≤ _ := B
    · rw [indicator_of_notMem hm,mul_zero]
      change K^(m+1)*(∑ c ∈ L, θ c x^2*((((8*2^j:ℕ):ℝ))⁻¹*∑ b, ‖(Q.cube j c s).g b r‖^2)) ≤ 0
      have zero (c) (hc : c ∈ L) : (∑ b, ‖(Q.cube j c s).g b r‖^2) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [anchorOff c hc b hm]; simp
      rw [Finset.sum_eq_zero (fun c hc => by rw [zero c hc]; ring),mul_zero]
  · rw [indicator_of_notMem hx,mul_zero,zero_mul]
    change K^(m+1)*(∑ c ∈ L, θ c x^2*((((8*2^j:ℕ):ℝ))⁻¹*∑ b, ‖(Q.cube j c s).g b r‖^2)) ≤ 0
    rw [Finset.sum_eq_zero (fun c hc => by rw [cut c hc hx]; ring),mul_zero]

private theorem average_test_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (L : Finset ι) (v : ι → α → ℝ) (hv : ∀ b r, 0 ≤ v b r) (w : ι → ℝ)
    (hw : ∀ b, 0 ≤ w b) (f : α → ℝ≥0∞) :
    (∑ b ∈ L, ENNReal.ofReal (w b) * ∫⁻ r, ENNReal.ofReal (v b r) * f r ∂μ) ≤
      ∫⁻ r, ENNReal.ofReal (∑ b ∈ L, w b*v b r) * f r ∂μ := by
  calc
    _ = ∑ b ∈ L, ∫⁻ r, ENNReal.ofReal (w b*v b r) * f r ∂μ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [ENNReal.ofReal_mul (hw b),mul_assoc]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ r, ∑ b ∈ L, ENNReal.ofReal (w b*v b r) * f r ∂μ := finset_sum_lintegral_le _ _
    _ = _ := by
      refine lintegral_congr fun r => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (hw b) (hv b r)),Finset.sum_mul]

/-- Test the complete averaged short-range bank against any nonnegative
kernel in the anchor coordinate. The kernel may be unbounded. -/
theorem WeightedShellBanks.short_anchor_test {S : Lattice} {y : Phys} {R h₀ A a : ℝ} {m : ℕ}
    (Q : WeightedShellBanks S y R h₀ A m) (hA : 0 ≤ A) (hh₀ : 0 < h₀)
    (cover : 3*(R+5*h₀) ≤ a) (j : ℕ) (s : Fin 2) (x : Cell) (f : Cell × Fin 2 → ℝ≥0∞) :
    let K := weightedShellCap j
    let h := weightedShellSpacing h₀ K m
    let U := countWindow S y (a/2)
    let μ := spaceSpinMeasure S
    ENNReal.ofReal (K^(m+1)) * (∑ c ∈ labels R h,
      ENNReal.ofReal ((theta S (toCell (toCoord S y)) h c x)^2) *
      ((((8*2^j:ℕ):ℝ≥0∞))⁻¹ * ∑ b, ∫⁻ r, ENNReal.ofReal (‖(Q.cube j c s).g b r‖^2) * f r ∂μ)) ≤
      ENNReal.ofReal (A*K^(weightedShellDegree m)*U.indicator 1 x) *
        ∫⁻ r, (Prod.fst ⁻¹' U).indicator f r ∂μ := by
  intro K h U μ
  let θ c := theta S (toCell (toCoord S y)) h c x
  let J := 8*2^j
  let v (c : Index) (b : Fin J) (r : Cell × Fin 2) := ‖(Q.cube j c s).g b r‖^2
  let dens (c : Index) (r : Cell × Fin 2) := ((J:ℝ)⁻¹)*∑ b, v c b r
  have Jp : 0 < J := by dsimp [J]; positivity
  have jInv : ENNReal.ofReal ((J:ℝ)⁻¹) = (J:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Jp), ENNReal.ofReal_natCast]
  have d0 (c r) : 0 ≤ dens c r := by dsimp [dens,v]; positivity
  have inner (c) :
      (J:ℝ≥0∞)⁻¹ * (∑ b, ∫⁻ r, ENNReal.ofReal (v c b r) * f r ∂μ) ≤
        ∫⁻ r, ENNReal.ofReal (dens c r) * f r ∂μ := by
    have price := average_test_le μ Finset.univ (v c) (fun _ _ => sq_nonneg _) (fun _ => (J:ℝ)⁻¹)
      (fun _ => by positivity) f
    simpa only [← Finset.mul_sum,jInv,dens] using price
  have first : (∑ c ∈ labels R h, ENNReal.ofReal ((θ c)^2) * ((J:ℝ≥0∞)⁻¹ *
      ∑ b, ∫⁻ r, ENNReal.ofReal (v c b r) * f r ∂μ)) ≤
      ∫⁻ r, ENNReal.ofReal (∑ c ∈ labels R h, (θ c)^2*dens c r) * f r ∂μ :=
    (Finset.sum_le_sum (fun c _ => mul_le_mul' le_rfl (inner c))).trans
      (average_test_le μ _ dens d0 (fun c => (θ c)^2) (fun c => sq_nonneg _) f)
  have kn : 0 ≤ K := zero_le_one.trans (weightedShellCap_one_le j)
  calc
    _ ≤ ENNReal.ofReal (K^(m+1)) * (∫⁻ r, ENNReal.ofReal (∑ c ∈ labels R h, (θ c)^2*dens c r) * f r ∂μ) :=
      mul_le_mul' le_rfl first
    _ = ∫⁻ r, ENNReal.ofReal (Q.shortDensity j s x r) * f r ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun r => ?_
      rw [← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg kn _)]
      rfl
    _ ≤ ∫⁻ r, ENNReal.ofReal (A*K^(weightedShellDegree m)*U.indicator 1 x) *
        (Prod.fst ⁻¹' U).indicator f r ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [Q.shortDensity_le hA hh₀ cover j s] with r bound
      have e := bound x
      by_cases hr : r.1 ∈ U
      · rw [indicator_of_mem (show r ∈ Prod.fst ⁻¹' U from hr)]
        rw [indicator_of_mem hr,Pi.one_apply,mul_one] at e
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal e) le_rfl
      · rw [indicator_of_notMem (show r ∉ Prod.fst ⁻¹' U from hr),mul_zero]
        rw [indicator_of_notMem hr,mul_zero] at e
        rw [ENNReal.ofReal_eq_zero.mpr e,zero_mul]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The new-position short pole tested on the physical anchor bank, before
integration in the old coordinates. -/
def shortAnchorBankWork {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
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
        ENNReal.ofReal ((shortPole M l hl (positiveShort S η) x r.1)^2) ∂spaceSpinMeasure S)

/-- The averaged squared new-position pole on a fixed shell costs its
density price and two powers of the hard local count. -/
theorem shortAnchorBankWork_le {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (η : NeutralSmear) {ρ a : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hρa : 2*ρ ≤ a) (ha : 0 < a) (hW : WindowFit (Λ.supercell l hl) a)
    {y : Phys} {R h₀ A Z : ℝ} {m : ℕ} (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m)
    (hA : 0 ≤ A) (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a) (hZ : 0 ≤ Z)
    (nuc : windowNuclearCharge M l hl (countWindow (Λ.supercell l hl) y a) ≤ Z)
    (s : Fin 2) (j : ℕ) (x : SectorConfig (M.q*l^3)) :
    let S := Λ.supercell l hl
    let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
    let U := countWindow S y (a/2)
    let W := countWindow S y a
    let P := (2*poleMass a).toReal
    shortAnchorBankWork M hl η Q s j x ≤ ENNReal.ofReal
      ((2*A*P*(1+Z)^2) * ((weightedShellCap j)^(weightedShellDegree m)) *
        (U.indicator 1 (x i).1) * (1+taggedCount W x)^2) := by
  intro S i U W P
  have bank := Q.short_anchor_test hA hh₀ cover j s (x i).1
    (fun r => ENNReal.ofReal ((shortPole M l hl (positiveShort S η) x r.1)^2))
  have pole := hW.shortAnchorPole_le (M := M) ha η hη hN hρa y x
  have n0 := (taggedCount_le W x).1
  have Z0 := windowNuclearCharge_nonneg M l hl W
  have cnt : 0 ≤ taggedCount W x + windowNuclearCharge M l hl W := add_nonneg n0 Z0
  have major : taggedCount W x + windowNuclearCharge M l hl W ≤ (1+Z)*(1+taggedCount W x) := by
    nlinarith only [nuc,mul_nonneg hZ n0]
  have Pid : 2*poleMass a = ENNReal.ofReal P :=
    (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) (poleMass_ne_top a))).symm
  let K := weightedShellCap j
  let T := A*K^(weightedShellDegree m)*U.indicator 1 (x i).1
  have ind0 : 0 ≤ U.indicator (1 : Cell → ℝ) (x i).1 := indicator_nonneg (fun _ _ => zero_le_one) _
  have kn : 0 ≤ K := zero_le_one.trans (weightedShellCap_one_le j)
  have hnT : 0 ≤ T := by dsimp [T]; positivity
  calc shortAnchorBankWork M hl η Q s j x ≤ ENNReal.ofReal T * shortAnchorPole M l hl η U x := bank
    _ ≤ ENNReal.ofReal T * (ENNReal.ofReal (2*(taggedCount W x + windowNuclearCharge M l hl W)^2) *
          (2*poleMass a)) := mul_le_mul' le_rfl pole
    _ ≤ ENNReal.ofReal T * (ENNReal.ofReal (2*((1+Z)*(1+taggedCount W x))^2) * (2*poleMass a)) := by
      gcongr
    _ = _ := by
      rw [Pid,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*((1+Z)*(1+taggedCount W x))^2),← ENNReal.ofReal_mul hnT]
      apply congrArg ENNReal.ofReal
      dsimp only [T,K]; ring

/-- A distinguished old tag in a window costs one extra power of the
hard window count, with no factor of the total particle number left. -/
private theorem tagged_window_moment {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : GibbsCell M β l hl) (t : ℕ) {U W : Set Cell}
    (hU : MeasurableSet U) (hW : MeasurableSet W) (sub : U ⊆ W) (r : ℕ) :
    let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
    let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
    ((M.q*l^3:ℕ):ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (U.indicator 1 (x i).1) *
      ENNReal.ofReal ((1+taggedCount W x)^r) * ‖B.ψ t x‖ₑ^2 ∂μ) ≤
        ENNReal.ofReal (WardPilot.moment (Λ.supercell l hl) W (r+1) (B.ψ t)) := by
  intro i μ
  let θ (z : Cell) := ENNReal.ofReal (U.indicator 1 z)
  let f := fun x : SectorConfig (M.q*l^3) => ENNReal.ofReal ((1+taggedCount W x)^r)
  have mf : Measurable f := ((measurable_taggedCount hW).const_add 1).pow_const r |>.ennreal_ofReal
  have mθ : Measurable θ := (measurable_const.indicator hU).ennreal_ofReal
  have eq := B.lintegral_tag_symmetrize θ mθ f mf (fun x σ => by dsimp [f]; rw [taggedCount_perm]) t
  rw [← moment_lintegral_eq hW]
  refine eq.le.trans (lintegral_mono fun x => mul_le_mul' ?_ le_rfl)
  have nn := (taggedCount_le W x).1
  have sum : ∑ b, θ (x b).1 = ENNReal.ofReal (taggedCount U x) := by
    rw [taggedCount_eq_sum,ENNReal.ofReal_sum_of_nonneg (fun b _ => indicator_nonneg (fun _ _ => zero_le_one) _)]
    rfl
  rw [sum,← ENNReal.ofReal_mul (taggedCount_le U x).1]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ (1+taggedCount W x)*(1+taggedCount W x)^r :=
          mul_le_mul_of_nonneg_right (by linarith [taggedCount_mono sub x]) (pow_nonneg (by linarith) _)
    _ = _ := (pow_succ' _ _).symm

private theorem shell_window_price_point {n w c z : ℝ} (hn : 0 ≤ n) (nw : n ≤ w) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (d r : ℕ) (F : Finset ℕ) (f : ℕ → ℝ≥0∞)
    (bd : ∀ j, f j ≤ ENNReal.ofReal (c * (weightedShellCap j)^d * z * (1+w)^r)) :
    ∑ j ∈ F, ENNReal.ofReal (shellGate j n ^ 2) * f j ≤
      ENNReal.ofReal ((c*(5*8^d))*z*(1+w)^(d+r)) := by
  have w0 := hn.trans nw
  calc
    _ ≤ ∑ j ∈ F, ENNReal.ofReal (shellGate j n ^ 2 * (c*(weightedShellCap j)^d*z*(1+w)^r)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul' le_rfl (bd j)
    _ = ENNReal.ofReal ((∑ j ∈ F, (weightedShellCap j)^d * shellGate j n^2) * (c*z*(1+w)^r)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by
        have := (zero_le_one.trans (weightedShellCap_one_le j)); positivity),Finset.sum_mul]
      exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun j _ => by ring)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have cap := (dyadic_shell_price_sum hn d F).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith : 0 ≤ 1+n) (by linarith : 1+n ≤ 1+w) d) (by positivity))
      calc _ ≤ (5*8^d*(1+w)^d) * (c*z*(1+w)^r) := mul_le_mul_of_nonneg_right cap (by positivity)
        _ = _ := by rw [pow_add]; ring

/-- The new-position short Coulomb pole, including the shell count, the
actual Fourier-column particle factor, and every physical anchor, is paid by
a pure fixed-window moment of each original Gibbs column. -/
theorem weighted_gibbs_short_anchor (Λ : Lattice) (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ R h₀ A a : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hρa : 2*ρ ≤ a) (ha : 0 < a) (hA : 0 ≤ A) (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in Filter.atTop, ∀ (hl : 1 ≤ l) (β : ℝ) (B : GibbsCell M β l hl) (y : Phys)
      (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let μ := fermionConfigMeasure S (M.q*l^3)
      let χ := (physicalCountProfile S y ha).val
      let d := weightedShellDegree m
      (∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) * (((M.q*l^3:ℕ):ℝ≥0∞) *
        ∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellGate j (∑ i, χ (x i).1)^2) *
          shortAnchorBankWork M hl η Q s j x * ‖B.ψ t x‖ₑ^2 ∂μ)) ≤
        ENNReal.ofReal (C * ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
          WardPilot.moment S (countWindow S y a) (d+2+1) (B.ψ t)) := by
  obtain ⟨Z,hZ,Zbd⟩ := windowNuclearCharge_bound M (ρ := 2*a) (by positivity)
  let c := 2*A*(2*poleMass a).toReal*(1+Z)^2
  let C := c*(5*8^(weightedShellDegree m))
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,C0,?_⟩
  filter_upwards [eventually_windowFit Λ ha] with l fits
  intro hl β B y Q s F J S μ χ d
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
        shortAnchorBankWork M hl η Q s j x * ‖B.ψ t x‖ₑ^2 ∂μ) ≤
      ENNReal.ofReal C * ENNReal.ofReal (WardPilot.moment S W (d+2+1) (B.ψ t)) := by
    let f := fun x : SectorConfig (M.q*l^3) => ENNReal.ofReal (U.indicator 1 (x i).1) *
      ENNReal.ofReal ((1+taggedCount W x)^(d+2)) * ‖B.ψ t x‖ₑ^2
    have sums : (∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellGate j (∑ k, χ (x k).1)^2) *
        shortAnchorBankWork M hl η Q s j x * ‖B.ψ t x‖ₑ^2 ∂μ) ≤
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
    exact mul_le_mul' le_rfl (tagged_window_moment B t (measurableSet_radialCoreBall _ _ _)
      (measurableSet_radialCoreBall _ _ _) (countWindow_mono S y (by linarith : a/2 ≤ a)) _)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg C0
    (mul_nonneg (canonicalGibbs_pos _ _).le (moment_nonneg _ _ _)))]
  refine Finset.sum_le_sum fun t _ => (mul_le_mul' le_rfl (col t)).trans_eq ?_
  rw [ENNReal.ofReal_mul C0,ENNReal.ofReal_mul (canonicalGibbs_pos _ _).le]; ring

end ThermalCrystals.PhysicalBoundary

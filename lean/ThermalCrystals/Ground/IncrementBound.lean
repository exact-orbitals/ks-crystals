module

public import ThermalCrystals.Ground.GreenDerivativeBound
public import ThermalCrystals.Ground.TwoHoleRegularMultiplier
public import ThermalCrystals.Ground.SelectedPairJointJets
public import ThermalCrystals.Ground.TwoHoleTailWeights
public import ThermalCrystals.Ground.TagIncrementMask
public import ThermalCrystals.Ground.TagIncrementBounds
public import ThermalCrystals.Ground.TagIncrementCoeff
public import ThermalCrystals.Ground.NormingPair
public import ThermalCrystals.Ground.TwoHoleLiftBase

/-!
# Derivatives of the potential near two electrons

Outside the two holes, the change of the potential when the two electrons that are held move away
from their centres is a smooth function of their positions. All its derivatives are bounded by a
constant times the product of the field amplitude and the count weight, uniformly in the
supercell. At a centre a derivative is an average of the field, and the Cauchy–Schwarz inequality
bounds the average by the field amplitude.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open Interacting SpectatorSymbol Transport

/-- The sum about the centre `c`. -/
theorem countKernel_sum_le_left (l : ℕ) (c R : Cell) {n : ℕ} (q : Fin n → Cell) :
    ∑ i, twoHoleCountKernel l c (q i) ≤ twoHoleCountMajorant l c R q - 1 := by
  unfold twoHoleCountMajorant
  have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    le_add_of_nonneg_right (twoHoleCountKernel_pos l R (q i)).le (a := twoHoleCountKernel l c (q i))
  linarith

/-- The sum about the centre `R`. -/
theorem countKernel_sum_le_right (l : ℕ) (c R : Cell) {n : ℕ} (q : Fin n → Cell) :
    ∑ i, twoHoleCountKernel l R (q i) ≤ twoHoleCountMajorant l c R q - 1 := by
  unfold twoHoleCountMajorant
  have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    le_add_of_nonneg_left (twoHoleCountKernel_pos l c (q i)).le (a := twoHoleCountKernel l R (q i))
  linarith

/-- An average of a field is bounded by a constant times its root mean square. -/
private theorem kernelAverage_linear {E : Phys → Phys} (hE : Continuous E) {r : ℝ} {κ : Phys → ℝ}
    (c : Phys) (d : ℕ) {B m : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z, ‖iteratedFDeriv ℝ d κ z‖ ≤ B)
    (hm : 0 < m) (mass : ∫ t in closedBall c r, ‖E t‖ ^ 2 ≤ m ^ 2) (v : Fin (d + 1) → Phys) :
    |∫ z in closedBall (0 : Phys) r,
        inner ℝ (E (c + z)) (v (Fin.last d)) * iteratedFDeriv ℝ d κ (-z) (Fin.init v)| ≤
      B * ((volume (closedBall (0 : Phys) r)).toReal + 1) / 2 * m * ∏ i, ‖v i‖ := by
  have key := abs_kernelAverage_le (E := fun t => m⁻¹ • E t) (hE.const_smul m⁻¹) (r := r) (κ := κ)
    c d hB0 hB v
  have out : ∫ z in closedBall (0 : Phys) r,
        inner ℝ (m⁻¹ • E (c + z)) (v (Fin.last d)) * iteratedFDeriv ℝ d κ (-z) (Fin.init v) =
      m⁻¹ * ∫ z in closedBall (0 : Phys) r,
        inner ℝ (E (c + z)) (v (Fin.last d)) * iteratedFDeriv ℝ d κ (-z) (Fin.init v) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by
      simp only [real_inner_smul_left]
      ring)
  have small : ∫ t in closedBall c r, ‖m⁻¹ • E t‖ ^ 2 ≤ 1 := by
    have eq (t : Phys) : ‖m⁻¹ • E t‖ ^ 2 = (m⁻¹) ^ 2 * ‖E t‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [eq]
    rw [integral_const_mul]
    calc (m⁻¹) ^ 2 * ∫ t in closedBall c r, ‖E t‖ ^ 2 ≤ (m⁻¹) ^ 2 * m ^ 2 :=
          mul_le_mul_of_nonneg_left mass (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hm.ne', one_pow]
  rw [out, abs_mul, abs_of_pos (inv_pos.mpr hm), inv_mul_le_iff₀ hm] at key
  have P : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  refine key.trans ?_
  calc _ ≤ m * (B * ((volume (closedBall (0 : Phys) r)).toReal + 1) / 2 * ∏ i, ‖v i‖) := by
        gcongr
    _ = _ := by ring

variable {Λ : Lattice}

/-- A derivative of the potential at the centre is bounded by a constant times the field
amplitude. -/
theorem oneTag_centre_linear (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (η : NeutralSmear) {ρ r : ℝ} (hη : GreenSmear ρ η.profile) {κ : Phys → ℝ}
    (hκ : GreenSmear r κ) (rρ : r ≤ ρ) {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (c R : Phys) {a t D : ℝ} (rt : r < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * a)
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) (clear : t + ρ ≤ D)
    (inj : max t ρ < greenInjectivityRadius (Λ.supercell l hl)) (p : TwoColumnIndex n)
    (one : twoHoleSymbol (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n p = 1)
    (d : ℕ) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z, ‖iteratedFDeriv ℝ d κ z‖ ≤ B) {r_obs m : ℝ}
    (hr : r ≤ r_obs) (hm : 0 < m)
    (mass : ∫ s in closedBall c r_obs,
        ‖twoHoleRestoredIonic M l hl G η c
            (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)) s +
          neutralField (Λ.supercell l hl) G η (List.ofFn fun i => (-1, (p.2.2.2 i).1))
            (greenProjection (Λ.supercell l hl) s)‖ ^ 2 ≤ m ^ 2) :
    ‖iteratedFDeriv ℝ (d + 1) (fun x => twoHoleOneTagIncrement M l hl g
        (greenProjection (Λ.supercell l hl) c) x p.2.2.2) 0‖ ≤
      B * ((volume (closedBall (0 : Phys) r)).toReal + 1) / 2 * m := by
  let S := Λ.supercell l hl
  let F : Phys → Phys := fun s =>
    twoHoleRestoredIonic M l hl G η c (twoHoleSiteCharge M l hl (greenProjection S c)) s +
      neutralField S G η (List.ofFn fun i => (-1, (p.2.2.2 i).1)) (greenProjection S s)
  have hF : Continuous F :=
    (twoHoleRestoredIonic_smooth M hl hG η hη c _).continuous.add
      (twoHole_smearField_smooth S hG η _).continuous
  have mass' : ∫ s in closedBall c r, ‖F s‖ ^ 2 ≤ m ^ 2 := by
    refine le_trans (setIntegral_mono_set ?_ ?_ ?_) mass
    · exact (by fun_prop : Continuous fun s => ‖F s‖ ^ 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    · exact ae_of_all _ fun s => sq_nonneg _
    · exact Eventually.of_forall fun s hs => closedBall_subset_closedBall hr hs
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have eq := norming_pointTaylor_field_integral M l hl hG g η hη hκ rρ hN c R rt fit sep clear
    inj p one d v
  dsimp only at eq
  rw [eq, Real.norm_eq_abs]
  exact kernelAverage_linear hF c d hB0 hB hm mass' v

/-- **The derivatives of the change of the potential when one electron moves.** -/
theorem exists_oneTag_jets (M : NeutralMotif Λ) (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
      ∀ r_obs : ℝ, 0 < r_obs → ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) {n : ℕ}, M.q * l ^ 3 = n + 2 →
      ∀ (R : Phys) (q : SectorConfig n),
        ((0, 0, 0, q) : TwoColumnIndex n) ∈ twoHoleSupport (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) (δ / (l : ℝ)) n →
      ∀ m : ℝ, 1 ≤ m →
        ∫ s in closedBall c r_obs,
          ‖twoHoleRestoredIonic M l hl G η c
              (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)) s +
            neutralField (Λ.supercell l hl) G η (List.ofFn fun i => (-1, (q i).1))
              (greenProjection (Λ.supercell l hl) s)‖ ^ 2 ≤ m ^ 2 →
        ContDiffOn ℝ ∞ (fun x => twoHoleOneTagIncrement M l hl g
          (greenProjection (Λ.supercell l hl) c) x q) (ball 0 a) ∧
        ∀ k ≤ K, ∀ x ∈ ball (0:Phys) a, ‖iteratedFDeriv ℝ k (fun x => twoHoleOneTagIncrement M l hl
            g
          (greenProjection (Λ.supercell l hl) c) x q) x‖ ≤
            C * (m + ∑ i, twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (q i).1) := by
  obtain ⟨Dc, hDc, sep⟩ := exists_crystalNucleus_clearance M c
  obtain ⟨ac, hac, bounds⟩ := oneTag_iteratedFDeriv_bounds M c
  set T := ‖toCoordCLM Λ‖
  have hT : 0 ≤ T := norm_nonneg _
  set i₀ := greenInjectivityRadius Λ
  have hi₀ : 0 < i₀ := (greenInjectivityRadius_spec Λ).1
  set ε := δ / (2 * (T + 1))
  have hε : 0 < ε := by positivity
  have hTε : T * (2 * ε) < δ := by
    have e : 2 * ε * (T + 1) = δ := by simp only [ε]; field_simp
    nlinarith
  set a := min (ac / 2) (min ε (min 1 (1 / (4 * (T + 1)))))
  have ha : 0 < a := by positivity
  have a₁ : a < ac := (min_le_left _ _).trans_lt (by linarith)
  have a₂ : a ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have a₃ : a ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have a₄ : T * a ≤ 1 / 4 := by
    have h : a ≤ 1 / (4 * (T + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc T * a ≤ T * (1 / (4 * (T + 1))) := mul_le_mul_of_nonneg_left h hT
      _ ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  set ρ₀ := min (Dc / 3) (min (ε / 2) (i₀ / 4))
  refine ⟨a, ha, ρ₀, by positivity, ?_⟩
  intro η ρ hη hρρ₀ r_obs hr K
  have hρ : 0 < ρ := hη.radius_pos
  have ρ₁ : ρ ≤ Dc / 3 := hρρ₀.trans (min_le_left _ _)
  have ρ₂ : ρ ≤ ε / 2 := hρρ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ρ₃ : ρ ≤ i₀ / 4 := hρρ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have fit : T * (2 * ρ + ρ) < 2 * δ := by nlinarith
  set r := min ρ r_obs
  obtain ⟨κ, hκ⟩ := exists_greenSmear (lt_min hρ hr : 0 < r)
  choose B hB₀ hB using fun d => GreenSmear.exists_iteratedFDeriv_bound hκ d
  have rρ : r ≤ ρ := min_le_left _ _
  obtain ⟨C, hC, B', hB', der⟩ := bounds (le_max_right K 5) hε a₁ a₂ a₃ a₄
  set vol := (volume (closedBall (0 : Phys) r)).toReal
  have hvol : 0 ≤ vol := ENNReal.toReal_nonneg
  set b := ∑ d ∈ Finset.range (max K 5), B d * (vol + 1) / 2
  have term (d : ℕ) : 0 ≤ B d * (vol + 1) / 2 := by have := hB₀ d; positivity
  have hb : 0 ≤ b := Finset.sum_nonneg fun d _ => term d
  refine ⟨(max K 5 : ℕ) * b + C + B', by positivity, ?_⟩
  intro l hl G hG g n hN R q mem m hm mass
  have hm₀ : 0 < m := by linarith
  have injS : i₀ ≤ greenInjectivityRadius (Λ.supercell l hl) :=
    greenInjectivityRadius_le_supercell Λ l hl
  have one : twoHoleSymbol (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (δ / (l : ℝ)) n (0, 0, 0, q) = 1 := by
    simp [twoHoleSymbol, mem]
  have centre (k : ℕ) (hk : k < max K 5) : ‖iteratedFDeriv ℝ k (fun x =>
      twoHoleOneTagIncrement M l hl g (greenProjection (Λ.supercell l hl) c) x q) 0‖ ≤ b * m := by
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, twoHoleOneTagIncrement_zero, norm_zero]
      positivity
    | succ d =>
      refine (oneTag_centre_linear M l hl hG g η hη hκ rρ hN c R (by linarith) fit sep
        (by linarith) (by rw [max_eq_left (by linarith)]; linarith) (0, 0, 0, q) one d (hB₀ d)
        (hB d) (min_le_right _ _) hm₀ mass).trans ?_
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun d => B d * (vol + 1) / 2)
        (fun d _ => term d) (Finset.mem_range.mpr (by omega))) hm₀.le
  obtain ⟨smooth, bound⟩ := der l hl hG g q
    (fun i => (twoHoleSymbol_torusDist hl (by linarith) one i).1) (by positivity) centre
  refine ⟨smooth, fun k hk x hx => (bound k (hk.trans (le_max_left _ _)) x hx).trans ?_⟩
  have hs : 0 ≤ ∑ i, twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (q i).1 :=
    Finset.sum_nonneg fun i _ => (twoHoleCountKernel_pos l _ _).le
  set s := ∑ i, twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (q i).1
  have h₁ : 0 ≤ ((max K 5 : ℕ) : ℝ) * b * s := by positivity
  have h₂ : 0 ≤ C * m := by positivity
  have h₃ : 0 ≤ B' * s := by positivity
  have h₄ : B' ≤ B' * m := le_mul_of_one_le_right hB' hm
  calc _ = ((max K 5 : ℕ) : ℝ) * b * m + C * s + B' := by ring
    _ ≤ ((max K 5 : ℕ) : ℝ) * b * m + C * s + B' * m + (((max K 5 : ℕ) : ℝ) * b * s + C * m +
        B' * s) := by linarith
    _ = _ := by ring

/-- The derivative of a sum of functions of the first position, of the second position and of
both. -/
private theorem split_jet {f₁ f₂ : Phys → ℝ} {P H : Phys × Phys → ℝ} {a₁ a₂ B₁ B₂ B₃ : ℝ}
    {z : Phys × Phys} {k : ℕ} (s₁ : ContDiffOn ℝ ∞ f₁ (ball 0 a₁))
        (s₂ : ContDiffOn ℝ ∞ f₂ (ball 0 a₂))
    (s₃ : ContDiffAt ℝ ∞ P z) (h₁ : z.1 ∈ ball (0:Phys) a₁) (h₂ : z.2 ∈ ball (0:Phys) a₂)
    (eq : H =ᶠ[𝓝 z] fun w => f₁ w.1 + f₂ w.2 + P w)
    (b₁ : ‖iteratedFDeriv ℝ k f₁ z.1‖ ≤ B₁) (b₂ : ‖iteratedFDeriv ℝ k f₂ z.2‖ ≤ B₂)
    (b₃ : ‖iteratedFDeriv ℝ k P z‖ ≤ B₃) : ‖iteratedFDeriv ℝ k H z‖ ≤ B₁ + B₂ + B₃ := by
  have le (n : ℕ) : ((n : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have c₁ : ContDiffAt ℝ k (fun w : Phys × Phys => f₁ w.1) z :=
    ((s₁.contDiffAt (isOpen_ball.mem_nhds h₁)).comp z contDiff_fst.contDiffAt).of_le (le k)
  have c₂ : ContDiffAt ℝ k (fun w : Phys × Phys => f₂ w.2) z :=
    ((s₂.contDiffAt (isOpen_ball.mem_nhds h₂)).comp z contDiff_snd.contDiffAt).of_le (le k)
  have e₁ : ‖iteratedFDeriv ℝ k (fun w : Phys × Phys => f₁ w.1) z‖ ≤ B₁ := by
    have h := affine_jet_bound (ContinuousLinearMap.fst ℝ Phys Phys) 0 isOpen_ball s₁ z
      (by simpa using h₁) k
    simp only [zero_add, ContinuousLinearMap.coe_fst'] at h
    exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ..))).trans b₁)
  have e₂ : ‖iteratedFDeriv ℝ k (fun w : Phys × Phys => f₂ w.2) z‖ ≤ B₂ := by
    have h := affine_jet_bound (ContinuousLinearMap.snd ℝ Phys Phys) 0 isOpen_ball s₂ z
      (by simpa using h₂) k
    simp only [zero_add, ContinuousLinearMap.coe_snd'] at h
    exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ..))).trans b₂)
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
  change ‖iteratedFDeriv ℝ k (((fun w : Phys × Phys => f₁ w.1) + fun w => f₂ w.2) + P) z‖ ≤ _
  have c₁₂ : ContDiffAt ℝ k ((fun w : Phys × Phys => f₁ w.1) + fun w => f₂ w.2) z := c₁.add c₂
  rw [iteratedFDeriv_add_apply c₁₂ (s₃.of_le (le k)), iteratedFDeriv_add_apply c₁ c₂]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e₁ e₂)) b₃)

/-- The configurations of the other electrons outside both holes. -/
abbrev HoleExterior (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (c R : Phys) (δ : ℝ) :
    Set (SectorConfig (M.q * l ^ 3 - 2)) :=
  twoHoleExteriorSet (M.q * l ^ 3 - 2) (reducePosition (Λ.supercell l hl) c)
    (reducePosition (Λ.supercell l hl) R) (δ / (l:ℝ))

/-- The product of the field amplitude and the count weight, for the charges at the two centres. -/
def GroundCell.tagWeight {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (η : NeutralSmear) (c R : Phys) (r_obs : ℝ) (q : SectorConfig (M.q * l ^ 3 - 2)) : ℝ :=
  E.twoHoleFieldFn η c R (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) c))
    (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R)) r_obs (fun i => (q i).1) *
      twoHoleCountFn (hl := hl) c R (fun i => (q i).1)

/-- `F` is the change of the potential near the two electrons that are held, as a smooth function
of their positions, with derivatives up to order `K` bounded by `C` times the weight. -/
structure IncrementJets {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (η : NeutralSmear) (c R : Phys)
    (r_obs δ a C : ℝ) (K : ℕ) (F : Phys × Phys → C(HoleExterior M l hl c R δ, ℝ)) : Prop where
  smooth : ContDiffOn ℝ ∞ F (ball 0 a)
  value : ∀ z ∈ ball (0 : Phys × Phys) a, ∀ q : HoleExterior M l hl c R δ,
    F z q = E.twoHolePotentialIncrement hN g (reducePosition (Λ.supercell l hl) c)
      (reducePosition (Λ.supercell l hl) R) z q.val
  bound : ∀ k ≤ K, ∀ z ∈ ball (0 : Phys × Phys) a, ∀ (q : HoleExterior M l hl c R δ)
    (t : Fin k → Phys × Phys),
    |iteratedFDeriv ℝ k F z t q| ≤ C * E.tagWeight η c R r_obs q.val * ∏ i, ‖t i‖

/-- **The derivatives of the change of the potential.** One ball of positions, chosen from the
size of the holes, serves every order, every supercell and every sufficiently small smearing. -/
theorem exists_increment_jets (M : NeutralMotif Λ) {c R : Phys} (ne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ a > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∀ (η : NeutralSmear) {ρ : ℝ},
      GreenSmear ρ η.profile → ρ ≤ ρ₀ → ∀ r_obs : ℝ, 0 < r_obs → ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
        (hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2)
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
      ∃ F, IncrementJets E hN g η c R r_obs δ a C K F := by
  obtain ⟨δ₀, hδ₀, model⟩ := exists_twoHole_compact_multiplier M ne
  refine ⟨δ₀, hδ₀, fun δ hδ small => ?_⟩
  obtain ⟨a₀, ha₀, L₀, model⟩ := model δ hδ small
  obtain ⟨a₁, ha₁, ρ₁, hρ₁, jets₁⟩ := exists_oneTag_jets M c hδ
  obtain ⟨a₂, ha₂, ρ₂, hρ₂, jets₂⟩ := exists_oneTag_jets M R hδ
  obtain ⟨a₃, ha₃, P, hP, L₃, pair⟩ := twoHoleSelectedPairIncrement_joint_jets Λ ne
  refine ⟨min (min a₀ a₃) (min a₁ a₂), by positivity, min ρ₁ ρ₂, by positivity, ?_⟩
  intro η ρ hη hρ r_obs hr K
  obtain ⟨C₁, hC₁, jets₁⟩ := jets₁ η hη (hρ.trans (min_le_left _ _)) r_obs hr K
  obtain ⟨C₂, hC₂, jets₂⟩ := jets₂ η hη (hρ.trans (min_le_right _ _)) r_obs hr K
  set C₃ := ∑ k ∈ Finset.range (K + 1), P k
  have hC₃ : 0 ≤ C₃ := Finset.sum_nonneg fun k _ => hP k
  refine ⟨2 * C₁ + 2 * C₂ + C₃, by positivity, max L₀ L₃, ?_⟩
  intro l hL hl E hN g
  let X := reducePosition (Λ.supercell l hl) c
  let Y := reducePosition (Λ.supercell l hl) R
  obtain ⟨F, smooth, value⟩ := model l hl ((le_max_left _ _).trans hL) E hN g
  have sub₀ : ball (0 : Phys × Phys) (min (min a₀ a₃) (min a₁ a₂)) ⊆ ball 0 a₀ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨F, smooth.mono sub₀, fun z hz => value z (sub₀ hz), ?_⟩
  intro k hk z hz q t
  have hz' := lt_min_iff.mp (mem_ball_zero_iff.mp hz)
  have hz₃ : ‖z‖ < a₃ := (lt_min_iff.mp hz'.1).2
  have hz₁ : ‖z.1‖ < a₁ := (norm_fst_le z).trans_lt (lt_min_iff.mp hz'.2).1
  have hz₂ : ‖z.2‖ < a₂ := (norm_snd_le z).trans_lt (lt_min_iff.mp hz'.2).2
  set Fm := E.twoHoleFieldFn η c R (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) r_obs
    (fun i => (q.val i).1)
  set Sm := GroundCell.twoHoleCountFn (M := M) (hl := hl) c R (fun i => (q.val i).1)
  have hF : 1 ≤ Fm := E.one_le_twoHoleFieldFn η c R _ _ r_obs _
  have hS : 1 ≤ Sm := one_le_twoHoleCountMajorant l _ _ _
  have masses := E.fieldSymbol_patch_le η c R (twoHoleSiteCharge M l hl X)
    (twoHoleSiteCharge M l hl Y) r_obs (0, 0, 0, q.val) (K₁ := Fm) le_rfl
  obtain ⟨sm₁, b₁⟩ := jets₁ l hl E.cell.green_eq g hN R q.val q.property Fm hF masses.1
  obtain ⟨sm₂, b₂⟩ := jets₂ l hl E.cell.green_eq g hN c q.val (fun i => (q.property i).symm) Fm hF
    masses.2
  obtain ⟨sm₃, -, b₃⟩ := pair l ((le_max_right _ _).trans hL) hl E.cell.green_eq g z.1 z.2
    ((norm_fst_le z).trans hz₃.le) ((norm_snd_le z).trans hz₃.le)
  have k₁ : ∑ i, twoHoleCountKernel l X (q.val i).1 ≤ Sm - 1 := countKernel_sum_le_left l X Y _
  have k₂ : ∑ i, twoHoleCountKernel l Y (q.val i).1 ≤ Sm - 1 := countKernel_sum_le_right l X Y _
  have near : (fun w => F w q) =ᶠ[𝓝 z] fun w => twoHoleOneTagIncrement M l hl g X w.1 q.val +
      twoHoleOneTagIncrement M l hl g Y w.2 q.val + twoHoleSelectedPairIncrement g X Y w.1 w.2 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (value w (sub₀ hw) q).trans (E.twoHolePotentialIncrement_split hN g X Y w q.val)
  have total := split_jet sm₁ sm₂ sm₃ (mem_ball_zero_iff.mpr hz₁) (mem_ball_zero_iff.mpr hz₂) near
    (b₁ k hk _ (mem_ball_zero_iff.mpr hz₁)) (b₂ k hk _ (mem_ball_zero_iff.mpr hz₂)) (b₃ k).1
  have read : iteratedFDeriv ℝ k F z t q = iteratedFDeriv ℝ k (fun w => F w q) z t := by
    have at_z : ContDiffAt ℝ k F z := (smooth.contDiffAt (isOpen_ball.mem_nhds (sub₀ hz))).of_le
      (by exact_mod_cast le_top)
    have h := (ContinuousMap.evalCLM ℝ q).iteratedFDeriv_comp_left at_z le_rfl
    exact (congrArg (fun T => T t) h).symm
  have hP' : P k ≤ C₃ := Finset.single_le_sum (f := P) (fun k _ => hP k)
    (Finset.mem_range.mpr (by omega))
  have cost : C₁ * (Fm + ∑ i, twoHoleCountKernel l X (q.val i).1) +
      C₂ * (Fm + ∑ i, twoHoleCountKernel l Y (q.val i).1) + P k ≤
        (2 * C₁ + 2 * C₂ + C₃) * (Fm * Sm) := by
    have h₀ : Fm + (Sm - 1) ≤ 2 * (Fm * Sm) := by nlinarith
    have h₁ : 1 ≤ Fm * Sm := one_le_mul_of_one_le_of_one_le hF hS
    have h₂ := mul_le_mul_of_nonneg_left ((add_le_add_right k₁ Fm).trans h₀) hC₁
    have h₃ := mul_le_mul_of_nonneg_left ((add_le_add_right k₂ Fm).trans h₀) hC₂
    have h₄ : P k ≤ C₃ * (Fm * Sm) := hP'.trans (le_mul_of_one_le_right hC₃ h₁)
    linarith
  refine (congrArg abs read).trans_le ?_
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ t).trans ?_
  exact mul_le_mul_of_nonneg_right (total.trans cost) (Finset.prod_nonneg fun i _ => norm_nonneg _)

end ThermalCrystals.Ground

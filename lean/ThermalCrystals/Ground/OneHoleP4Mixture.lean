import ThermalCrystals.Ground.OneHoleP4IntegratedGradient
import ThermalCrystals.Ground.OneHoleP4FieldDerivativeMoment
import ThermalCrystals.Ground.OneHoleEvenMomentYoung

/-! # Fourth-power Young estimate on the physical ground mixture -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic SpectatorSymbol Transport
open private integrable_norm_sq from ThermalCrystals.Ground.SpectatorForm
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

/-- The fixed physical cutoff data consumed by the canonical signed
receiver, with gradient support in the same enlarged count patch. -/
structure P4PatchCutoff (S : Lattice) (z : Phys) (t R B : ℝ) where
  cutoff : Cell → ℝ
  smooth : ContDiff ℝ 1 (fun x : Phys => cutoff (greenProjection S x))
  support : ∀ θ ∉ radialCoreBall S z t, cutoff θ = 0
  shell : ∃ ε > (0 : ℝ), ∃ O : Set Phys, IsOpen O ∧
    (∀ y : Phys, t ≤ ‖y-z‖ → ‖y-z‖ ≤ t+ε → y ∈ O) ∧
    (∀ y ∈ O, cutoff (greenProjection S y) = 0)
  square_le : ∀ θ, cutoff θ ^ 2 ≤
    (radialCoreBall S z R).indicator (fun _ => (1 : ℝ)) θ
  gradient_le : ∀ x : Phys, (∑ j : Fin 3, (fderiv ℝ (fun y : Phys =>
      cutoff (greenProjection S y)) x (EuclideanSpace.single j (1 : ℝ)))^2) ≤
    B * (radialCoreBall S z R).indicator (fun _ => (1 : ℝ)) (greenProjection S x)

private structure PositiveBounded {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bound : ∃ C, ∀ x, f x ≤ C

private theorem PositiveBounded.add {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : PositiveBounded f) (hg : PositiveBounded g) :
    PositiveBounded (fun x => f x + g x) := by
  obtain ⟨B, hB⟩ := hf.bound
  obtain ⟨C, hC⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas, fun x => add_nonneg (hf.nonneg x) (hg.nonneg x),
    B+C, fun x => add_le_add (hB x) (hC x)⟩

private theorem PositiveBounded.mul {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : PositiveBounded f) (hg : PositiveBounded g) :
    PositiveBounded (fun x => f x * g x) := by
  obtain ⟨B, hB⟩ := hf.bound
  obtain ⟨C, hC⟩ := hg.bound
  exact ⟨hf.meas.mul hg.meas, fun x => mul_nonneg (hf.nonneg x) (hg.nonneg x),
    max B 0 * max C 0, fun x => mul_le_mul ((hB x).trans (le_max_left _ _))
      ((hC x).trans (le_max_left _ _)) (hg.nonneg x) (le_max_right _ _)⟩

private theorem PositiveBounded.pow {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : PositiveBounded f) (p : ℕ) : PositiveBounded (fun x => f x ^ p) := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨hf.meas.pow_const p, fun x => pow_nonneg (hf.nonneg x) p,
    C^p, fun x => pow_le_pow_left₀ (hf.nonneg x) (hC x) p⟩

private theorem PositiveBounded.const {Ω : Type*} [MeasurableSpace Ω] {C : ℝ}
    (hC : 0 ≤ C) : PositiveBounded (fun _ : Ω => C) := ⟨measurable_const, fun _ => hC, C, fun _ => le_rfl⟩

private theorem PositiveBounded.of_continuous {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
    {f : Ω → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) : PositiveBounded f := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable, h0, C, fun x => (Real.le_norm_self _).trans (hC x (mem_univ _))⟩

private theorem PositiveBounded.integrable_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : PositiveBounded f) (hg : Integrable g μ) :
    Integrable (fun x => f x * g x) μ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact hg.bdd_mul (c := C) hf.meas.aestronglyMeasurable (ae_of_all _ fun x => by
    exact (Real.norm_of_nonneg (hf.nonneg x)).trans_le (hC x))

private theorem PositiveBounded.integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : PositiveBounded f) : Integrable f μ := by
  simpa using hf.integrable_mul (integrable_const (1 : ℝ))

private theorem p4_ground_integral_le_of_level {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (f g : SectorConfig (M.q*l^3) → ℝ)
    (hf : PositiveBounded f) (hg : PositiveBounded g)
    (h : ∀ k, E.weight k ≠ 0 →
      (∫ q, f q * ‖E.cell.ψ k q‖^2 ∂fermionConfigMeasure (Λ.supercell l hl) _) ≤
        ∫ q, g q * ‖E.cell.ψ k q‖^2 ∂fermionConfigMeasure (Λ.supercell l hl) _) :
    (∫ q, f q ∂E.configurationLaw) ≤ ∫ q, g q ∂E.configurationLaw := by
  obtain ⟨B, hB⟩ := hf.bound
  obtain ⟨C, hC⟩ := hg.bound
  obtain ⟨hs, hsum⟩ := E.bounded_observable f hf.meas (fun q => ⟨hf.nonneg q, hB q⟩)
  obtain ⟨ht, htsum⟩ := E.bounded_observable g hg.meas (fun q => ⟨hg.nonneg q, hC q⟩)
  rw [← hsum, ← htsum]
  apply hs.tsum_le_tsum _ ht
  intro k
  by_cases hk : E.weight k = 0
  · simp [hk]
  · exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using h k hk) (E.weight_nonneg k)

private theorem evenMoment_level_fee (pwr : ℕ) {S : Lattice} {N : ℕ} (ψ : SpaceSpinL2 S N)
    (a B C K : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (m X D P : SectorConfig N → ℝ)
    (hm : PositiveBounded m) (hm1 : ∀ q, 1 ≤ m q)
    (hX : PositiveBounded X) (hD : PositiveBounded D) :
    let ν := fermionConfigMeasure S N;
    let Jc := fun q => m q^4 * X q^(2*pwr+3) + m q^2 * D q * X q^(2*pwr+1);
    let T : ℝ := 4*B+C+K+((pwr : ℝ)+3/2)^2;
    let Q := T/a;
    a * (∫ q, P q * ‖ψ q‖^2 ∂ν) ≤
      (1/2 : ℝ) * (∫ q, m q^2 * (((8*B) * X q^(2*pwr+3) + (2*((pwr : ℝ)+3/2)^2) * D q * X q^(2*pwr+1)) * ‖ψ q‖^2) ∂ν) +
      (∫ q, m q^2 * (((C+K) * m q^2 * X q^(2*pwr+3)) * ‖ψ q‖^2) ∂ν) →
    (∫ q, P q * ‖ψ q‖^2 ∂ν) ≤ ∫ q, (Q * Jc q) * ‖ψ q‖^2 ∂ν := by
  intro ν Jc T Q hi
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have haQ : a*Q = T := by dsimp [Q]; field_simp
  have hJc : PositiveBounded Jc := ((hm.pow 4).mul (hX.pow (2*pwr+3))).add (((hm.pow 2).mul hD).mul (hX.pow (2*pwr+1)))
  let G₁ := fun q => m q^2 * ((8*B) * X q^(2*pwr+3) + (2*((pwr : ℝ)+3/2)^2) * D q * X q^(2*pwr+1))
  let G₂ := fun q => m q^2 * ((C+K) * m q^2 * X q^(2*pwr+3))
  have hG₁ : PositiveBounded G₁ := (hm.pow 2).mul
    (((PositiveBounded.const (show 0 ≤ 8*B by positivity)).mul (hX.pow (2*pwr+3))).add
    (((PositiveBounded.const (by positivity : (0:ℝ) ≤ 2*((pwr : ℝ)+3/2)^2)).mul hD).mul (hX.pow (2*pwr+1))))
  have hG₂ : PositiveBounded G₂ := (hm.pow 2).mul
    (((PositiveBounded.const (add_nonneg hC hK)).mul (hm.pow 2)).mul (hX.pow (2*pwr+3)))
  have hs₁ : Integrable (fun q => G₁ q * ‖ψ q‖^2) ν := hG₁.integrable_mul (integrable_norm_sq ψ)
  have hs₂ : Integrable (fun q => G₂ q * ‖ψ q‖^2) ν := hG₂.integrable_mul (integrable_norm_sq ψ)
  have he1 (q) : m q^2 * (((8*B) * X q^(2*pwr+3) + (2*((pwr : ℝ)+3/2)^2) * D q * X q^(2*pwr+1)) * ‖ψ q‖^2) =
      G₁ q * ‖ψ q‖^2 := (mul_assoc ..).symm
  have he2 (q) : m q^2 * (((C+K) * m q^2 * X q^(2*pwr+3)) * ‖ψ q‖^2) =
      G₂ q * ‖ψ q‖^2 := (mul_assoc ..).symm
  simp_rw [he1, he2] at hi
  let V := (fun q => (1/2 : ℝ)*(G₁ q * ‖ψ q‖^2)) + (fun q => G₂ q * ‖ψ q‖^2)
  have heV : (∫ q, V q ∂ν) =
      (1/2 : ℝ) * (∫ q, G₁ q * ‖ψ q‖^2 ∂ν) + ∫ q, G₂ q * ‖ψ q‖^2 ∂ν := by
    calc
      _ = (∫ q, (1/2 : ℝ)*(G₁ q * ‖ψ q‖^2) ∂ν) + ∫ q, G₂ q * ‖ψ q‖^2 ∂ν :=
        integral_add (hs₁.const_mul (1/2)) hs₂
      _ = _ := by rw [integral_const_mul]
  rw [← heV] at hi
  have hcmp (q) : (1/2 : ℝ)*G₁ q + G₂ q ≤ T * Jc q := by
    have hm24 : m q^2 ≤ m q^4 := pow_le_pow_right₀ (hm1 q) (by decide)
    have hcut_term := mul_le_mul_of_nonneg_right hm24 (show 0 ≤ (4*B)*X q^(2*pwr+3) by
      exact mul_nonneg (by positivity) (pow_nonneg (hX.nonneg q) _))
    have hJ₁ : 0 ≤ m q^4 * X q^(2*pwr+3) := mul_nonneg (hm.pow 4 |>.nonneg q) (hX.pow (2*pwr+3) |>.nonneg q)
    have hJ₂ : 0 ≤ m q^2 * D q * X q^(2*pwr+1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (hD.nonneg q)) ((hX.pow (2*pwr+1)).nonneg q)
    have hC₁ : 4*B+C+K ≤ T := by dsimp [T]; linarith [sq_nonneg ((pwr : ℝ)+3/2)]
    have hC₂ : (((pwr : ℝ)+3/2)^2 : ℝ) ≤ T := by dsimp [T]; linarith
    have hbound₁ := mul_le_mul_of_nonneg_right hC₁ hJ₁
    have hbound₂ := mul_le_mul_of_nonneg_right hC₂ hJ₂
    dsimp only [G₁, G₂, Jc]
    nlinarith only [hcut_term, hbound₁, hbound₂]
  have hsQ : Integrable (fun q => (T * Jc q) * ‖ψ q‖^2) ν :=
    ((PositiveBounded.const hT).mul hJc).integrable_mul (integrable_norm_sq ψ)
  have hgoal := hi.trans (integral_mono ((hs₁.const_mul (1/2)).add hs₂) hsQ (fun q => by
    change (1/2 : ℝ)*(G₁ q * ‖ψ q‖^2) + G₂ q * ‖ψ q‖^2 ≤ _
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hcmp q) (sq_nonneg _)))
  have heQ : (∫ q, (T * Jc q) * ‖ψ q‖^2 ∂ν) =
      a * ∫ q, (Q * Jc q) * ‖ψ q‖^2 ∂ν := by
    rw [← haQ]
    simp only [mul_assoc, integral_const_mul]
  rw [heQ] at hgoal
  exact le_of_mul_le_mul_left hgoal ha

/-- Pointwise in the physical observation centre, the occupation-weighted
even power on the whole ground mixture is bounded by an arbitrarily
small multiple of itself and a uniform additive constant. The pure power is finite on each fixed cell by continuity, not assumed uniform. -/
theorem oneHole_even_ground_component_young (pwr : ℕ) {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ b : ℝ} (hη : GreenSmear b η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hbδ : 2 * b ≤ δ) (t : ℝ) (ht : 0 < t) :
    ∃ R ≥ t, ∀ B ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
      ∃ H ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (z : Phys)
        (χ : P4PatchCutoff (Λ.supercell l hl) z t R B) (d : Fin 3),
        let F := fun q : SectorConfig (M.q*l^3) =>
          p4ElectronicComponent (Λ.supercell l hl) E.cell.green η z d (fun i => (q i).1);
        let A := fun q : SectorConfig (M.q*l^3) => ∑ i, χ.cutoff (q i).1 ^ 2;
        (∫ q, A q * (1 + A q) * F q ^ (2*pwr+4) ∂E.configurationLaw) ≤
          ε * (∫ q, F q ^ (2*pwr+4) ∂E.configurationLaw) + H := by
  obtain ⟨a, ha, R, hR, L, K, hK, C, hC, hrow⟩ :=
    evenMoment_occupied_electron_component_ims pwr M η hη t ht
  refine ⟨R, hR, ?_⟩
  intro B hB ε hε
  let T : ℝ := 4*B + C + K + ((pwr : ℝ)+3/2)^2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let Q := T/a
  have hQ : 0 ≤ Q := div_nonneg hT ha.le
  obtain ⟨J, hJ, hYoung⟩ := oneHole_even_moment_young (2*pwr) Q ε hQ hε
  obtain ⟨W, hW, hcounts⟩ := oneHole_ground_count_power_payments M R (4*(2*pwr+4)) 0 (Nat.zero_le _)
  choose Wd hWd Ld hderiv using fun d =>
    oneHole_ground_derivative_power_payment M η (4*pwr+7) hη hδ hsep hbδ d
  obtain ⟨Lfit, hfit⟩ := chartFits_supercell Λ t
  let V : ℝ := ∑ d : Fin 3, Wd d
  have hV : 0 ≤ V := Finset.sum_nonneg fun d _ => hWd d
  let Lall := max L (max Lfit (Finset.univ.sup Ld))
  refine ⟨J*(W+V), by positivity, Lall, ?_⟩
  intro l hl hL E z χ d F A
  let S := Λ.supercell l hl
  let U := radialCoreBall S z R
  let μ := E.configurationLaw
  let hY := p4_electronic_component_smooth S E.cell.green_eq η z d (M.q*l^3)
  let Y := p4ElectronicComponent S E.cell.green η z d (N := M.q*l^3)
  let D := p4ElectronicDerivativeWeight S E.cell.green_eq η z d (N := M.q*l^3)
  let m := fun q : SectorConfig (M.q*l^3) => 1 + taggedCount U q
  let X := fun q => |F q|
  let P := fun q => A q * (1+A q) * F q^(2*pwr+4)
  let Jc := fun q => m q^4 * X q^(2*pwr+3) + m q^2 * D q * X q^(2*pwr+1)
  have hLd : Ld d ≤ l :=
    (Finset.le_sup (f := Ld) (Finset.mem_univ d)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hLfit : Lfit ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLrow : L ≤ l := (le_max_left _ _).trans hL
  have hχc : Continuous χ.cutoff :=
    (greenProjection_openQuotient S).isQuotientMap.continuous_iff.mpr χ.smooth.continuous
  have hAc : Continuous A := continuous_finsetSum _ fun i _ =>
    (hχc.comp (continuous_fst.comp (continuous_apply i))).pow 2
  have hFc : Continuous F := (rep S Y hY).continuous
  have hDc : Continuous D := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ((first hY).d i j).continuous.pow 2
  have hA : PositiveBounded A := .of_continuous hAc fun q => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hX : PositiveBounded X := .of_continuous hFc.abs fun _ => abs_nonneg _
  have hD : PositiveBounded D := .of_continuous hDc fun q => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hm : PositiveBounded m :=
    ⟨(measurable_taggedCount (measurableSet_radialCoreBall S z R)).const_add 1,
      fun q => add_nonneg zero_le_one (LocalBudget.taggedCount_nonneg U q),
      1+((M.q*l^3 : ℕ) : ℝ), fun q => add_le_add le_rfl (LocalBudget.taggedCount_le_card U q)⟩
  have hm1 (q) : 1 ≤ m q := by
    change 1 ≤ 1 + taggedCount U q
    linarith [LocalBudget.taggedCount_nonneg U q]
  have hx (q) : X q ^ (2*pwr+4) = F q ^ (2*pwr+4) := by
    dsimp only [X]
    have hEven : Even (2*pwr+4) := ⟨pwr+2, by omega⟩
    rw [← abs_pow, abs_of_nonneg (hEven.pow_nonneg _)]
  have hP : PositiveBounded P := by
    have hp := ((hA.mul ((PositiveBounded.const zero_le_one).add hA)).mul (hX.pow (2*pwr+4)))
    simpa only [P, hx] using hp
  have hJc : PositiveBounded Jc := ((hm.pow 4).mul (hX.pow (2*pwr+3))).add (((hm.pow 2).mul hD).mul (hX.pow (2*pwr+1)))
  have hmix : (∫ q, P q ∂μ) ≤ Q * ∫ q, Jc q ∂μ := by
    rw [← integral_const_mul]
    refine p4_ground_integral_le_of_level E P (fun q => Q * Jc q) hP
      ((PositiveBounded.const hQ).mul hJc) fun k hk => ?_
    let u := EuclideanSpace.basisFun (Fin 3) ℝ d
    have hu : ‖u‖ ≤ 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one d |>.le
    obtain ⟨r, hr, O, hopen, hshell, hzero⟩ := χ.shell
    have hi := hrow l hl hLrow E k hk z u hu χ.cutoff Y χ.smooth hY
      (fun q τ => p4_electronic_component_perm S E.cell.green_eq η z d q τ)
      (fun q => EuclideanSpace.inner_basisFun_real (Fin 3) _ d) (hfit l hl hLfit) r hr χ.support
      ⟨O, hopen, hshell, hzero⟩ B hB χ.square_le χ.gradient_le
    exact evenMoment_level_fee pwr (E.cell.ψ k) a B C K ha hB hC hK m X D P hm hm1 hX hD hi
  obtain ⟨hi, hzero, hcount⟩ := hcounts E z
  obtain ⟨hiD, hDle⟩ := hderiv d l hl hLd E z
  have hindex : 4*pwr+7+1 = 2*(2*pwr+4) := by omega
  simp only [hindex] at hiD hDle
  have hDV := hDle.trans (Finset.single_le_sum (f := Wd) (fun d _ => hWd d) (Finset.mem_univ d))
  have hcount' : (∫ q, m q^(4*(2*pwr+4)) ∂μ) ≤ W :=
    (le_add_of_nonneg_right (by simp)).trans hcount
  have hXi := (hX.pow (2*pwr+4)).integrable μ
  have hcost := hJc.integrable μ
  let fee := fun q => m q^(4*(2*pwr+4)) + D q^(2*(2*pwr+4))
  have hf : Integrable fee μ := hi.add hiD
  have H := integral_mono (hcost.const_mul Q) ((hXi.const_mul ε).add (hf.const_mul J))
    (fun q => hYoung (m q) (D q) (X q) (hm1 q) (hD.nonneg q) (hX.nonneg q))
  change (∫ q, Q * Jc q ∂μ) ≤ (∫ q, ε * X q^(2*pwr+4) + J * fee q ∂μ) at H
  rw [integral_const_mul, integral_add (hXi.const_mul ε) (hf.const_mul J),
    integral_const_mul, integral_const_mul, show (∫ q, fee q ∂μ) = _ from integral_add hi hiD] at H
  simpa only [hx] using hmix.trans (H.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hcount' hDV) hJ)))

end ThermalCrystals.Ground

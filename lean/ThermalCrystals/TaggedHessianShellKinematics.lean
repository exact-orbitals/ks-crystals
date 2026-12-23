module

public import ThermalCrystals.TaggedHessianShellTransfer
public import ThermalCrystals.CountWindowMoments
public import ThermalCrystals.TaggedHessianSymmetry
public import ThermalCrystals.ForceBalanceGradientPair
public import ThermalCrystals.OneElectronCutoff

/-! # Localized second derivatives and the shells of the count

The localized tagged Hessian of an antisymmetric function is bounded by the tagged Hessians of its
localized restrictions to the shells of the count plus terms in which the cutoff is
differentiated. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Interacting
namespace TaggedHessian
open SmoothMultiplier Spectator RadialCountCutoff

variable {N : ℕ}

/-! ### Exchange of electrons -/

theorem fermion_coeff_relabel (S : Lattice) {u : SpaceSpinL2 S N} (hu : u ∈ FermionSpace S N)
    (σ : Equiv.Perm (Fin N)) (s : SectorSpin N) (n : SectorFreq N) :
    permSign σ * sectorCoeff S u (sectorRelabel σ s) (sectorRelabel σ n) = sectorCoeff S u s n := by
  have h := sectorCoeff_perm S σ u s n
  rw [(mem_fermionSpace _).mp hu σ] at h
  rw [← h]
  simp only [sectorCoeff, inner_smul_right]

/-- A derivative in one electron of an antisymmetric function becomes the derivative in another
electron under a permutation, up to the sign. -/
theorem tag_jet_perm (S : Lattice) {u : SpaceSpinL2 S N} (hu : u ∈ FermionSpace S N)
    (D : Fin N → SpaceSpinL2 S N) (m : (Fin 3 → ℤ) → ℂ)
    (hD : ∀ i s n, sectorCoeff S (D i) s n = m (n i) * sectorCoeff S u s n)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    fermionPerm S σ (D i) = permSign σ • D (σ i) := by
  apply sector_ext_coeff S
  intro s' n'
  obtain ⟨s, rfl⟩ := (sectorRelabel (α := Fin 2) σ).surjective s'
  obtain ⟨n, rfl⟩ := (sectorRelabel (α := Fin 3 → ℤ) σ).surjective n'
  rw [sectorCoeff_perm, hD]
  have sm : sectorCoeff S (permSign σ • D (σ i)) (sectorRelabel σ s) (sectorRelabel σ n) =
      permSign σ * sectorCoeff S (D (σ i)) (sectorRelabel σ s) (sectorRelabel σ n) :=
    inner_smul_right _ _ _
  rw [sm, hD]
  have e : sectorRelabel σ n (σ i) = n i := by simp [sectorRelabel]
  rw [e, ← fermion_coeff_relabel S hu σ s n]
  ring

/-- The localized integral of a derivative in one electron of an antisymmetric function is the
same for every electron. -/
theorem tag_window_perm (S : Lattice) {u : SpaceSpinL2 S N} (hu : u ∈ FermionSpace S N)
    (D : Fin N → SpaceSpinL2 S N) (m : (Fin 3 → ℤ) → ℂ)
    (hD : ∀ i s n, sectorCoeff S (D i) s n = m (n i) * sectorCoeff S u s n)
    (F : Cell → ℝ) (i k : Fin N) :
    (∫ q, F (q i).1 * ‖D i q‖^2 ∂fermionConfigMeasure S N) =
      ∫ q, F (q k).1 * ‖D k q‖^2 ∂fermionConfigMeasure S N := by
  let σ := Equiv.swap i k
  have pres := measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    σ.symm (MeasurableEquiv.refl (Cell × Fin 2)) (fun _ => MeasurePreserving.id _)
  have hσ : ∀ q : SectorConfig N, MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl (Cell × Fin 2)) q = q ∘ σ := by
    intro q; rfl
  have ae : ∀ᵐ q ∂fermionConfigMeasure S N, D k (q ∘ σ) = permSign σ * D i q := by
    have h := fermionPerm_apply_ae σ (D k)
    rw [tag_jet_perm S hu D m hD σ k] at h
    filter_upwards [h, Lp.coeFn_smul (permSign σ) (D (σ k))] with q h₁ h₂
    rw [← h₁, h₂]
    simp [σ]
  have norm_sign : ‖permSign σ‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSign, h]
  calc (∫ q, F (q i).1 * ‖D i q‖^2 ∂fermionConfigMeasure S N)
      = ∫ q, F ((q ∘ σ) k).1 * ‖D k (q ∘ σ)‖^2 ∂fermionConfigMeasure S N := by
        apply integral_congr_ae
        filter_upwards [ae] with q hq
        rw [hq, norm_mul, norm_sign, one_mul]
        simp [σ]
    _ = _ := by
        have := pres.integral_comp' (g := fun q : SectorConfig N => F (q k).1 * ‖D k q‖^2)
        simpa only [hσ] using this

/-! ### A shell of the count times a cutoff of one electron -/

section Gate
variable {S : Lattice}

/-- The shell `G_j` of the smoothed count times the cutoff `θ` of one electron. -/
def shellCut (χ θ : WeightedDerivatives.Profile S) (j : ℕ) (i0 : Fin N) : Rep N :=
  mapRep (shellCutoff j) (shellCutoff_smooth j).continuous (profileCount χ.val) * ForceBalance.tagCut i0 θ.val

/-- The derivatives of `shellCut`. -/
def shellCutJet (χ θ : WeightedDerivatives.Profile S) (j : ℕ) (i0 : Fin N) :
    Derivatives S (shellCut (N := N) χ θ j i0) :=
  productJet (scalarJet (profileCountJet χ) (shellCutoff_smooth j)) (ForceBalance.tagCutJet i0 θ)

/-- Where the cutoff `θ` does not vanish, the function of the count is constant in the position of
the electron, so only `θ` is differentiated. -/
theorem shellCut_plateau (χ θ : WeightedDerivatives.Profile S) (j : ℕ) (i0 : Fin N) (a : Fin 3)
    (plateau : ∀ y, (χ.d a y = 0 ∧ χ.dd a y = 0) ∨ (θ.val y = 0 ∧ θ.d a y = 0))
    (q : SectorConfig N) :
    let J := shellCutJet χ θ j i0
    let g := shellCutoff j (∑ k, χ.val (q k).1)
    J.d i0 a q = g * θ.d a (q i0).1 ∧ J.dd i0 a q = g * θ.dd a (q i0).1 := by
  intro J g
  have first : (profileCountJet (N := N) χ).d i0 a q = χ.d a (q i0).1 := rfl
  have second : (profileCountJet (N := N) χ).dd i0 a q = χ.dd a (q i0).1 := rfl
  obtain hh | hh := plateau (q i0).1 <;>
    simp [J, g, shellCutJet, productJet, scalarJet, first, second, ForceBalance.tagCutJet,
      ForceBalance.tagCut, mapRep, profileCount_value, hh.1, hh.2]

theorem shellCut_value (χ θ : WeightedDerivatives.Profile S) (j : ℕ) (i0 : Fin N) (q : SectorConfig N) :
    shellCut χ θ j i0 q = shellCutoff j (∑ k, χ.val (q k).1) * θ.val (q i0).1 := by
  simp [shellCut, ForceBalance.tagCut, mapRep, profileCount_value]

/-- Restricting to a shell and then multiplying by the cutoff is multiplication by `shellCut`. -/
theorem shellCut_mult (χ θ : WeightedDerivatives.Profile S) (j : ℕ) (i0 : Fin N) (u : FermionSpace S N) :
    mult S (ForceBalance.tagCut i0 θ.val) (countShell S N χ.val j u).val =
      mult S (shellCut χ θ j i0) u.val := by
  apply Lp.ext
  have hs := countMultiplier_ae S χ.val
    ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩ u
  filter_upwards [mult_ae S (ForceBalance.tagCut i0 θ.val) (countShell S N χ.val j u).val,
    mult_ae S (shellCut χ θ j i0) u.val, hs] with q h₁ h₂ h₃
  change (countShell S N χ.val j u).val q = ((shellCutoff j (∑ i, χ.val (q i).1) : ℝ) : ℂ) * u.val q at h₃
  rw [h₁, h₂, h₃, shellCut_value]
  simp only [ForceBalance.tagCut, ContinuousMap.coe_mk]
  push_cast; ring

/-- The second derivative in one electron of the localized restriction to a shell. -/
theorem shellCut_second (χ θ : WeightedDerivatives.Profile S) (j : ℕ) (i0 : Fin N) (a : Fin 3)
    (plateau : ∀ y, (χ.d a y = 0 ∧ χ.dd a y = 0) ∨ (θ.val y = 0 ∧ θ.d a y = 0))
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    ∀ᵐ q ∂fermionConfigMeasure S N,
      WeightedDerivatives.second S (mult S (shellCut χ θ j i0) u) i0 a q =
        (shellCutoff j (∑ k, χ.val (q k).1) : ℂ) *
        ((θ.dd a (q i0).1 : ℂ) * u q + 2 * (θ.d a (q i0).1 : ℂ) * WeightedDerivatives.first S u i0 a q +
          (θ.val (q i0).1 : ℂ) * WeightedDerivatives.second S u i0 a q) := by
  let G := shellCutJet χ θ j i0
  let f := WeightedDerivatives.first S u i0 a
  let g := WeightedDerivatives.second S u i0 a
  let x := mult S (G.dd i0 a) u
  let y := mult S (G.d i0 a) f
  let z := mult S (shellCut χ θ j i0) g
  rw [(directional_product S G u hu i0 a).2]
  filter_upwards [Lp.coeFn_add (x + (2:ℂ) • y) z, Lp.coeFn_add x ((2:ℂ) • y), Lp.coeFn_smul (2:ℂ) y,
    mult_ae S (G.dd i0 a) u, mult_ae S (G.d i0 a) f, mult_ae S (shellCut χ θ j i0) g] with
    q hz hy hs hx hd hv
  change (x + (2:ℂ) • y + z) q = _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz hy hs
  rw [hz, hy, hs, show x q = _ from hx, show y q = _ from hd, show z q = _ from hv]
  obtain ⟨h₁, h₂⟩ := shellCut_plateau χ θ j i0 a plateau q
  rw [show G.d i0 a q = _ from h₁, show G.dd i0 a q = _ from h₂, shellCut_value]
  simp only [Complex.ofReal_mul, f, g]
  ring

/-! ### The shells of the count -/

theorem shellCutoff_nonneg (j : ℕ) (m : ℝ) : 0 ≤ shellCutoff j m := (shellProfile_range _).1

/-- The squares of the shells sum to at most five. -/
theorem shell_overlap {m : ℝ} (hm : 0 ≤ m) (F : Finset ℕ) : ∑ j ∈ F, shellCutoff j m ^ 2 ≤ 5 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (padded_sum_le hm F)
  by_cases h : padded j m
  · simp only [h, ite_true]
    exact pow_le_one₀ (shellCutoff_nonneg j m) (shellProfile_range _).2
  · simp only [h, ite_false, shellCutoff_off h]; norm_num

/-- Every count lies in a shell with value one. -/
theorem shell_cover {m : ℝ} (hm : 0 ≤ m) {K : ℕ} (hK : m ≤ K) :
    ∃ j ∈ Finset.range (2*K+2), shellCutoff j m = 1 := by
  obtain ⟨j, hj⟩ := shellCutoff_covers hm
  refine ⟨j, Finset.mem_range.mpr ?_, hj⟩
  have pad : padded j m := by
    by_contra h
    rw [shellCutoff_off h] at hj
    norm_num at hj
  have h2 : (2:ℝ)^j ≤ 2*K+2 := by linarith [pad.1]
  have h3 : 2^j ≤ 2*K+2 := by exact_mod_cast h2
  exact lt_of_lt_of_le j.lt_two_pow_self h3

end Gate

section Tag
variable {S : Lattice}

theorem mass_window_perm (u : SpaceSpinL2 S N) (alt : u ∈ FermionSpace S N)
    (F : Cell → ℝ) (i k : Fin N) :
    (∫ q, F (q i).1 * ‖u q‖^2 ∂fermionConfigMeasure S N) =
      ∫ q, F (q k).1 * ‖u q‖^2 ∂fermionConfigMeasure S N :=
  tag_window_perm S alt (fun _ => u) (fun _ => 1) (fun _ _ _ => (one_mul _).symm) F i k

theorem sum_window_perm {f : Fin N → ℝ} (h : ∀ i k, f i = f k) (k : Fin N) :
    ∑ i, f i = N * f k := by
  rw [Finset.sum_congr rfl fun i _ => h i k]; simp

end Tag

/-! ### Weighted kinetic energy and moments of the count -/

section Costs
variable {S : Lattice}

theorem pair_self (w : C(SectorConfig N, ℝ)) (v : SpaceSpinL2 S N) :
    WeightedDerivatives.pair S w v v = ∫ q, w q * ‖v q‖^2 ∂fermionConfigMeasure S N := by
  let μ := fermionConfigMeasure S N
  let wc : C(SectorConfig N, ℂ) := ⟨fun q => (w q : ℂ), Complex.continuous_ofReal.comp w.continuous⟩
  let W := ContinuousMap.toLp (E := ℂ) ∞ μ ℂ wc
  let M := (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 W
  change (inner ℂ v (M v)).re = _
  rw [L2.inner_def]
  calc
    _ = ∫ q, (inner ℂ (v q) (M v q)).re ∂μ := (integral_re (L2.integrable_inner (𝕜 := ℂ) v (M v))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) W v,
        ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ wc] with q hm hw
      change (M v) q = W q * v q at hm
      rw [RCLike.inner_apply', hm, hw]
      change ((starRingEnd ℂ) (v q) * ((w q : ℂ) * v q)).re = _
      rw [mul_left_comm, Complex.conj_mul']
      norm_cast

theorem weight_lower (η χ : C(Cell, ℝ)) (hη : ∀ x, 0 ≤ η x) (hχ : ∀ x, 0 ≤ χ x) (k : ℕ) (i : Fin N)
    (q : SectorConfig N) : η (q i).1 ≤ WeightedDerivatives.weight η χ k i q := by
  have e : WeightedDerivatives.weight η χ k i q = η (q i).1 * (1 + ∑ m, χ (q m).1)^(k+2) := by
    simp only [WeightedDerivatives.weight, WeightedDerivatives.countBase, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.sum_apply]
    rfl
  rw [e]
  have : 1 ≤ (1 + ∑ m, χ (q m).1)^(k+2) :=
    one_le_pow₀ (by linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => hχ (q m).1])
  nlinarith [hη (q i).1]

end Costs

/-! ### The smooth indicator function of a ball -/

section Geometry

theorem axisDeriv_of_eventuallyConst {g : Phys → ℝ} {p : Phys} {c : ℝ}
    (h : g =ᶠ[nhds p] fun _ => c) (j : Fin 3) : axisDeriv g j p = 0 := by
  unfold axisDeriv; rw [h.fderiv_eq]; simp

theorem ballCount_flat (y : Phys) {a : ℝ} (ha : 0 < a) {p : Phys} (hp : p ∈ ball y a) (j : Fin 3) :
    axisDeriv (ballCount y a) j p = 0 ∧ axisDeriv (axisDeriv (ballCount y a) j) j p = 0 := by
  have ev (x : Phys) (hx : x ∈ ball y a) : ballCount y a =ᶠ[nhds x] fun _ => 1 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun w hw =>
      ballCount_plateau y ha (ball_subset_closedBall hw)
  refine ⟨axisDeriv_of_eventuallyConst (ev p hp) j, axisDeriv_of_eventuallyConst (c := 0) ?_ j⟩
  exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) fun x hx => axisDeriv_of_eventuallyConst (ev x hx) j

theorem ballCount_pos_mass {b : ℝ} (hb : 0 < b) : 0 < ∫ x, ballCount (0:Phys) b x := by
  have cs : HasCompactSupport (ballCount (0:Phys) b) :=
    (isCompact_closedBall (0:Phys) (2*b)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support 0 hb)
  refine (ballCount_smooth 0 b).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero cs
    (fun x => (ballCount_range _ _ x).1) (x := 0) ?_
  rw [ballCount_plateau 0 hb (mem_closedBall_self hb.le)]; norm_num

end Geometry

theorem weightedKinetic_nonneg {S : Lattice} (u : SpaceSpinL2 S N) (η χ : C(Cell, ℝ))
    (hη : ∀ x, 0 ≤ η x) (hχ : ∀ x, 0 ≤ χ x) (k : ℕ) : 0 ≤ WeightedDerivatives.weightedKinetic S η χ k u :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => by
    rw [pair_self]
    exact integral_nonneg fun q =>
      mul_nonneg ((hη _).trans (weight_lower η χ hη hχ k i q)) (sq_nonneg _)

theorem moment_nonneg {S : Lattice} (U : Set Cell) (m : ℕ) (u : SpaceSpinL2 S N) :
    0 ≤ WeightedDerivatives.moment S U m u := by
  unfold WeightedDerivatives.moment
  refine integral_nonneg fun q => mul_nonneg (pow_nonneg ?_ _) (sq_nonneg _)
  linarith [electronCount_nonneg U q]

end TaggedHessian

end ThermalCrystals.Interacting

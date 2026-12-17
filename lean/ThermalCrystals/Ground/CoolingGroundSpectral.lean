import ThermalCrystals.Ground.CoolingSpectralLimit
import ThermalCrystals.FixedPotentialEigenbasis
import ThermalCrystals.PhysicalResponseSources.P2DerivativeCalculus

/-!
# Fixed-target cooling: the limit occupation obeys the ground-state spectral rule

* `spectralFunction_norm_le`, `spectralFunction_eq_of_resolvent_eq`: continuous functions of a
  shifted fibre resolvent are bounded by the function and do not depend on the eigenbasis.
* `cooling_ground_spectral`: from the β-uniform cooling bound, the limit field of
  `cooling_ground_limit` has summable diagonal and integrable trace on almost every fibre, and
  its operator `Γ κ` (`fourierFieldOperator`) fills every eigenvector of the limit fibre
  Hamiltonian `h_w(κ)` with negative energy (`Γ κ u = 2 u`) and empties every eigenvector with
  positive energy (`Γ κ u = 0`), for every complete eigenbasis of `h_w(κ)`.

The cutoffs are tents in the shifted inverse energy with rational centre and width, so one null
set serves all of them; their κ-continuity comes from the joint resolvent continuity
`ContinuumTarget.joint_fibre_resolvent`, whose single shift also gives the cooling convergence.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground

open Passage Passage.ResolventCalculus Uniqueness

local instance coolGroundOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance coolGroundOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

local notation "H" => Lp ℂ 2 μcell
local notation "Op" => H →L[ℂ] H
local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

/-- A continuous function of the shifted fibre resolvent is bounded by the function on
`[0, 1]`. -/
theorem spectralFunction_norm_le {L : Lattice} {v : Cell → ℝ} {κ : K} (E : Eigenbasis L v κ)
    {S : ℝ} (hg : ∀ i, 1 ≤ E.ε i + S) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {M : ℝ}
    (hM : 0 ≤ M) (hfM : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    ‖spectralFunction E S hg f hf‖ ≤ M := by
  have hm (i : ℕ) : |f (E.ε i + S)⁻¹| ≤ M :=
    hfM _ ⟨inv_nonneg.mpr (by linarith [hg i]), inv_le_one_of_one_le₀ (hg i)⟩
  have he : spectralFunction E S hg f hf =
      basisMultiplier (hilbertBasis E) (fun i => f (E.ε i + S)⁻¹) hM hm := by
    ext x : 1
    apply (hilbertBasis E).repr.injective
    apply lp.ext
    funext i
    simp only [spectralFunction, basisMultiplier_coeff]
  rw [he]
  exact basisMultiplier_norm_le _ _ _ _

/-- Continuous functions of equal shifted resolvents are equal, whatever the eigenbases. -/
theorem spectralFunction_eq_of_resolvent_eq {L : Lattice} {v w : Cell → ℝ} {κ τ : K}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w τ) {S : ℝ}
    (hgE : ∀ i, 1 ≤ E.ε i + S) (hgF : ∀ i, 1 ≤ F.ε i + S)
    (h : spectralResolvent E S hgE = spectralResolvent F S hgF)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    spectralFunction E S hgE f hf = spectralFunction F S hgF f hf := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hmod⟩ := spectralFunction_modulus f hf S ε hε
  have := hmod E F hgE hgF (by rw [h, sub_self, norm_zero]; exact hη)
  linarith

/-- A tent of height one at `t₀` and half-width `r`, clamped to `[0, 1]`. -/
private def tent (t₀ r : ℝ) (t : ℝ) : ℝ := min 1 (max 0 (1 - |t - t₀| / r))

private theorem tent_continuous (t₀ r : ℝ) : Continuous (tent t₀ r) := by
  unfold tent
  fun_prop

private theorem tent_bound (t₀ r t : ℝ) : |tent t₀ r t| ≤ 1 := by
  unfold tent
  rw [abs_le]
  constructor
  · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (le_min zero_le_one (le_max_left _ _))
  · exact min_le_left _ _

private theorem tent_ne_zero {t₀ r t : ℝ} (hr : 0 < r) (h : tent t₀ r t ≠ 0) :
    |t - t₀| < r := by
  by_contra hc
  apply h
  have : 1 - |t - t₀| / r ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr, one_mul]
    exact not_lt.mp hc
  simp [tent, this]

private theorem tent_pos {t₀ r t : ℝ} (hr : 0 < r) (h : |t - t₀| < r) : 0 < tent t₀ r t := by
  unfold tent
  have : 0 < 1 - |t - t₀| / r := by
    rw [sub_pos, div_lt_one hr]; exact h
  exact lt_min one_pos (lt_max_of_lt_right this)

/-- Inverse-energy windows: a small window around `(e+S)⁻¹` only meets energies within half
the distance of `e` from zero. -/
private theorem inverse_window {e S : ℝ} (he : e ≠ 0) (hS : 1 ≤ e + S) :
    ∃ r > (0 : ℝ), ∀ t : ℝ, |(t + S)⁻¹ - (e + S)⁻¹| < r → |t - e| < |e| / 2 := by
  set a := e + S with ha
  have ha0 : 0 < a := by linarith
  have hae : 0 < |e| := abs_pos.mpr he
  refine ⟨min (1 / (2 * a)) (|e| / (4 * a ^ 2)), by positivity, fun t ht => ?_⟩
  set x := t + S with hx
  have h1 : |x⁻¹ - a⁻¹| < 1 / (2 * a) := ht.trans_le (min_le_left _ _)
  have h2 : |x⁻¹ - a⁻¹| < |e| / (4 * a ^ 2) := ht.trans_le (min_le_right _ _)
  have hxinv : 1 / (2 * a) < x⁻¹ := by
    have := (abs_lt.mp h1).1
    have hai : a⁻¹ = 2 * (1 / (2 * a)) := by field_simp
    linarith
  have hxpos : 0 < x := by
    by_contra hneg
    have : x⁻¹ ≤ 0 := inv_nonpos.mpr (not_lt.mp hneg)
    have : 0 < 1 / (2 * a) := by positivity
    linarith
  have hx2 : x < 2 * a := by
    rw [one_div, inv_lt_inv₀ (by positivity) hxpos] at hxinv
    exact hxinv
  have hdiff : |t - e| = x * a * |x⁻¹ - a⁻¹| := by
    have : x⁻¹ - a⁻¹ = (a - x) / (x * a) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hxpos ha0), mul_div_cancel₀ _ (by positivity),
      abs_sub_comm]
    congr 1
    rw [hx, ha]
    ring
  rw [hdiff]
  calc x * a * |x⁻¹ - a⁻¹| ≤ (2 * a) * a * |x⁻¹ - a⁻¹| := by gcongr
    _ < (2 * a) * a * (|e| / (4 * a ^ 2)) := by gcongr
    _ = |e| / 2 := by field_simp; ring

/-- The side condition of a rational tent cutoff (below zero for `k = true` with `q = 2`,
above zero for `k = false` with `q = 0`). -/
private def TentSide (S : ℝ) (p : ℚ × ℚ × ℚ) (k : Bool) : Prop :=
  0 < (p.2.1 : ℝ) ∧ 0 < (p.2.2 : ℝ) ∧
    if k then ∀ t : ℝ, tent p.1 p.2.1 (t + S)⁻¹ ≠ 0 → t ≤ -(p.2.2 : ℝ)
    else ∀ t : ℝ, tent p.1 p.2.1 (t + S)⁻¹ ≠ 0 → (p.2.2 : ℝ) ≤ t

/-- Every nonzero energy is seen by a rational tent on the correct side. -/
private theorem exists_tent {e S : ℝ} (he : e ≠ 0) (hS : 1 ≤ e + S) :
    ∃ p : ℚ × ℚ × ℚ, TentSide S p (decide (e < 0)) ∧ 0 < tent p.1 p.2.1 (e + S)⁻¹ := by
  obtain ⟨r₀, hr₀, hwin⟩ := inverse_window he hS
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < r₀ / 2)
  obtain ⟨t₀, ht₀l, ht₀r⟩ := exists_rat_btwn
    (by linarith : (e + S)⁻¹ - (ρ : ℝ) < (e + S)⁻¹ + ρ)
  have hae : 0 < |e| := abs_pos.mpr he
  obtain ⟨δ, hδ0, hδ⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < |e| / 2)
  have hclose : |(e + S)⁻¹ - (t₀ : ℝ)| < ρ := by
    rw [abs_lt]; constructor <;> linarith
  have hnear (t : ℝ) (ht : tent t₀ ρ (t + S)⁻¹ ≠ 0) : |t - e| < |e| / 2 := by
    have h1 := tent_ne_zero hρ0 ht
    apply hwin
    calc |(t + S)⁻¹ - (e + S)⁻¹| ≤ |(t + S)⁻¹ - t₀| + |(t₀ : ℝ) - (e + S)⁻¹| :=
          abs_sub_le _ _ _
      _ < ρ + ρ := by rw [abs_sub_comm (t₀ : ℝ)]; exact add_lt_add h1 hclose
      _ < r₀ := by linarith
  refine ⟨(t₀, ρ, δ), ⟨hρ0, hδ0, ?_⟩, tent_pos hρ0 hclose⟩
  rcases lt_or_gt_of_ne he with hneg | hpos
  · simp only [decide_eq_true hneg, if_true]
    intro t ht
    have := hnear t ht
    rw [abs_lt, abs_of_neg hneg] at this
    rw [abs_of_neg hneg] at hδ
    linarith [this.2]
  · simp only [show decide (e < 0) = false from decide_eq_false (not_lt.mpr hpos.le)]
    intro t ht
    have := hnear t ht
    rw [abs_lt, abs_of_pos hpos] at this
    rw [abs_of_pos hpos] at hδ
    linarith [this.1]

/-- Fixed-target cooling to a limit occupation operator obeying the ground-state spectral
rule. From the β-uniform cooling bound, along one cooling subsequence of exact thermal
representations of the fixed positive H² target: the weak L² limit potential `w` keeps the
cubic residual; the weak limit field `Γ` of the Fourier matrices of the thermal occupations is
cap-two on almost every fibre, has summable diagonal there and integrable trace at most the
filling, bounded kinetic energy, and reproduces every bounded density test up to the
compression error; and on almost every fibre its operator fills every eigenvector of the limit
fibre Hamiltonian with negative energy and empties every eigenvector with positive energy, for
every complete eigenbasis. -/
theorem cooling_ground_spectral (A : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g)
    (hg : MemLp g 2 μcell) (bound : FixedTargetCoolingBound A n g) :
    ∃ (β : ℕ → ℝ) (hβ : ∀ j, 0 < β j) (u : ℕ → Lp ℝ 2 μcell)
      (B : ∀ j, BlochFDRep A (β j) 0 (u j) n) (w : Cell → ℝ) (T : ℝ) (Γ : FourierField),
      Tendsto β atTop atTop ∧
      MemLp w 2 μcell ∧ MemLp (fun x => w x - g x / (4 * n x)) 3 μcell ∧
      (∀ f : Cell → ℝ, MemLp f 2 μcell →
        Tendsto (fun j => ∫ x, u j x * f x ∂μcell) atTop (𝓝 (∫ x, w x * f x ∂μcell))) ∧
      (∀ a b, MemLp (Γ a b) 2 zoneMeasure) ∧
      (∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
        Tendsto (fun j => ∫ κ, fourierEntry (thermalOccupation (B j) (hβ j) (Lp.memLp (u j)) κ)
          a b * ψ κ ∂zoneMeasure) atTop (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure))) ∧
      (∀ᵐ κ ∂zoneMeasure, ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn (fun a b => Γ a b κ) S c) ∧
      (∀ᵐ κ ∂zoneMeasure, Summable fun a => (Γ a a κ).re) ∧
      Integrable (fun κ => ∑' a, (Γ a a κ).re) zoneMeasure ∧
      ∫ κ, ∑' a, (Γ a a κ).re ∂zoneMeasure ≤ A.vol * ∫ x, n x ∂μcell ∧
      (∀ S : Finset Z, ∫ κ, ∑ a ∈ S, A.kin κ a * (Γ a a κ).re ∂zoneMeasure ≤ T) ∧
      (∀ (f : Lp ℂ ∞ μcell) (S : Finset Z) {k₀ : ℝ}, 0 < k₀ →
        (∀ κ ∈ BZ, ∀ a ∉ S, k₀ ≤ A.kin κ a) → ∀ {t : ℝ}, 0 < t →
        ‖(A.vol : ℂ) * (∫ x, f x * (n x : ℂ) ∂μcell) -
          ∫ κ, ∑ a ∈ S, ∑ b ∈ S, inner ℂ (fourierVector a)
            (DensityMatrix.multiplication f (fourierVector b)) * Γ b a κ ∂zoneMeasure‖ ≤
        ‖f‖ * (t * (A.vol * ∫ x, n x ∂μcell) + T / (k₀ * t))) ∧
      ∀ᵐ κ ∂zoneMeasure,
        ∀ (h1 : ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn (fun a b => Γ a b κ) S c)
          (h2 : Summable fun a => (Γ a a κ).re) (E : Eigenbasis A w κ) (i : ℕ),
          (E.ε i < 0 → fourierFieldOperator h1 h2 (hilbertBasis E i) =
            (2 : ℂ) • hilbertBasis E i) ∧
          (0 < E.ε i → fourierFieldOperator h1 h2 (hilbertBasis E i) = 0) := by
  classical
  obtain ⟨β, hβ, u, B, w, W, T, Γ, hcold, hW, hw, hwW, hwr, hweak, hΓ, weakΓ, hpsd, htr, hkin,
    hdens⟩ := cooling_ground_limit A hn hm floor lap hg bound
  set W' := max W 0 with hW'def
  have hW' : 0 ≤ W' := le_max_right _ _
  have hs (j : ℕ) : eLpNorm (u j : Cell → ℝ) 2 μcell ≤ ENNReal.ofReal W' :=
    (hW j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hwW' : eLpNorm w 2 μcell ≤ ENNReal.ofReal W' :=
    hwW.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨hsum, hint, hle⟩ := ae_summable_diag hΓ
    (hpsd.mono fun κ h a => fourierField_diag_nonneg h a) htr
  refine ⟨β, hβ, u, B, w, T, Γ, hcold, hw, hwr, hweak, hΓ, weakΓ, hpsd, hsum, hint, hle, hkin,
    hdens, ?_⟩
  -- one shift for the cooling convergence and for κ-continuity
  obtain ⟨S, -, shift⟩ := ContinuumTarget.joint_fibre_resolvent A hW'
  have hw2 : MemLp w (ENNReal.ofReal 2) μcell := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact hw
  let F : ∀ κ : K, Eigenbasis A w κ := fun κ =>
    (Passage.exists_eigenbasis_of_memLp A (p := 2) (by norm_num) hw2 κ).some
  have gF (κ : K) (hκ : κ ∈ BZ) : ∀ i, 1 ≤ (F κ).ε i + S := by
    obtain ⟨-, g, -⟩ := shift (fun _ => ⟨κ, hκ⟩) ⟨κ, hκ⟩ (fun _ => F κ) (F κ) (fun _ => hwW')
      hwW' (fun f _ => tendsto_const_nhds) tendsto_const_nhds
    exact g
  -- the rational tent cutoffs of the limit fibre Hamiltonians
  let cut (p : ℚ × ℚ × ℚ) (κ : K) : Op := if hκ : κ ∈ BZ then
    spectralFunction (F κ) S (gF κ hκ) (tent p.1 p.2.1) (tent_continuous _ _).continuousOn
    else 0
  have cut_norm (p : ℚ × ℚ × ℚ) (κ : K) : ‖cut p κ‖ ≤ 1 := by
    simp only [cut]
    split_ifs with hκ
    · exact spectralFunction_norm_le _ _ _ zero_le_one fun x _ => tent_bound _ _ _
    · simp
  have cut_meas (p : ℚ × ℚ × ℚ) : AEStronglyMeasurable (cut p) zoneMeasure := by
    have hon : ContinuousOn (cut p) BZ := by
      rw [continuousOn_iff_continuous_restrict]
      change Continuous fun k : BZ => cut p k.val
      have he : (fun k : BZ => cut p k.val) = fun k : BZ => spectralFunction (F k.val) S
          (gF k.val k.2) (tent p.1 p.2.1) (tent_continuous _ _).continuousOn := by
        funext k
        simp [cut, k.2]
      rw [he]
      apply continuous_iff_continuousAt.mpr
      intro k
      apply tendsto_nhds_iff_seq_tendsto.mpr
      intro ks hks
      obtain ⟨gE, gF', hR⟩ := shift ks k (fun j => F (ks j).val) (F k.val) (fun _ => hwW') hwW'
        (fun f _ => tendsto_const_nhds) hks
      rw [Metric.tendsto_nhds] at hR ⊢
      intro ε hε
      obtain ⟨η, hη, hmod⟩ := spectralFunction_modulus (tent p.1 p.2.1)
        (tent_continuous _ _).continuousOn S ε hε
      filter_upwards [hR η hη] with j hj
      rw [dist_eq_norm] at hj ⊢
      exact hmod _ _ _ _ hj
    exact hon.aestronglyMeasurable measurableSet_BZ
  -- the cooling convergence against the cutoffs
  let γ : ℕ → K → DensityMatrix := fun j => thermalOccupation (B j) (hβ j) (Lp.memLp (u j))
  have hmeas (j : ℕ) (a b : Z) :=
    thermalOccupation_entry_measurable (B j) (hβ j) (Lp.memLp (u j)) a b
  have conv (p : ℚ × ℚ × ℚ) (k : Bool) (hside : TentSide S p k) : ∀ᵐ κ ∂zoneMeasure,
      Tendsto (fun j => ((γ j κ).operator - (((if k then 2 else 0 : ℝ)) : ℂ) • (1 : Op)) *
        cut p κ) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_BZ] with κ hκ
    obtain ⟨gE, gF', hres⟩ := shift (fun _ => ⟨κ, hκ⟩) ⟨κ, hκ⟩ (fun j => (B j).E κ) (F κ) hs hwW'
      hweak tendsto_const_nhds
    have side : ((if k then 2 else 0 : ℝ) = 0 ∧
          ∀ t, tent p.1 p.2.1 (t + S)⁻¹ ≠ 0 → (p.2.2 : ℝ) ≤ t) ∨
        ((if k then 2 else 0 : ℝ) = 2 ∧
          ∀ t, tent p.1 p.2.1 (t + S)⁻¹ ≠ 0 → t ≤ -(p.2.2 : ℝ)) := by
      obtain ⟨-, -, h⟩ := hside
      cases k
      · exact Or.inl ⟨by simp, by simpa using h⟩
      · exact Or.inr ⟨by simp, by simpa using h⟩
    have h := FixedTargetCooling.cooling_halfline_cutoff (fun j => (B j).E κ) (F κ) hside.2.1
      gE (gF κ hκ) hres β hcold hβ
      (fun j => (ContinuumTarget.finite_fibre_kinetic (hβ j) (Lp.memLp (u j)) hκ ((B j).E κ)).choose)
      (tent p.1 p.2.1) (tent_continuous _ _).continuousOn _ side
    simp only [γ, thermalOccupation_of_mem _ _ _ hκ, cut, dif_pos hκ]
    exact h
  have hall : ∀ᵐ κ ∂zoneMeasure, ∀ (p : ℚ × ℚ × ℚ) (k : Bool), TentSide S p k →
      ∀ (h1 : ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn (fun a b => Γ a b κ) S c)
        (h2 : Summable fun a => (Γ a a κ).re),
        fourierFieldOperator h1 h2 * cut p κ = (((if k then 2 else 0 : ℝ)) : ℂ) • cut p κ := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro k
    by_cases hside : TentSide S p k
    · filter_upwards [fourierField_cutoff_operator γ hmeas hΓ weakΓ hpsd hsum (cut p)
        (cut_meas p) (cut_norm p) _ (conv p k hside)] with κ hκ _ h1 h2 using hκ h1 h2
    · exact .of_forall fun κ h => absurd h hside
  -- the eigenvector rule for every eigenbasis
  filter_upwards [hall, ae_restrict_mem measurableSet_BZ] with κ hκ hBZ h1 h2 E i
  obtain ⟨gE, gF', hR⟩ := shift (fun _ => ⟨κ, hBZ⟩) ⟨κ, hBZ⟩ (fun _ => E) (F κ) (fun _ => hwW')
    hwW' (fun f _ => tendsto_const_nhds) tendsto_const_nhds
  have hReq : spectralResolvent E S (gE 0) = spectralResolvent (F κ) S (gF κ hBZ) :=
    tendsto_nhds_unique tendsto_const_nhds hR
  have rule (he : E.ε i ≠ 0) : fourierFieldOperator h1 h2 (hilbertBasis E i) =
      (((if decide (E.ε i < 0) then 2 else 0 : ℝ)) : ℂ) • hilbertBasis E i := by
    obtain ⟨p, hside, hpos⟩ := exists_tent he (gE 0 i)
    have h := congrArg (fun X : Op => X (hilbertBasis E i)) (hκ p _ hside h1 h2)
    have hcut : cut p κ (hilbertBasis E i) =
        ((tent p.1 p.2.1 (E.ε i + S)⁻¹ : ℝ) : ℂ) • hilbertBasis E i := by
      simp only [cut, dif_pos hBZ]
      rw [← spectralFunction_eq_of_resolvent_eq E (F κ) (gE 0) (gF κ hBZ) hReq,
        spectralFunction_basis]
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, hcut,
      map_smul, smul_smul] at h
    have hc : ((tent p.1 p.2.1 (E.ε i + S)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [mul_comm, ← smul_smul] at h
    exact smul_right_injective _ hc h
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · have := rule hneg.ne
    simpa [hneg] using this
  · have := rule hpos.ne'
    simpa [not_lt.mpr hpos.le] using this

end ThermalCrystals.Ground

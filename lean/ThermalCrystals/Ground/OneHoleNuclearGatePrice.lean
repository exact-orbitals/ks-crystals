import ThermalCrystals.WeightedShellGateKinetic
import ThermalCrystals.Ground.AuxiliaryHoleRemovalStatements

/-! # The shell commutator on the full observation ball

Retain the sum of the squared profile derivatives until applying the
smooth count budget. Its factor of the smooth count and the selected
cutoff mass are both cancelled by the squared gate derivative. Only
the mass term uses the sharp count of the whole support window.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic
open private profile_sum_bound from ThermalCrystals.SharedCountPhysicalGate

private theorem gate_scalar {T n w s r B G D X Y : ℝ} {j : ℕ}
    (hT : 0 ≤ T) (ht : T ≤ n) (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hG : 0 ≤ G) (hD : 0 ≤ D) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hs : |s| ≤ if padded j n then G / 2^j else 0)
    (hr : |r| ≤ if padded j n then G / (2^j)^2 else 0) :
    T * ((1/2) * (3*w*(|r| * B^2 + |s| * B))^2 * X + 2*s^2*(D*n)*Y) ≤
      18*(G*B^2 + G*B)^2 * (w^2*X) + 32*G^2*D*Y := by
  by_cases hp : padded j n
  · rw [if_pos hp] at hs hr
    let t := (2:ℝ)^j
    have h1 : 1 ≤ t := one_le_pow₀ (by norm_num)
    have h0 : 0 < t := zero_lt_one.trans_le h1
    have hn : n ≤ 4*t := by linarith only [show 1+n ≤ 4*t from hp.2]
    change |s| ≤ G / t at hs
    have hn0 := hT.trans ht
    have hT' := ht.trans hn
    have hr' : |r| ≤ G / t :=
      hr.trans (div_le_div_of_nonneg_left hG h0 (by nlinarith only [h1]))
    have hs' : s^2 ≤ (G/t)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [mul_add]
    apply add_le_add
    · calc
        _ ≤ (4*t) * ((1/2) * (3*w*(G/t*B^2 + G/t*B))^2 * X) := by gcongr
        _ = 18*(G*B^2 + G*B)^2 * (w^2*X) / t := by field_simp; ring
        _ ≤ _ := div_le_self (by positivity) h1
    · calc
        _ ≤ (4*t) * (2*(G/t)^2*(D*(4*t))*Y) := by gcongr
        _ = _ := by field_simp; ring
  · rw [if_neg hp] at hs hr
    rw [abs_nonpos_iff.mp hs, abs_nonpos_iff.mp hr]
    simp only [abs_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity

private theorem gate_sharp_point {N : ℕ} (W : Set Cell) (q : SectorConfig N)
    (d dd : Fin N → Fin 3 → ℝ) {B D n : ℝ}
    (hd : ∀ i a, |d i a| ≤ B ∧ |dd i a| ≤ B)
    (out : ∀ i a, (q i).1 ∉ W → d i a = 0 ∧ dd i a = 0)
    (budget : (∑ p : Fin N × Fin 3, d p.1 p.2 ^ 2) ≤ D*n)
    (s r : ℝ) (u : ℂ) (v : Fin N → Fin 3 → ℂ) :
    ‖(-(1/2:ℂ)) * ∑ i, ∑ a, (((r*d i a*d i a + s*dd i a : ℝ) : ℂ)*u +
        2*((s*d i a : ℝ) : ℂ)*v i a)‖^2 ≤
      (1/2)*(3*WardPilot.patchN W q*(|r| * B^2 + |s| * B))^2 * ‖u‖^2 +
        2*s^2*(D*n)*(∑ i, ∑ a, W.indicator 1 (q i).1 * ‖v i a‖^2) := by
  let I := Finset.univ.filter fun p : Fin N × Fin 3 => (q p.1).1 ∈ W
  have h := count_gate_cost I (fun p => d p.1 p.2) (fun p => dd p.1 p.2) s r u
    (fun p => v p.1 p.2) (fun p hp => (out p.1 p.2 (by simpa [I] using hp)).1)
  dsimp only at h
  have hs : |∑ p : Fin N × Fin 3, (r*d p.1 p.2*d p.1 p.2 + s*dd p.1 p.2)| ≤
      3*WardPilot.patchN W q*(|r| * B^2 + |s| * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fintype.sum_prod_type, patchN_eq]
    refine le_trans (b := ∑ i, ∑ _a : Fin 3,
      W.indicator 1 (q i).1 * (|r| * B^2 + |s| * B)) ?_ (by rw [indicator_sum_three]; exact le_of_eq (by ring))
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
    by_cases hw : (q i).1 ∈ W
    · rw [Set.indicator_of_mem hw, Pi.one_apply, one_mul]
      have ⟨h1, h2⟩ := hd i a
      calc
        _ ≤ |r| * |d i a| ^ 2 + |s| * |dd i a| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_mul]
          ring
        _ ≤ _ := by gcongr
    · obtain ⟨h1, h2⟩ := out i a hw
      simp [h1, h2, hw]
  have ds : (∑ p ∈ I, d p.1 p.2 ^ 2) ≤ D*n :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun _ _ _ => sq_nonneg _)).trans budget
  have hv := indicator_sum_filter W q (fun p => ‖v p.1 p.2‖^2)
  change (∑ p ∈ I, ‖v p.1 p.2‖^2) = ∑ i, ∑ a, W.indicator 1 (q i).1 * ‖v i a‖^2 at hv
  rw [← hv]
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · apply congrArg (fun x : ℂ => ‖(-(1/2:ℂ)) * x‖ ^ 2)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring
  · have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hs2
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by norm_num)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ds (by positivity))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Pointwise price after summing the two spin channels and Fourier
probes by kinetic_modes. The kinetic density has no extra count weight.
The constants precede the lattice, the nucleus and the sector. -/
theorem oneHoleNuclear_original_gate_price {b : ℝ} (hb : 0 < b) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (S : Lattice) (y : Phys), 2*b < greenInjectivityRadius S →
      ∀ {r₀ : ℝ} (hr₀ : 0 < r₀), 2*r₀ ≤ b →
      ∀ {N : ℕ} (u : FermionSpace S N) (hu : sectorMemH2 S u.val),
        ∀ᵐ q ∂fermionConfigMeasure S N, ∀ j : ℕ,
          let χ := physicalCountProfile S y hb
          let W := countWindow S y b
          (∑ i, (s3aNuclearCutoff S hr₀ y (q i).1)^2) *
              ‖(shellGateKineticKet χ j u hu).val q‖^2 ≤
            A * ((WardPilot.patchN W q)^2 * ‖u.val q‖^2) +
            B * (∑ i, ∑ a, W.indicator 1 (q i).1 * ‖WardPilot.first S u.val i a q‖^2) := by
  obtain ⟨G, hG, der⟩ := shellGate_derivatives
  obtain ⟨L, hL, bd⟩ := ballCount_derivative_bound hb
  obtain ⟨D, hD, ball⟩ := ballCount_budget
  refine ⟨18*(G*L^2 + G*L)^2, 32*G^2*(D/b^2), by positivity, by positivity, ?_⟩
  intro S y fit r₀ hr₀ wide N u hu
  let χ := physicalCountProfile S y hb
  let W := countWindow S y b
  let Pr := windowProfiles S y hb hL (bd y) fit
  obtain ⟨_, lift, _, left, _⟩ := BlobBudget.windowGate_lift S y (by linarith : 0 ≤ 2*b) fit
  have dom (x : Cell) : (s3aNuclearCutoff S hr₀ y x)^2 ≤ χ.val x := by
    by_cases hx : x ∈ radialCoreBall S y (2*r₀)
    · have h : χ.val x = 1 := countProfile_plateau S y hb fit x
        (image_mono (closedBall_subset_closedBall (by linarith : 2*r₀ ≤ 2*(b/2))) hx)
      rw [h]
      exact (sq_le_one_iff₀ (s3aNuclearCutoff_nonneg S hr₀ y _)).mpr
        (s3aNuclearCutoff_le_one S hr₀ y _)
    · rw [s3aNuclearCutoff_eq_zero_of_notMem S hr₀ y hx, zero_pow (by decide : 2 ≠ 0)]
      exact (countProfile_le_window S y hb fit x).1.1
  apply ae_all_iff.mpr
  intro j
  filter_upwards [correction_ae S (scalarJet (profileCountJet (N := N) χ)
    (shellGate_smooth j)) u.val] with q eq
  dsimp only
  let n := ∑ i, χ.val (q i).1
  let s := deriv (shellGate j) n
  let r := deriv (deriv (shellGate j)) n
  have budget : (∑ p : Fin N × Fin 3, χ.d p.2 (q p.1).1 ^ 2) ≤ D/b^2*n := by
    have h := profile_sum_bound χ hb (B := D) (fun θ =>
      (chart_profile_gradient S (ballCount_smooth y b)
        ((isCompact_closedBall y (2*b)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support y hb))
        lift left (ballCount_support y hb) b D (fun x => (ballCount_range y b x).1)
        (ball y hb le_rfl) θ).2) q
    rw [profileCount_value] at h
    exact h
  have sharp := gate_sharp_point W q (fun i a => χ.d a (q i).1) (fun i a => χ.dd a (q i).1)
    (B := L) (fun i a => ⟨(Pr.bound a _).2.2.1, (Pr.bound a _).2.2.2⟩)
    (fun i a h => (Pr.outside _ h).2.2 a) budget s r (u.val q)
    (fun i a => WardPilot.first S u.val i a q)
  have id : (shellGateKineticKet χ j u hu).val q = (-(1/2:ℂ)) * ∑ i, ∑ a,
      (((r*χ.d a (q i).1*χ.d a (q i).1 + s*χ.dd a (q i).1 : ℝ) : ℂ)*u.val q +
        2*((s*χ.d a (q i).1 : ℝ) : ℂ)*WardPilot.first S u.val i a q) := by
    unfold shellGateKineticKet
    rw [gate_error_val, eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [gate_jet_dd, gate_jet_d]
  rw [id]
  have ht : 0 ≤ ∑ i, (s3aNuclearCutoff S hr₀ y (q i).1)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left sharp ht).trans ?_
  exact gate_scalar ht (Finset.sum_le_sum fun i _ => dom (q i).1) (patchN_nonneg W q)
    (zero_le_one.trans hL) hG (div_nonneg hD (sq_nonneg b)) (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))
    (der j n).1 (der j n).2

end ThermalCrystals.Ground

import ThermalCrystals.Ground.G1PhysicalOneTagRayStatements
import ThermalCrystals.Ground.G1PhysicalOneTagField
import ThermalCrystals.Ground.G1PairReceiverTaylor
import ThermalCrystals.Ground.TheoremJBSourceIncrement

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol
open private g1PairRaySlots g1PairRaySlots_norm_le_one g1_pairRay_tensor_iteratedDeriv
  g1_local_radial_taylor_remainder_holds from ThermalCrystals.Ground.G1PairReceiverTaylor

private theorem g1_physical_oneTag_ray_remainder_budget {b : ℝ} {κ : Phys → ℝ} (hκ : GreenSmear b κ)
    (m N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
    IsPeriodicGreen (Λ.supercell l hl) G →
    ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (η : NeutralSmear) {ρ : ℝ},
    GreenSmear ρ η.profile → b ≤ ρ → ∀ {n : ℕ}, M.q * l ^ 3 = n + 2 →
    ∀ (c R : Phys) (ζ o : ℝ) {a t D : ℝ}, 0 < t → ‖toCoordCLM Λ‖ * (t + ρ) < 2 * a →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) → t + ρ ≤ D →
    max t ρ < greenInjectivityRadius (Λ.supercell l hl) →
    ∀ (p : ColumnIndex' n), p ∈ twoHoleSupport (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n →
    ∀ (u : Phys), ‖u‖ ≤ 1 → ∀ {r₀ T : ℝ}, 0 < r₀ → r₀ ≤ 1 →
    r₀ < T → T ≤ t → r₀ + b < t → r₀ + b ≤ o →
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let q := p.2.2.2
    let F := patchAmplitude S G η (twoHoleRestoredIonic M l hl G η c (twoHoleSiteCharge M l hl X))
      (twoHoleRestoredIonic M l hl G η R ζ) (closedBall c o) (closedBall R o) (fun i => (q i).1)
    let f := fun s : ℝ => twoHoleOneTagIncrement M l hl g X (s • u) q
    ∀ j ≤ N, ∀ r ∈ Ioc (0 : ℝ) r₀,
      |iteratedDeriv j (fun s => f (Real.exp s) - g1RayTaylor m f (Real.exp s)) (Real.log r)| ≤
        ((N : ℝ) + 1) ^ j * (((m : ℝ) + 1) * (A * F)) * r ^ m := by
  have hκbounds (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j κ x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hκ.hasCompactSupport'.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
      (hκ.smooth.continuous_iteratedFDeriv (m := j) (by simp))
    exact ⟨max 0 B, le_max_left _ _, fun x => (hB x).trans (le_max_right _ _)⟩
  choose B hB hκB using hκbounds
  let L := max 1 (max m N)
  let a₀ (d : ℕ) := B d * Real.sqrt ((volume (closedBall (0 : Phys) b)).toReal)
  have ha₀ (d : ℕ) : 0 ≤ a₀ d := mul_nonneg (hB d) (Real.sqrt_nonneg _)
  let A := ∑ d ∈ Finset.range L, a₀ d
  have hA : 0 ≤ A := Finset.sum_nonneg fun d _ => ha₀ d
  refine ⟨A, hA, ?_⟩
  intro Λ M l hl G hG g η ρ hη hbρ n hN c R ζ o a t D ht fit sep clear inj p hp u hu
    r₀ T hr₀ hr₀₁ hrT hT hr0t hr0o S X q F f
  let F₀ (x : Phys) := twoHoleOneTagIncrement M l hl g X x q
  let P := normingRegularTag M l hl G η X (fun i => (q i).1)
  have hF₀ : ContDiffOn ℝ ∞ F₀ (ball 0 t) :=
    (((normingRegularTag_smooth M l hl hG η hη X q).sub contDiff_const).contDiffOn).congr
      (g1_oneTag_eq_regular_on_support_holds M l hl hG g η hη hN c R ht fit sep clear inj p hp)
  have hFin (s : ℝ) (hs : s ∈ ball (0 : ℝ) T) : s • u ∈ ball (0 : Phys) t := by
    rw [mem_ball_zero_iff] at hs ⊢
    rw [norm_smul]
    exact ((mul_le_of_le_one_right (norm_nonneg s) hu).trans_lt hs).trans_le hT
  have hf : ContDiffOn ℝ ∞ f (ball 0 T) := hF₀.comp
    ((contDiff_id.smul contDiff_const).contDiffOn) hFin
  have hFnonneg : 0 ≤ F := Real.sqrt_nonneg _
  have hpositive (d : ℕ) (hd : d < L) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r₀) :
      |iteratedDeriv (d+1) f s| ≤ A * F := by
    have hsT : s ∈ ball (0 : ℝ) T := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]; exact hs.2.trans_lt hrT
    have hs0 : ‖s • u‖ ≤ r₀ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_right hs.1 hu).trans hs.2
    let v₀ : Fin (0 + (d+1)) → Phys := g1PairRaySlots (k := 0) (fun _ => 0) u (d+1)
    let v : Fin (d+1) → Phys := fun i => v₀ (Fin.cast (Nat.zero_add _).symm i)
    have hv (i : Fin (d+1)) : ‖v i‖ ≤ 1 :=
      g1PairRaySlots_norm_le_one (fun _ : Fin 0 => 0) u (by simp) hu (d+1) _
    have eh := g1_pairRay_tensor_iteratedDeriv isOpen_ball hF₀ (0 : Phys) u
      (k := 0) (fun _ => 0) (d+1) s (by simpa using hFin s hsT)
    have ecast {j k : ℕ} (eq : j = k) (vs : Fin j → Phys) :
        iteratedFDeriv ℝ j F₀ (s • u) vs =
          iteratedFDeriv ℝ k F₀ (s • u) (fun i => vs (Fin.cast eq.symm i)) := by
      subst k
      rfl
    have e₀ : iteratedDeriv (d+1) f s = iteratedFDeriv ℝ (0+(d+1)) F₀ (s • u) v₀ := by
      simpa only [f, F₀, v₀, zero_add, iteratedFDeriv_zero_apply] using eh
    have e : iteratedDeriv (d+1) f s = iteratedFDeriv ℝ (d+1) F₀ (s • u) v :=
      e₀.trans (ecast (Nat.zero_add _) v₀)
    rw [e]
    exact (g1_oneTag_tensor_budget_on_support M l hl hG g η hη hκ hbρ hN c R ζ o ht fit sep clear inj p hp
      (s • u) (by linarith) (by linarith) d v hv (hB d) (hκB d)).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := a₀)
        (fun j _ => ha₀ j) (Finset.mem_range.mpr hd)) hFnonneg)
  have hzero : f 0 = 0 := by simpa only [f, zero_smul] using twoHoleOneTagIncrement_zero' M l hl g X q
  have hf₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r₀) : |f s| ≤ A * F := by
    have hD (x : ℝ) (hx : x ∈ Icc (0 : ℝ) r₀) : HasDerivWithinAt f (deriv f x) (Icc 0 r₀) x := by
      have hxT : x ∈ ball (0 : ℝ) T := by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hx.1]; exact hx.2.trans_lt hrT
      exact ((hf.contDiffAt (isOpen_ball.mem_nhds hxT)).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hD
      (fun x hx => by
        simpa only [Real.norm_eq_abs, Nat.zero_add, iteratedDeriv_one] using
          hpositive 0 (by dsimp [L]; omega) x (Ico_subset_Icc_self hx)) s hs
    simp only [hzero, sub_zero, Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_of_le_one_right (mul_nonneg hA hFnonneg) (hs.2.trans hr₀₁))
  apply g1_local_radial_taylor_remainder_holds m N hr₀ hr₀₁ hrT (mul_nonneg hA hFnonneg) f hf
  intro d hd s hs
  cases d with
  | zero => simpa only [iteratedDeriv_zero] using hf₀ s hs
  | succ d => exact hpositive d (by dsimp [L]; omega) s hs

/-- The field-weighted log-radius remainder of the actual first-tag increment. -/
theorem g1_physical_oneTag_ray_remainder_budget_holds :
    g1_physical_oneTag_ray_remainder_budget_statement :=
  g1_physical_oneTag_ray_remainder_budget

end ThermalCrystals.Ground

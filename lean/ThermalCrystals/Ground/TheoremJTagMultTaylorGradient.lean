import ThermalCrystals.Ground.TheoremJTagMultCount
import ThermalCrystals.Ground.NormingPhysicalTaylorSymbol
import ThermalCrystals.Ground.TwoHoleEwaldShift
import ThermalCrystals.BoundaryPeriodicGreen

/-! # Spectator gradients of the Taylor symbols against the count kernel -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary SpectatorSymbol GateKinetic
open private greenProjection_add
  from ThermalCrystals.GreenLocalRepresentative
open private smear_lift_smooth from ThermalCrystals.Ground.NormingPhysicalTaylorSymbol
open private exterior_shift from ThermalCrystals.Ground.TwoHoleEwaldShift

/-- The Taylor tensor of a reflected function at the origin. -/
private theorem iteratedFDeriv_reflect {F : Phys → ℝ} (hF : ContDiff ℝ ∞ F) (a : Phys) (j : ℕ)
    (v : Fin j → Phys) :
    iteratedFDeriv ℝ j (fun x => F (a - x)) 0 v = (-1) ^ j * iteratedFDeriv ℝ j F a v := by
  let g : Phys →L[ℝ] Phys := -ContinuousLinearMap.id ℝ Phys
  have eq : (fun x => F (a - x)) = (fun z => F (a + z)) ∘ g := by
    funext x; simp [g, sub_eq_add_neg]
  have hs : ContDiff ℝ ∞ (fun z => F (a + z)) := hF.comp (contDiff_const.add contDiff_id)
  rw [eq, g.iteratedFDeriv_comp_right hs 0 (by simp : ((j : ℕ∞ω) ≤ ∞)),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  have hv : (fun k => g (v k)) = fun k => (fun _ => (-1 : ℝ)) k • v k := by
    funext k; simp [g]
  rw [hv, ContinuousMultilinearMap.map_smul_univ]
  simp [g]

/-- Moving one point of a family changes a sum by one term. -/
private theorem sum_update_eq {n : ℕ} (φ : Phys → ℝ) (x : Fin n → Phys) (i : Fin n) (y : Phys) :
    ∑ k, φ (Function.update x i y k) = φ y - φ (x i) + ∑ k, φ (x k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  have : ∑ k ∈ Finset.univ.erase i, φ (Function.update x i y k) =
      ∑ k ∈ Finset.univ.erase i, φ (x k) :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this]; ring

/-- The gradient of a shifted Taylor tensor is bounded by the next Taylor tensor. -/
private theorem norm_fderiv_shift_le {F : Phys → ℝ} (hF : ContDiff ℝ ∞ F) {j : ℕ}
    (v : Fin j → Phys) (a B : ℝ) (c x : Phys) :
    ‖fderiv ℝ (fun y => a * iteratedFDeriv ℝ j F (y - c) v + B) x‖ ≤
      |a| * (‖iteratedFDeriv ℝ (j + 1) F (x - c)‖ * ∏ k, ‖v k‖) := by
  let D := fderiv ℝ (iteratedFDeriv ℝ j F) (x - c)
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Phys) ℝ v
  have hD : HasFDerivAt (iteratedFDeriv ℝ j F) D (x - c) :=
    ((hF.differentiable_iteratedFDeriv (m := j)
      (by exact_mod_cast ENat.natCast_lt_top j)) (x - c)).hasFDerivAt
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  have h2 := hD.comp x h1
  have h3 := A.hasFDerivAt.comp x h2
  have h4 : HasFDerivAt (fun y => a * iteratedFDeriv ℝ j F (y - c) v + B)
      (a • A.comp (D.comp (ContinuousLinearMap.id ℝ Phys))) x := (h3.const_mul a).add_const B
  rw [h4.fderiv, ← norm_fderiv_iteratedFDeriv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
  have e : |A (D h)| = ‖D h v‖ := (Real.norm_eq_abs _).symm
  have h1 := (D h).le_opNorm v
  have h2 := D.le_opNorm h
  have hV : 0 ≤ ∏ k, ‖v k‖ := by positivity
  rw [e, mul_assoc]
  gcongr
  calc ‖D h v‖ ≤ ‖D h‖ * ∏ k, ‖v k‖ := h1
    _ ≤ ‖D‖ * ‖h‖ * ∏ k, ‖v k‖ := by gcongr
    _ = _ := by ring

/-- **Spectator gradient of the Taylor symbol.** Under (C6-pair), when every spectator keeps
torus distance `ε > ρ` from the centre, the squared spectator gradient of the order-`j` Taylor
symbol (`j ≥ 1`) is at most `L (∏ ‖v k‖)²` times the sum of the count kernels at the centre. -/
theorem normingTaylorSymbol_first_sq_le (hP : theoremJ_pairDeriv_bounded_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hρε : ρ < ε) :
    ∃ L ≥ (0:ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
      (c : Phys) {n : ℕ} (v : Fin j → Phys) (q : SectorConfig n),
      (∀ i, TorusDistGe (Λ.supercell l hl) ε ((q i).1 - greenProjection (Λ.supercell l hl) c)) →
      (∑ i, ∑ b, ((first (normingTaylorSymbol_smooth M l hl hG η hη c j v n)).d i b q) ^ 2) ≤
        L * (∏ k, ‖v k‖) ^ 2 *
          ∑ i, twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (q i).1 := by
  have hρ0 : 0 < ρ := hη.radius_pos
  have hε : 0 < ε := hρ0.trans hρε
  obtain ⟨C, hC, bound⟩ := pairDeriv_pow_le_countKernel hP Λ (m := j + 1) (p := 2) (by omega)
    (by omega) hε
  have hfac : (0:ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  refine ⟨3 * C / (j.factorial : ℝ) ^ 2, by positivity, ?_⟩
  intro l hl G hG c n v q hq
  let g := (green_local_regular green_euclidean_regularity hG).some
  let P := smearPotential (Λ.supercell l hl) G η.profile
  let F : Phys → ℝ := (Λ.supercell l hl).lift P
  have hF : ContDiff ℝ ∞ F := smear_lift_smooth l hl hG η
  let X := greenProjection (Λ.supercell l hl) c
  choose w hw hwc using fun i => exists_coord_lift (Λ.supercell l hl) ((q i).1 - X)
  let x : Fin n → Phys := fun i => c + w i
  have hx : ∀ k, greenProjection (Λ.supercell l hl) (x k) = (q k).1 := fun k => by
    simp only [x, greenProjection_add, hw, X, add_sub_cancel]
  refine (first_sq_le (normingTaylorSymbol_smooth M l hl hG η hη c j v n) q x hx).trans ?_
  let T := normingTaylorSymbol M l hl G η X j v (n := n)
  let V := ∏ k, ‖v k‖
  have each : ∀ i, ‖fderiv ℝ (fun y => lift (Λ.supercell l hl) T (Function.update x i y)) (x i)‖ ^ 2
      ≤ C * V ^ 2 / (j.factorial : ℝ) ^ 2 * twoHoleCountKernel l X (q i).1 := by
    intro i
    let S := Λ.supercell l hl
    let R0 := normingRegularTag M l hl G η X (fun k => (q k).1)
    have hR0 : ContDiff ℝ ∞ R0 := normingRegularTag_smooth M l hl hG η hη X q
    let K : Phys → ℝ := fun x' => R0 x' - F (x i - (c + x'))
    have hK : ContDiff ℝ ∞ K :=
      hR0.sub (hF.comp (contDiff_const.sub (contDiff_const.add contDiff_id)))
    let B := iteratedFDeriv ℝ j K 0 v / j.factorial
    have e (x' z : Phys) : P (greenProjection S z - (X + greenProjection S x')) =
        F (z - (c + x')) := by
      show _ = P (greenProjection S (z - (c + x')))
      rw [greenProjection_sub, greenProjection_add]
    have hfun : (fun y => lift S T (Function.update x i y)) = fun y =>
        ((-1) ^ j / j.factorial) * iteratedFDeriv ℝ j F (y - c) v + B := by
      funext y
      have hR : normingRegularTag M l hl G η X (fun k => greenProjection S (Function.update x i y k)) =
          (fun x' => F ((y - c) - x')) + K := by
        funext x'
        simp only [normingRegularTag, twoHoleTaggedPotential, Pi.add_apply, K, R0, ← hx]
        rw [sum_update_eq (fun z => P (greenProjection S z - (X + greenProjection S x'))),
          e, e, sub_sub]
        ring
      change iteratedFDeriv ℝ j (normingRegularTag M l hl G η X
        (fun k => greenProjection S (Function.update x i y k))) 0 v / j.factorial = _
      have hs : ContDiff ℝ ∞ (fun x' => F ((y - c) - x')) :=
        hF.comp (contDiff_const.sub contDiff_id)
      rw [hR, iteratedFDeriv_add_apply (hs.contDiffAt.of_le (by simp))
        (hK.contDiffAt.of_le (by simp)), add_apply,
        iteratedFDeriv_reflect hF]
      simp only [B]
      ring
    have hnorm : ‖fderiv ℝ (fun y => lift S T (Function.update x i y)) (x i)‖ ≤
        ‖iteratedFDeriv ℝ (j + 1) F (w i)‖ * V / j.factorial := by
      rw [hfun]
      refine (norm_fderiv_shift_le hF v _ B c (x i)).trans_eq ?_
      have : x i - c = w i := add_sub_cancel_left c (w i)
      rw [this, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      ring
    -- near the lift, the smeared potential is the Green function plus a constant
    let κ := pointShortMass η.profile / (Λ.supercell l hl).vol
    have hev : F =ᶠ[𝓝 (w i)] fun z => (Λ.supercell l hl).lift g.value z + κ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sub_pos.2 hρε))] with z hz
      have hd : TorusDistGe S ρ (greenProjection S z) := by
        intro u hu
        have h1 : greenProjection S (u + (w i - z)) = (q i).1 - greenProjection S c := by
          rw [greenProjection_add, greenProjection_sub, hu, hw]; abel
        have h2 := hq i _ h1
        have h3 : ‖u + (w i - z)‖ ≤ ‖u‖ + ‖w i - z‖ := norm_add_le _ _
        have h4 : ‖w i - z‖ < ε - ρ := by
          rw [mem_ball, dist_eq_norm] at hz; rwa [norm_sub_rev]
        linarith
      have := exterior_shift l hl hG g hη hd
      change P (greenProjection S z) = g.value (greenProjection S z) + κ
      linarith
    obtain ⟨hcd, hb⟩ := bound l hl hG g c (w i) (w i)
      (fun k => (hwc i k).trans (by norm_num)) (hq i (w i) (hw i)) (by linarith [norm_nonneg (w i)])
    have heq : iteratedFDeriv ℝ (j + 1) F (w i) =
        iteratedFDeriv ℝ (j + 1) ((Λ.supercell l hl).lift g.value) (w i) := by
      rw [(hev.iteratedFDeriv ℝ (j + 1)).eq_of_nhds,
        fun_iteratedFDeriv_add_apply hcd contDiffAt_const, iteratedFDeriv_const_of_ne (by omega),
        Pi.zero_apply, add_zero]
    have hk : greenProjection S (c + w i) = (q i).1 := hx i
    rw [hk] at hb
    rw [heq] at hnorm
    have hV : 0 ≤ V := by positivity
    calc _ ≤ (‖iteratedFDeriv ℝ (j + 1) ((Λ.supercell l hl).lift g.value) (w i)‖ * V /
          j.factorial) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ‖iteratedFDeriv ℝ (j + 1) ((Λ.supercell l hl).lift g.value) (w i)‖ ^ 2 *
          (V ^ 2 / (j.factorial : ℝ) ^ 2) := by ring
      _ ≤ C * twoHoleCountKernel l X (q i).1 * (V ^ 2 / (j.factorial : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  calc 3 * ∑ i, ‖fderiv ℝ (fun y => lift (Λ.supercell l hl) T (Function.update x i y)) (x i)‖ ^ 2
      ≤ 3 * ∑ i, C * V ^ 2 / (j.factorial : ℝ) ^ 2 * twoHoleCountKernel l X (q i).1 := by
        gcongr with i; exact each i
    _ = _ := by rw [Finset.mul_sum, Finset.mul_sum]; congr 1; funext i; ring

end ThermalCrystals.Ground

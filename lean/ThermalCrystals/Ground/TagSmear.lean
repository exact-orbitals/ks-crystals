import ThermalCrystals.Ground.GreenRepSmear
import ThermalCrystals.Ground.ChartCentre
import ThermalCrystals.SharedCountCalibratedClassical

/-!
# The tag force and the smear identity for the tag potential

* `GroundCell.tagForce E z q`: the derivative at `v = 0` of
  `v ↦ tagPotential M l hl E.greenRep (z + greenProjection S v) q`, on the canonical
  representative `E.greenRep`.
* `GroundCell.tagPotential_differentiableAt`: that map is differentiable at `0` when no spectator
  and no nucleus sits at `z` (the first conjunct of `tag_force_statement`).
* `GroundCell.hasFDerivAt_tagPotential`, `GroundCell.tagForce_eq`:
  the force is `-(∑ₖ D((q k).1 - z)) - ∑ⱼ ∑ₛ Zₛ • D(z - nucleusCell M l hl j s)`, where
  `D θ = fderiv (v ↦ E.greenRep (θ + greenProjection S v)) 0` is the derivative of the lift of
  `E.greenRep` at any lift of `θ`.
* `GroundCell.norm_greenRep_grad_le`: `‖D θ‖ ≤ C (1 + P_ρ θ)` for `θ ≠ 0`, where
  `P_ρ = greenPeriodize S (fun w => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0)` is the periodized
  inverse-square pole of radius `ρ`. Near the pole it uses the expansion
  `GroundCell.greenRep_expansion`; away from it, compactness of the torus.
  `E.greenRep` depends only on the supercell off the pole (`GroundCell.greenRep_eqOn_greenRep`),
  so `norm_greenRep_grad_le_uniform` takes the constant before the motif and the ensemble.
* `norm_tagForce_le_uniform`: `‖F‖ ≤ C (∑ₖ (1 + P_ρ(dₖ)) + ∑ⱼ ∑ₛ Zₛ (1 + P_ρ(eⱼₛ)))` with `C`
  depending on the lattice, the supercell size and `ρ` only. `GroundCell.norm_tagForce_le`:
  `‖F‖ ≤ C (1 + ∑ₖ P_ρ(dₖ) + ∑ⱼ ∑ₛ Zₛ P_ρ(eⱼₛ))`; here `C` also depends on the motif, through the
  particle number (the bounded parts of the `2N - 1` terms add up).
* `integral_smear_tagPotential`: averaging the tag potential of an integrable kernel against a
  smooth radial smear gives the tag potential of `smearPotential`.
* `tagged_smear`: Lemma S part (S1) for the tag potential.

Route of `tagged_smear`. The receiver average of each term of the tag potential is a
`smearPotential` (`smearPotential_eq_phys_integral`; the nuclear terms after `y ↦ -y`, the smear
being even). `GroundCell.green_smear` replaces each by
`E.greenRep θ - greenPeriodize S (smearKernel η) θ + pointShortMass η / S.vol` at the nonzero
arguments `θ = (q k).1 - z` and `θ = z - nucleusCell M l hl j s`. The tag potential of the
periodized kernel keeps only the centre nucleus (`tagPotential_greenPeriodize`: `smearKernel η`
vanishes outside the ball of radius `b`), and the constant has coefficient `(N - 1) - N = -1`
(`tagPotential_const`).
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private greenProjection_add greenProjection_zero greenProjection_openQuotient
  greenLatticeVector_zero from ThermalCrystals.GreenLocalRepresentative
open private pointShort_eq_smearKernel_aux from ThermalCrystals.Ground.GreenRepSmear

variable {Λ : Lattice}

/-! ## Projection helpers -/

theorem greenProjection_neg_tsm (S : Lattice) (v : Phys) :
    greenProjection S (-v) = -greenProjection S v := by
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← greenProjection_add, add_neg_cancel, greenProjection_zero]

/-- Near `v = 0` the point `θ + greenProjection S v` stays off the pole. -/
private theorem eventually_add_greenProjection_ne_zero (S : Lattice) {θ : Cell} (hθ : θ ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : Phys), θ + greenProjection S v ≠ 0 := by
  have hc : ContinuousAt (fun v : Phys => θ + greenProjection S v) 0 :=
    (continuous_const.add (greenProjection_openQuotient S).continuous).continuousAt
  have hθ' : θ + greenProjection S 0 ≠ 0 := by rwa [greenProjection_zero, add_zero]
  exact hc.eventually (isClosed_singleton.isOpen_compl.mem_nhds hθ')

/-! ## The tag force -/

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The tag force**: the derivative of the tag potential in the physical tag position,
taken on the canonical representative. It is the true derivative off coincidences
(`tag_force_statement`) and junk (`0`) on the null coincidence set. -/
def GroundCell.tagForce (E : GroundCell M l hl) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) : Phys →L[ℝ] ℝ :=
  fderiv ℝ (fun v : Phys =>
    tagPotential M l hl E.greenRep (z + greenProjection (Λ.supercell l hl) v) q) 0

/-- The tag–spectator form `v ↦ E.greenRep (θ - greenProjection S v)` has derivative `-D θ` at `0`
for `θ ≠ 0`, where `D θ = fderiv (v ↦ E.greenRep (θ + greenProjection S v)) 0`. -/
theorem GroundCell.greenRep_translate_sub_hasFDerivAt (E : GroundCell M l hl) {θ : Cell}
    (hθ : θ ≠ 0) :
    HasFDerivAt (fun v : Phys => E.greenRep (θ - greenProjection (Λ.supercell l hl) v))
      (-fderiv ℝ (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0) 0 := by
  have hD := (E.greenRep_translate_differentiableAt hθ).hasFDerivAt
  have hD' : HasFDerivAt (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v))
      (fderiv ℝ (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0)
      (-(0 : Phys)) := by
    rwa [neg_zero]
  have hc := hD'.comp (0 : Phys) (hasFDerivAt_id (0 : Phys)).fun_neg
  have he : ((fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) ∘
      Neg.neg) = fun v : Phys => E.greenRep (θ - greenProjection (Λ.supercell l hl) v) := by
    funext v
    simp only [Function.comp, greenProjection_neg_tsm, sub_eq_add_neg]
  rw [he] at hc
  convert hc using 1
  ext u
  simp

/-- **The derivative of the tag potential** off coincidences:
`-(∑ₖ D((q k).1 - z)) - ∑ⱼ ∑ₛ Zₛ • D(z - nucleusCell M l hl j s)` with
`D θ = fderiv (v ↦ E.greenRep (θ + greenProjection S v)) 0`. The tag–spectator terms enter as
`G((q k).1 - z)`, hence the sign. -/
theorem GroundCell.hasFDerivAt_tagPotential (E : GroundCell M l hl) {z : Cell}
    {q : Fin (spectators M l) → Cell × Fin 2} (hq : ∀ k, (q k).1 ≠ z)
    (hn : ∀ j s, nucleusCell M l hl j s ≠ z) :
    letI := M.fintypeSite
    HasFDerivAt (fun v : Phys =>
        tagPotential M l hl E.greenRep (z + greenProjection (Λ.supercell l hl) v) q)
      (-(∑ k, fderiv ℝ (fun v : Phys =>
            E.greenRep ((q k).1 - z + greenProjection (Λ.supercell l hl) v)) 0) -
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s • fderiv ℝ (fun v : Phys =>
            E.greenRep (z - nucleusCell M l hl j s + greenProjection (Λ.supercell l hl) v)) 0)
      0 := by
  let _ := M.fintypeSite
  have hθ : ∀ k, (q k).1 - z ≠ 0 := fun k => sub_ne_zero.mpr (hq k)
  have hφ : ∀ j s, z - nucleusCell M l hl j s ≠ 0 := fun j s => sub_ne_zero.mpr (hn j s).symm
  have hspec : HasFDerivAt (fun v : Phys =>
        ∑ k, E.greenRep ((q k).1 - (z + greenProjection (Λ.supercell l hl) v)))
      (∑ k, -fderiv ℝ (fun v : Phys =>
        E.greenRep ((q k).1 - z + greenProjection (Λ.supercell l hl) v)) 0) 0 := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    simpa only [sub_add_eq_sub_sub] using E.greenRep_translate_sub_hasFDerivAt (hθ k)
  have hnuc : HasFDerivAt (fun v : Phys =>
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
          E.greenRep (z + greenProjection (Λ.supercell l hl) v - nucleusCell M l hl j s))
      (∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s • fderiv ℝ (fun v : Phys =>
        E.greenRep (z - nucleusCell M l hl j s + greenProjection (Λ.supercell l hl) v)) 0) 0 := by
    refine HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun s _ => ?_
    simpa only [add_sub_right_comm] using
      (E.greenRep_translate_differentiableAt (hφ j s)).hasFDerivAt.const_mul (M.charge s)
  have h := hspec.sub hnuc
  rw [Finset.sum_neg_distrib] at h
  exact h

/-- Off coincidences the tag potential is differentiable in the physical tag
displacement. -/
theorem GroundCell.tagPotential_differentiableAt (E : GroundCell M l hl) {z : Cell}
    {q : Fin (spectators M l) → Cell × Fin 2} (hq : ∀ k, (q k).1 ≠ z)
    (hn : ∀ j s, nucleusCell M l hl j s ≠ z) :
    DifferentiableAt ℝ (fun v : Phys =>
      tagPotential M l hl E.greenRep (z + greenProjection (Λ.supercell l hl) v) q) 0 :=
  (E.hasFDerivAt_tagPotential hq hn).differentiableAt

/-- **The tag force as a derivative sum** (torus form). -/
theorem GroundCell.tagForce_eq (E : GroundCell M l hl) {z : Cell}
    {q : Fin (spectators M l) → Cell × Fin 2} (hq : ∀ k, (q k).1 ≠ z)
    (hn : ∀ j s, nucleusCell M l hl j s ≠ z) :
    letI := M.fintypeSite
    E.tagForce z q =
      -(∑ k, fderiv ℝ (fun v : Phys =>
            E.greenRep ((q k).1 - z + greenProjection (Λ.supercell l hl) v)) 0) -
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s • fderiv ℝ (fun v : Phys =>
            E.greenRep (z - nucleusCell M l hl j s + greenProjection (Λ.supercell l hl) v)) 0 :=
  (E.hasFDerivAt_tagPotential hq hn).fderiv

/-! ## The gradient of the canonical representative -/

/-- `θ ↦ fderiv (v ↦ E.greenRep (θ + greenProjection S v)) 0` is continuous off the pole. -/
private theorem greenRep_grad_continuousAt (E : GroundCell M l hl) {θ : Cell} (hθ : θ ≠ 0) :
    ContinuousAt (fun θ' : Cell => fderiv ℝ (fun v : Phys =>
      E.greenRep (θ' + greenProjection (Λ.supercell l hl) v)) 0) θ := by
  set S := Λ.supercell l hl
  obtain ⟨x₀, rfl⟩ := (greenProjection_openQuotient S).surjective θ
  have hopen : IsOpen (greenOffPole S) :=
    isClosed_singleton.isOpen_compl.preimage (greenProjection_openQuotient S).continuous
  have hx₀ : x₀ ∈ greenOffPole S := hθ
  have hcont : ContinuousOn (fderiv ℝ (S.lift E.greenRep)) (greenOffPole S) :=
    E.greenRep_lift_contDiffOn.continuousOn_fderiv_of_isOpen hopen (by simp)
  let h : Phys → Cell := fun v => greenProjection S (x₀ + v)
  have hopenMap : IsOpenMap h :=
    (greenProjection_openQuotient S).isOpenMap.comp (Homeomorph.addLeft x₀).isOpenMap
  have h0 : h 0 = greenProjection S x₀ := by simp only [h, add_zero]
  have hadd : ContinuousAt (fun v : Phys => x₀ + v) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hmem : ∀ᶠ v in 𝓝 (0 : Phys), x₀ + v ∈ greenOffPole S :=
    hadd.preimage_mem_nhds (by rw [add_zero]; exact hopen.mem_nhds hx₀)
  have hloc : ((fun θ' : Cell => fderiv ℝ (fun v : Phys =>
      E.greenRep (θ' + greenProjection S v)) 0) ∘ h) =ᶠ[𝓝 0]
      fun v => fderiv ℝ (S.lift E.greenRep) (x₀ + v) := by
    filter_upwards [hmem] with v hv
    exact (E.greenRep_translate_hasFDerivAt hv rfl).fderiv
  have hcs : ContinuousAt (fun v => fderiv ℝ (S.lift E.greenRep) (x₀ + v)) 0 := by
    have h1 := hcont.continuousAt (hopen.mem_nhds hx₀)
    rw [← add_zero x₀] at h1
    exact h1.comp (f := fun v : Phys => x₀ + v) hadd
  have hcomp := hcs.congr hloc.symm
  have ht : Tendsto (fun θ' : Cell => fderiv ℝ (fun v : Phys =>
      E.greenRep (θ' + greenProjection S v)) 0) (map h (𝓝 0))
      (𝓝 (fderiv ℝ (fun v : Phys => E.greenRep (h 0 + greenProjection S v)) 0)) := hcomp
  rw [h0] at ht
  exact ht.mono_left (h0 ▸ hopenMap.nhds_le 0)

/-- Near the pole the derivative of the lift is `‖x‖⁻²` plus a bounded term. -/
private theorem greenRep_lift_fderiv_near (E : GroundCell M l hl) {δ : ℝ}
    (hδ : δ < greenInjectivityRadius (Λ.supercell l hl)) :
    ∃ B ≥ (0 : ℝ), ∀ x : Phys, x ≠ 0 → ‖x‖ ≤ δ →
      ‖fderiv ℝ ((Λ.supercell l hl).lift E.greenRep) x‖ ≤ (‖x‖ ^ 2)⁻¹ + B := by
  set S := Λ.supercell l hl
  obtain ⟨h, hsm, -, hexp⟩ := E.greenRep_expansion
  let b : Phys → ℝ := fun y => h y + (2 * Real.pi / (3 * S.vol)) * ‖y‖ ^ 2
  have hb : ContDiffOn ℝ ∞ b (ball 0 (greenInjectivityRadius S)) :=
    hsm.add (contDiffOn_const.mul (contDiff_norm_sq ℝ).contDiffOn)
  have hbcont : ContinuousOn (fderiv ℝ b) (ball 0 (greenInjectivityRadius S)) :=
    hb.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Phys) δ).exists_bound_of_continuousOn
    (hbcont.mono (closedBall_subset_ball hδ))
  refine ⟨max B 0, le_max_right _ _, fun x hx0 hxδ => ?_⟩
  have hxr : x ∈ ball (0 : Phys) (greenInjectivityRadius S) :=
    mem_ball_zero_iff.mpr (hxδ.trans_lt hδ)
  have hloc : S.lift E.greenRep =ᶠ[𝓝 x] fun y => ‖y‖⁻¹ + b y := by
    have hU : IsOpen (ball (0 : Phys) (greenInjectivityRadius S) ∩ {0}ᶜ) :=
      isOpen_ball.inter isClosed_singleton.isOpen_compl
    filter_upwards [hU.mem_nhds ⟨hxr, hx0⟩] with y hy
    rw [hexp y hy.1 hy.2, add_assoc]
  have hn : HasFDerivAt (fun y : Phys => ‖y‖) (fderiv ℝ (fun y : Phys => ‖y‖) x) x :=
    ((contDiffAt_norm ℝ hx0 (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hdinv : HasFDerivAt (fun y : Phys => ‖y‖⁻¹)
      ((-(‖x‖ ^ 2)⁻¹) • fderiv ℝ (fun y : Phys => ‖y‖) x) x :=
    (hasDerivAt_inv (norm_ne_zero_iff.mpr hx0)).comp_hasFDerivAt x hn
  have hdb : HasFDerivAt b (fderiv ℝ b x) x :=
    ((hb.contDiffAt (isOpen_ball.mem_nhds hxr)).differentiableAt (by simp)).hasFDerivAt
  rw [hloc.fderiv_eq, (hdinv.fun_add hdb).fderiv]
  have hnorm : ‖fderiv ℝ (fun y : Phys => ‖y‖) x‖ ≤ 1 := by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_one_norm (E := Phys))
    simpa using this
  have hpos : 0 < (‖x‖ ^ 2)⁻¹ := by positivity
  calc ‖(-(‖x‖ ^ 2)⁻¹) • fderiv ℝ (fun y : Phys => ‖y‖) x + fderiv ℝ b x‖
      ≤ ‖(-(‖x‖ ^ 2)⁻¹) • fderiv ℝ (fun y : Phys => ‖y‖) x‖ + ‖fderiv ℝ b x‖ :=
        norm_add_le _ _
    _ ≤ (‖x‖ ^ 2)⁻¹ * 1 + max B 0 := by
        refine add_le_add ?_ ((hB x (mem_closedBall_zero_iff.mpr hxδ)).trans (le_max_left _ _))
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left hnorm hpos.le
    _ = (‖x‖ ^ 2)⁻¹ + max B 0 := by ring

/-- Away from the projection of a ball about the origin, the derivative is bounded
(compactness of the torus). -/
private theorem greenRep_grad_far (E : GroundCell M l hl) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B ≥ (0 : ℝ), ∀ θ : Cell, θ ∉ greenProjection (Λ.supercell l hl) '' ball 0 δ →
      ‖fderiv ℝ (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0‖ ≤ B := by
  set S := Λ.supercell l hl
  have hU : IsOpen (greenProjection S '' ball 0 δ) :=
    (greenProjection_openQuotient S).isOpenMap _ isOpen_ball
  have hU0 : (0 : Cell) ∈ greenProjection S '' ball 0 δ :=
    ⟨0, mem_ball_self hδ, greenProjection_zero S⟩
  have hcont : ContinuousOn (fun θ : Cell => fderiv ℝ (fun v : Phys =>
      E.greenRep (θ + greenProjection S v)) 0) (greenProjection S '' ball 0 δ)ᶜ :=
    fun θ hθ => (greenRep_grad_continuousAt E (θ := θ)
      fun h0 => hθ (by rw [h0]; exact hU0)).continuousWithinAt
  obtain ⟨B, hB⟩ := hU.isClosed_compl.isCompact.exists_bound_of_continuousOn hcont
  exact ⟨max B 0, le_max_right _ _, fun θ hθ => (hB θ hθ).trans (le_max_left _ _)⟩

/-- The periodized inverse-square pole is nonnegative. -/
private theorem invSq_greenPeriodize_nonneg (S : Lattice) (ρ : ℝ) (θ : Cell) :
    0 ≤ greenPeriodize S (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) θ := by
  unfold greenPeriodize
  refine tsum_nonneg fun _ => ?_
  dsimp only
  split_ifs <;> positivity

/-- The periodized inverse-square pole at a projected point dominates its own term. -/
private theorem invSq_le_greenPeriodize (S : Lattice) {ρ : ℝ} {x : Phys} (hx : ‖x‖ < ρ) :
    (‖x‖ ^ 2)⁻¹ ≤
      greenPeriodize S (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0)
        (greenProjection S x) := by
  set k : Phys → ℝ := fun w => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0
  have hk0 : ∀ w, 0 ≤ k w := fun w => by simp only [k]; split_ifs <;> positivity
  have hkx : k x = (‖x‖ ^ 2)⁻¹ := by simp only [k, hx, ↓reduceIte, one_div]
  obtain ⟨F, hvan, hsum⟩ := greenPeriodize_eventually_eq_sum S (K := k) (b := ρ)
    (fun w hw => by simp only [k, not_lt.mpr hw, ↓reduceIte]) x
  have hs := hsum 0 (mem_ball_self one_pos)
  rw [add_zero] at hs
  rw [hs, ← hkx]
  by_cases h0F : (0 : Fin 3 → ℤ) ∈ F
  · have h := Finset.single_le_sum (f := fun m => k (x + greenLatticeVector S m))
      (fun m _ => hk0 _) h0F
    simpa only [greenLatticeVector_zero, add_zero] using h
  · have h := hvan 0 h0F (x + greenLatticeVector S 0) (mem_ball_self one_pos)
    rw [greenLatticeVector_zero, add_zero] at h
    rw [h]
    exact Finset.sum_nonneg fun m _ => hk0 _

/-- **Gradient bound for the canonical representative.** For every `ρ > 0` there is `C` with
`‖D θ‖ ≤ C (1 + P_ρ θ)` at every `θ ≠ 0`, where
`D θ = fderiv (v ↦ E.greenRep (θ + greenProjection S v)) 0` and `P_ρ` is the periodized
inverse-square pole of radius `ρ` (`torusInvSq S ρ`). -/
theorem GroundCell.norm_greenRep_grad_le (E : GroundCell M l hl) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C ≥ (0 : ℝ), ∀ θ : Cell, θ ≠ 0 →
      ‖fderiv ℝ (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0‖ ≤
        C * (1 + greenPeriodize (Λ.supercell l hl)
          (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) θ) := by
  set S := Λ.supercell l hl
  have hr := (greenInjectivityRadius_spec S).1
  set δ := min ρ (greenInjectivityRadius S) / 2 with hδdef
  have hmin : 0 < min ρ (greenInjectivityRadius S) := lt_min hρ hr
  have hδ : 0 < δ := by positivity
  have hδr : δ < greenInjectivityRadius S := by
    have := min_le_right ρ (greenInjectivityRadius S)
    linarith
  have hδρ : δ < ρ := by
    have := min_le_left ρ (greenInjectivityRadius S)
    linarith
  obtain ⟨B, hB0, hB⟩ := greenRep_lift_fderiv_near E hδr
  obtain ⟨B', hB'0, hB'⟩ := greenRep_grad_far E hδ
  refine ⟨1 + B + B', by positivity, fun θ hθ => ?_⟩
  have hP := invSq_greenPeriodize_nonneg S ρ θ
  by_cases hθU : θ ∈ greenProjection S '' ball 0 δ
  · obtain ⟨x, hx, rfl⟩ := hθU
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hθ (greenProjection_zero S)
    have hxδ : ‖x‖ < δ := mem_ball_zero_iff.mp hx
    rw [(E.greenRep_translate_hasFDerivAt hθ rfl).fderiv]
    have h1 := hB x hx0 hxδ.le
    have h2 := invSq_le_greenPeriodize S (hxδ.trans hδρ)
    nlinarith
  · have h1 := hB' θ hθU
    nlinarith

/-- `E.greenRep` does not depend on the ensemble off the pole: two ensembles on the same
supercell have the same canonical representative there. -/
theorem GroundCell.greenRep_eqOn_greenRep {M' : NeutralMotif Λ} (E : GroundCell M l hl)
    (E' : GroundCell M' l hl) : EqOn E.greenRep E'.greenRep ({0}ᶜ : Set Cell) :=
  (green_local_regular green_euclidean_regularity E.cell.green_eq).some.unique
    (green_local_regular green_euclidean_regularity E'.cell.green_eq).some
    E.cell.green_eq E'.cell.green_eq

/-- The derivative `D θ` does not depend on the ensemble. -/
private theorem greenRep_grad_eq {M' : NeutralMotif Λ} (E : GroundCell M l hl)
    (E' : GroundCell M' l hl) {θ : Cell} (hθ : θ ≠ 0) :
    fderiv ℝ (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0 =
      fderiv ℝ (fun v : Phys => E'.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0 := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [eventually_add_greenProjection_ne_zero (Λ.supercell l hl) hθ] with v hv
  exact E.greenRep_eqOn_greenRep E' hv

end Cell

/-- **Gradient bound, uniform constant.** The constant depends only on the lattice, the
supercell size and `ρ`; it is chosen before the motif and the ensemble. -/
theorem norm_greenRep_grad_le_uniform (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C ≥ (0 : ℝ), ∀ (M : NeutralMotif Λ) (E : GroundCell M l hl) (θ : Cell), θ ≠ 0 →
      ‖fderiv ℝ (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0‖ ≤
        C * (1 + greenPeriodize (Λ.supercell l hl)
          (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) θ) := by
  by_cases h : ∃ M : NeutralMotif Λ, Nonempty (GroundCell M l hl)
  · obtain ⟨M₀, ⟨E₀⟩⟩ := h
    obtain ⟨C, hC0, hC⟩ := E₀.norm_greenRep_grad_le hρ
    refine ⟨C, hC0, fun M E θ hθ => ?_⟩
    rw [greenRep_grad_eq E E₀ hθ]
    exact hC θ hθ
  · exact ⟨0, le_rfl, fun M E => absurd ⟨M, ⟨E⟩⟩ h⟩

/-- **Bound on the tag force, uniform constant.** For every `ρ > 0` there is `C`, depending only on
the lattice, the supercell size and `ρ`, such that off coincidences
`‖F‖ ≤ C (∑ₖ (1 + P_ρ((q k).1 - z)) + ∑ⱼ ∑ₛ Zₛ (1 + P_ρ(z - nucleusCell M l hl j s)))`,
with `P_ρ` the periodized inverse-square pole of radius `ρ`. -/
theorem norm_tagForce_le_uniform (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C ≥ (0 : ℝ), ∀ (M : NeutralMotif Λ) (E : GroundCell M l hl) (z : Cell)
      (q : Fin (spectators M l) → Cell × Fin 2),
      (∀ k, (q k).1 ≠ z) → (∀ j s, nucleusCell M l hl j s ≠ z) →
      letI := M.fintypeSite
      ‖E.tagForce z q‖ ≤ C * ((∑ k, (1 + greenPeriodize (Λ.supercell l hl)
          (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) ((q k).1 - z))) +
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * (1 + greenPeriodize (Λ.supercell l hl)
          (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) (z - nucleusCell M l hl j s))) := by
  obtain ⟨C, hC0, hC⟩ := norm_greenRep_grad_le_uniform Λ l hl hρ
  refine ⟨C, hC0, fun M E z q hq hn => ?_⟩
  let _ := M.fintypeSite
  have hθ : ∀ k, (q k).1 - z ≠ 0 := fun k => sub_ne_zero.mpr (hq k)
  have hφ : ∀ j s, z - nucleusCell M l hl j s ≠ 0 := fun j s => sub_ne_zero.mpr (hn j s).symm
  rw [E.tagForce_eq hq hn]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have h1 : ‖∑ k, fderiv ℝ (fun v : Phys =>
        E.greenRep ((q k).1 - z + greenProjection (Λ.supercell l hl) v)) 0‖ ≤
      ∑ k, C * (1 + greenPeriodize (Λ.supercell l hl)
        (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) ((q k).1 - z)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hC M E _ (hθ k))
  have h2 : ‖∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s • fderiv ℝ (fun v : Phys =>
        E.greenRep (z - nucleusCell M l hl j s + greenProjection (Λ.supercell l hl) v)) 0‖ ≤
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * (C * (1 + greenPeriodize
        (Λ.supercell l hl) (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0)
          (z - nucleusCell M l hl j s))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (M.charge_pos s)]
    exact mul_le_mul_of_nonneg_left (hC M E _ (hφ j s)) (M.charge_pos s).le
  refine (add_le_add h1 h2).trans_eq ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **Bound on the tag force** in the form `C (1 + ∑ₖ P_ρ(dₖ) + ∑ⱼ ∑ₛ Zₛ P_ρ(eⱼₛ))`, `P_ρ` the
periodized inverse-square pole of radius `ρ` at the tag–spectator and tag–nucleus differences. The
constant depends on the lattice, the supercell size, the motif (through the particle number) and
`ρ`; it is chosen before the ensemble. -/
theorem GroundCell.norm_tagForce_le (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ C ≥ (0 : ℝ), ∀ (E : GroundCell M l hl) (z : Cell)
      (q : Fin (spectators M l) → Cell × Fin 2),
      (∀ k, (q k).1 ≠ z) → (∀ j s, nucleusCell M l hl j s ≠ z) →
      letI := M.fintypeSite
      ‖E.tagForce z q‖ ≤ C * (1 + (∑ k, greenPeriodize (Λ.supercell l hl)
          (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) ((q k).1 - z)) +
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * greenPeriodize (Λ.supercell l hl)
          (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) (z - nucleusCell M l hl j s)) := by
  let _ := M.fintypeSite
  obtain ⟨C, hC0, hC⟩ := norm_tagForce_le_uniform Λ l hl hρ
  set N : ℝ := (spectators M l : ℝ)
  refine ⟨C * (2 * N + 1), by positivity, fun E z q hq hn => ?_⟩
  have h := hC M E z q hq hn
  set P := fun θ : Cell => greenPeriodize (Λ.supercell l hl)
    (fun w : Phys => if ‖w‖ < ρ then 1 / ‖w‖ ^ 2 else 0) θ
  have hP : ∀ θ, 0 ≤ P θ := fun θ => invSq_greenPeriodize_nonneg _ ρ θ
  have hA : 0 ≤ ∑ k, P ((q k).1 - z) := Finset.sum_nonneg fun k _ => hP _
  have hB : 0 ≤ ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * P (z - nucleusCell M l hl j s) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (M.charge_pos s).le (hP _)
  have hsum : (∑ k, (1 + P ((q k).1 - z))) +
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * (1 + P (z - nucleusCell M l hl j s)) =
      (2 * N + 1) + ((∑ k, P ((q k).1 - z)) +
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * P (z - nucleusCell M l hl j s)) := by
    have hZ := nuclear_charge_total_eq_spectators_add_one M hl
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hZ ⊢
    rw [hZ]
    ring
  rw [hsum] at h
  have hN : 0 ≤ N := Nat.cast_nonneg _
  calc ‖E.tagForce z q‖ ≤ C * ((2 * N + 1) + ((∑ k, P ((q k).1 - z)) +
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * P (z - nucleusCell M l hl j s))) := h
    _ ≤ C * (2 * N + 1) * (1 + (∑ k, P ((q k).1 - z)) +
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * P (z - nucleusCell M l hl j s)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      nlinarith

/-! ## Receiver averages of the tag potential -/

/-- The smear average against the kernel at `θ - greenProjection S y` is the smear potential. -/
private theorem integral_smear_sub {S : Lattice} {G : Cell → ℝ} (hG : Integrable G μcell)
    {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) (θ : Cell) :
    Integrable (fun y => η y * G (θ - greenProjection S y)) ∧
      ∫ y, η y * G (θ - greenProjection S y) = smearPotential S G η θ := by
  obtain ⟨hi, he⟩ := smearPotential_eq_phys_integral (S := S) hG hη θ
  exact ⟨hi, he.symm⟩

/-- The same at `θ + greenProjection S y` (the smear is even). -/
private theorem integral_smear_add {S : Lattice} {G : Cell → ℝ} (hG : Integrable G μcell)
    {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) (θ : Cell) :
    Integrable (fun y => η y * G (θ + greenProjection S y)) ∧
      ∫ y, η y * G (θ + greenProjection S y) = smearPotential S G η θ := by
  obtain ⟨hi, he⟩ := integral_smear_sub (S := S) hG hη θ
  have hfun : (fun y => η y * G (θ + greenProjection S y)) =
      fun y => η (-y) * G (θ - greenProjection S (-y)) := by
    funext y
    rw [hη.radial (-y) y (norm_neg y), greenProjection_neg_tsm, sub_neg_eq_add]
  rw [hfun]
  exact ⟨hi.comp_neg,
    (integral_neg_eq_self (fun y => η y * G (θ - greenProjection S y)) volume).trans he⟩

/-- **Receiver average of the tag potential.** For an integrable kernel `G` and a smooth radial
smear `η`, the average of `y ↦ tagPotential G (z + greenProjection S y) q` against `η` is
integrable and equals the tag potential of the smear potential `smearPotential S G η`. -/
theorem integral_smear_tagPotential (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ}
    (hG : Integrable G μcell) {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    Integrable (fun y => η y *
        tagPotential M l hl G (z + greenProjection (Λ.supercell l hl) y) q) ∧
      ∫ y, η y * tagPotential M l hl G (z + greenProjection (Λ.supercell l hl) y) q =
        tagPotential M l hl (smearPotential (Λ.supercell l hl) G η) z q := by
  let _ := M.fintypeSite
  set S := Λ.supercell l hl
  have hfun : (fun y => η y * tagPotential M l hl G (z + greenProjection S y) q) =
      fun y => (∑ k, η y * G ((q k).1 - z - greenProjection S y)) -
        ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
          M.charge s * (η y * G (z - nucleusCell M l hl j s + greenProjection S y)) := by
    funext y
    unfold tagPotential
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_add_eq_sub_sub]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [add_sub_right_comm]
      ring
  have hs := fun k : Fin (spectators M l) => integral_smear_sub (S := S) hG hη ((q k).1 - z)
  have hn := fun (j : Fin 3 → Fin l) (s : M.Site) =>
    integral_smear_add (S := S) hG hη (z - nucleusCell M l hl j s)
  have hi1 : Integrable (fun y => ∑ k, η y * G ((q k).1 - z - greenProjection S y)) :=
    integrable_finsetSum _ fun k _ => (hs k).1
  have hi2' : ∀ j : Fin 3 → Fin l, Integrable (fun y => ∑ s : M.Site,
      M.charge s * (η y * G (z - nucleusCell M l hl j s + greenProjection S y))) :=
    fun j => integrable_finsetSum _ fun s _ => (hn j s).1.const_mul _
  have hi2 : Integrable (fun y => ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
      M.charge s * (η y * G (z - nucleusCell M l hl j s + greenProjection S y))) :=
    integrable_finsetSum _ fun j _ => hi2' j
  rw [hfun]
  refine ⟨hi1.sub hi2, ?_⟩
  rw [integral_sub hi1 hi2, integral_finsetSum _ fun k _ => (hs k).1,
    integral_finsetSum _ fun j _ => hi2' j]
  unfold tagPotential
  congr 1
  · exact Finset.sum_congr rfl fun k _ => (hs k).2
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun s _ => (hn j s).1.const_mul _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, (hn j s).2]

end Cell

/-! ## Lemma S, part (S1) -/

/-- **(S1) for the tag potential.** The left side averages the raw kernel
over receivers (insensitive to the representative). The right side uses the canonical
representative. It holds for every tag point `c + x` that is not a nucleus and every spectator
configuration with no spectator at the tag, at every supercell size. -/
theorem tagged_smear {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (a : ℝ) (hsep : ChartSeparated M c a)
    (b : ℝ) (η : Phys → ℝ) (hη : GreenSmear b η) (x : Phys) (hx : ‖x‖ + b ≤ a)
    (hnuc : ∀ p, crystalNucleus M p ≠ c + x) :
    let S := Λ.supercell l hl
    let z := greenProjection S (c + x)
    ∀ q : Fin (spectators M l) → Cell × Fin 2, (∀ k, (q k).1 ≠ z) →
      ∫ y, η y * tagPotential M l hl E.cell.green (greenProjection S (c + x + y)) q =
        tagPotential M l hl E.greenRep z q
          - ∑ k, greenPeriodize S (smearKernel η) ((q k).1 - z)
          + centreCharge M c * smearKernel η x - pointShortMass η / S.vol := by
  intro S z q hq
  simp only [S, z] at hq ⊢
  have hproj : ∀ y, greenProjection (Λ.supercell l hl) (c + x + y) =
      greenProjection (Λ.supercell l hl) (c + x) + greenProjection (Λ.supercell l hl) y :=
    fun y => greenProjection_add _ (c + x) y
  simp_rw [hproj]
  rw [(integral_smear_tagPotential M hl E.cell.green_eq.1 hη _ q).2]
  have hK : ∀ w : Phys, b ≤ ‖w‖ → smearKernel η w = 0 := fun w hw => by
    rw [← pointShort_eq_smearKernel_aux]
    exact pointShort_zero_outside newtonEnclosedMassLaw hη hw
  have hθ : ∀ k, (q k).1 - greenProjection (Λ.supercell l hl) (c + x) ≠ 0 :=
    fun k => sub_ne_zero.mpr (hq k)
  have hφ : ∀ j s, greenProjection (Λ.supercell l hl) (c + x) - nucleusCell M l hl j s ≠ 0 :=
    fun j s => greenProjection_sub_nucleusCell_ne_zero M l hl hnuc j s
  rw [tagPotential_congr M hl (H := fun θ =>
      (E.greenRep θ - greenPeriodize (Λ.supercell l hl) (smearKernel η) θ) +
        pointShortMass η / (Λ.supercell l hl).vol)
    (fun k => E.green_smear hη (hθ k)) (fun j s => E.green_smear hη (hφ j s))]
  rw [tagPotential_add M hl (fun θ => E.greenRep θ - greenPeriodize (Λ.supercell l hl)
      (smearKernel η) θ) (fun _ => pointShortMass η / (Λ.supercell l hl).vol),
    tagPotential_sub M hl E.greenRep (greenPeriodize (Λ.supercell l hl) (smearKernel η)),
    tagPotential_const, tagPotential_greenPeriodize M hl hsep hK hx]
  ring

end ThermalCrystals.Ground

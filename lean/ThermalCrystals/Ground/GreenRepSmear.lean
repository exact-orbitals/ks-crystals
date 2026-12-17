import ThermalCrystals.Ground.SmearKernel
import ThermalCrystals.Ground.PhysicalGround
import ThermalCrystals.SharedCountClassicalInputs
import ThermalCrystals.BoundaryPeriodicGreen

/-!
# The canonical Green representative and the smear identity

* `GroundCell.greenRep`: the canonical off-pole representative of the Green kernel of a ground
  ensemble, the `value` of the library's `GreenLocalRepresentative`.
* `green_smear`: for a periodic Green function `G`, any local representative `Ĝ`, a smooth radial
  smear `η` (`GreenSmear b η`) and `θ ≠ 0`,
  `smearPotential S G η θ =
    Ĝ.value θ - greenPeriodize S (smearKernel η) θ + pointShortMass η / S.vol`.
  `GroundCell.green_smear` is the same identity for `E.cell.green` and `E.greenRep`.
* Facts on `E.greenRep` for the tag force: agreement with every local representative off the
  pole, continuity off the pole, smoothness of the lift, smoothness in the tag displacement, and
  the near-pole expansion.
* Periodization near a point: `greenPeriodize S K` is locally a finite sum of lattice translates
  (`greenPeriodize_eventually_eq_sum`), so it is continuous off the pole when `K` is continuous off
  the origin (`greenPeriodize_continuousAt`), and differentiable in the tag displacement with
  derivative the periodization of the derivative of `K` (`greenPeriodize_translate_differentiable`,
  `greenPeriodize_translate_fderiv`).

Route of `green_smear`. `green_point_split` gives
`G = smearPotential + greenPeriodize (pointShort η) - pointShortMass η / S.vol` almost everywhere.
The right side is continuous off the pole: the smear potential is continuous everywhere (a Green
convolution against a continuous periodic density), and the periodized short kernel is locally a
finite sum of functions continuous off the lattice. `Ĝ.value` is continuous off the pole and equal
to `G` almost everywhere, so the two agree off the pole (`Measure.eqOn_open_of_ae_eq`). Finally
`pointShort η = smearKernel η` (same kernel, two names).
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private greenProjection_add greenProjection_openQuotient from
  ThermalCrystals.GreenLocalRepresentative

variable {Λ : Lattice}

/-! ## The two names of the short kernel -/

/-- The library's short kernel of a point charge is the smear kernel `smearKernel η`. -/
private theorem pointShort_eq_smearKernel_aux (η : Phys → ℝ) : pointShort η = smearKernel η := by
  funext y
  unfold pointShort smearKernel greenBareCoulomb
  rw [MeasureTheory.convolution_def, one_div]
  congr 1
  rw [← integral_sub_left_eq_self (fun z => η z / ‖y - z‖) volume y]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [div_eq_inv_mul]

/-! ## Lattice translates and the projection -/

private theorem fromCoord_add_aux (S : Lattice) (a b : Fin 3 → ℝ) :
    fromCoord S (a + b) = fromCoord S a + fromCoord S b := by
  simp only [fromCoord, Matrix.mulVec_add]
  rfl

private theorem greenProjection_eq_toCell (S : Lattice) (x : Phys) :
    greenProjection S x = toCell (toCoord S x) := rfl

private theorem greenProjection_zero_aux (S : Lattice) : greenProjection S 0 = 0 := by
  rw [greenProjection_eq_toCell]
  funext i
  simp [toCell, toCoord, Matrix.mulVec, dotProduct]

private theorem greenProjection_fromCoord (S : Lattice) (y : Fin 3 → ℝ) :
    greenProjection S (fromCoord S y) = toCell y := by
  rw [greenProjection_eq_toCell, toCoord_fromCoord]

/-- The projection to the torus is onto (private: `PhysicalBoundary.greenProjection_surjective`
is the public copy, in a module this one does not import). -/
private theorem greenProjection_surjective_aux (S : Lattice) :
    Function.Surjective (greenProjection S) := by
  intro θ
  obtain ⟨y, rfl⟩ := toCell_surjective θ
  exact ⟨fromCoord S y, greenProjection_fromCoord S y⟩

private theorem greenProjection_add_latticeVector (S : Lattice) (y : Phys) (m : Fin 3 → ℤ) :
    greenProjection S (y + greenLatticeVector S m) = greenProjection S y := by
  rw [← fromCoord_toCoord S y, greenLatticeVector, ← fromCoord_add_aux, greenProjection_fromCoord,
    greenProjection_fromCoord]
  exact toCell_add_int _ m

private theorem greenLatticeVector_zero_aux (S : Lattice) : greenLatticeVector S 0 = 0 := by
  ext i
  simp [greenLatticeVector, fromCoord, Matrix.mulVec, dotProduct]

/-- A lift of an off-pole torus point is never a lattice vector away from the origin. -/
private theorem add_latticeVector_ne_zero (S : Lattice) {x : Phys} (hx : greenProjection S x ≠ 0)
    (m : Fin 3 → ℤ) : x + greenLatticeVector S m ≠ 0 := by
  intro h
  apply hx
  rw [← greenProjection_add_latticeVector S x m, h, greenProjection_zero_aux]

/-- The tile periodization at a projected point is the sum of the lattice translates. -/
theorem greenPeriodize_greenProjection (S : Lattice) (K : Phys → ℝ) (y : Phys) :
    greenPeriodize S K (greenProjection S y) =
      ∑' m : Fin 3 → ℤ, K (y + greenLatticeVector S m) := by
  rw [greenPeriodize_eq_periodizedSmear, greenProjection_eq_toCell, periodizedSmear_toCell]
  refine tsum_congr fun m => ?_
  change K (fromCoord S (toCoord S y + fun i => (m i : ℝ))) = K (y + fromCoord S fun i => (m i : ℝ))
  rw [fromCoord_add_aux, fromCoord_toCoord]

/-- Only finitely many lattice translates of a point come within distance `R` of the origin. -/
private theorem exists_finset_far (S : Lattice) (x₀ : Phys) (R : ℝ) :
    ∃ F : Finset (Fin 3 → ℤ), ∀ m ∉ F, R < ‖x₀ + greenLatticeVector S m‖ := by
  have hfin := translates_finite S (toCoord S x₀) R
  refine ⟨hfin.toFinset, fun m hm => ?_⟩
  have h : ¬ ‖fromCoord S (toCoord S x₀ + fun i => (m i : ℝ))‖ ≤ R :=
    fun h => hm (hfin.mem_toFinset.mpr h)
  rw [not_le, fromCoord_add_aux, fromCoord_toCoord] at h
  exact h

/-! ## Periodization near a point -/

/-- **Local finite form of the periodization.** If `K` vanishes outside the ball of radius `b`, then
near any lift `x₀` the periodization is the finite sum of the translates over one finite set `F`;
outside `F` the kernel vanishes on the unit ball about the translate. -/
theorem greenPeriodize_eventually_eq_sum (S : Lattice) {K : Phys → ℝ} {b : ℝ}
    (hK : ∀ w, b ≤ ‖w‖ → K w = 0) (x₀ : Phys) :
    ∃ F : Finset (Fin 3 → ℤ),
      (∀ m ∉ F, ∀ w ∈ ball (x₀ + greenLatticeVector S m) 1, K w = 0) ∧
      ∀ v ∈ ball (0 : Phys) 1, greenPeriodize S K (greenProjection S (x₀ + v)) =
        ∑ m ∈ F, K (x₀ + v + greenLatticeVector S m) := by
  obtain ⟨F, hF⟩ := exists_finset_far S x₀ (b + 1)
  have hvan : ∀ m ∉ F, ∀ w ∈ ball (x₀ + greenLatticeVector S m) 1, K w = 0 := by
    intro m hm w hw
    apply hK
    have h1 := hF m hm
    have h2 : ‖x₀ + greenLatticeVector S m‖ ≤ ‖w‖ + ‖w - (x₀ + greenLatticeVector S m)‖ := by
      have := norm_sub_le w (w - (x₀ + greenLatticeVector S m))
      rwa [sub_sub_cancel] at this
    rw [mem_ball, dist_eq_norm] at hw
    linarith
  refine ⟨F, hvan, fun v hv => ?_⟩
  rw [greenPeriodize_greenProjection]
  refine tsum_eq_sum fun m hm => hvan m hm _ ?_
  rw [mem_ball, dist_eq_norm, add_right_comm, add_sub_cancel_left]
  simpa using hv

/-- **Continuity off the pole.** The periodization of a kernel of bounded support that is
continuous off the origin is continuous at every `θ ≠ 0`. -/
theorem greenPeriodize_continuousAt (S : Lattice) {K : Phys → ℝ} {b : ℝ}
    (hK : ∀ w, b ≤ ‖w‖ → K w = 0) (hc : ∀ w, w ≠ 0 → ContinuousAt K w) {θ : Cell}
    (hθ : θ ≠ 0) : ContinuousAt (greenPeriodize S K) θ := by
  obtain ⟨x₀, rfl⟩ := greenProjection_surjective_aux S θ
  obtain ⟨F, -, hsum⟩ := greenPeriodize_eventually_eq_sum S hK x₀
  let h : Phys → Cell := fun v => greenProjection S (x₀ + v)
  have hopen : IsOpenMap h :=
    (greenProjection_openQuotient S).isOpenMap.comp (Homeomorph.addLeft x₀).isOpenMap
  have h0 : h 0 = greenProjection S x₀ := by simp only [h, add_zero]
  have hloc : (greenPeriodize S K ∘ h) =ᶠ[𝓝 0]
      fun v => ∑ m ∈ F, K (x₀ + v + greenLatticeVector S m) := by
    filter_upwards [ball_mem_nhds (0 : Phys) one_pos] with v hv using hsum v hv
  have hcs : ContinuousAt (fun v => ∑ m ∈ F, K (x₀ + v + greenLatticeVector S m)) 0 := by
    refine tendsto_finsetSum F fun m _ => ?_
    have hm := hc _ (add_latticeVector_ne_zero S hθ m)
    have hmap : ContinuousAt (fun v : Phys => x₀ + v + greenLatticeVector S m) 0 :=
      ((continuous_const.add continuous_id).add continuous_const).continuousAt
    rw [← add_zero x₀] at hm
    exact ContinuousAt.comp (f := fun v : Phys => x₀ + v + greenLatticeVector S m) hm hmap
  have hcomp : ContinuousAt (greenPeriodize S K ∘ h) 0 := hcs.congr hloc.symm
  have ht : Tendsto (greenPeriodize S K) (map h (𝓝 0)) (𝓝 (greenPeriodize S K (h 0))) := hcomp
  rw [h0] at ht
  exact ht.mono_left (h0 ▸ hopen.nhds_le 0)

/-- Continuity on the punctured torus. -/
theorem greenPeriodize_continuousOn (S : Lattice) {K : Phys → ℝ} {b : ℝ}
    (hK : ∀ w, b ≤ ‖w‖ → K w = 0) (hc : ∀ w, w ≠ 0 → ContinuousAt K w) :
    ContinuousOn (greenPeriodize S K) ({0}ᶜ : Set Cell) :=
  fun _ hθ => (greenPeriodize_continuousAt S hK hc hθ).continuousWithinAt

/-- The periodization composed with a tag displacement, written at a lift `x₀` of `θ`. -/
private theorem greenPeriodize_translate_eq (S : Lattice) (K : Phys → ℝ) (x₀ : Phys) :
    (fun v : Phys => greenPeriodize S K (greenProjection S x₀ + greenProjection S v)) =
      fun v => greenPeriodize S K (greenProjection S (x₀ + v)) := by
  funext v
  rw [greenProjection_add]

/-- A kernel that vanishes on a ball has zero derivative at its centre. -/
private theorem fderiv_eq_zero_of_ball {K : Phys → ℝ} {w : Phys} {r : ℝ} (hr : 0 < r)
    (h : ∀ w' ∈ ball w r, K w' = 0) : fderiv ℝ K w = 0 := by
  have he : K =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
    filter_upwards [ball_mem_nhds w hr] with w' hw' using h w' hw'
  rw [he.fderiv_eq, fderiv_const_apply]

/-- The derivative of the finite translate sum at `v = 0`. -/
private theorem greenPeriodize_translate_hasFDerivAt_sum (S : Lattice) {K : Phys → ℝ} {b : ℝ}
    (hK : ∀ w, b ≤ ‖w‖ → K w = 0) (hd : ∀ w, w ≠ 0 → DifferentiableAt ℝ K w) {x₀ : Phys}
    (hx₀ : greenProjection S x₀ ≠ 0) :
    ∃ F : Finset (Fin 3 → ℤ),
      (∀ m ∉ F, ∀ w ∈ ball (x₀ + greenLatticeVector S m) 1, K w = 0) ∧
      HasFDerivAt (fun v : Phys => greenPeriodize S K (greenProjection S x₀ + greenProjection S v))
        (∑ m ∈ F, fderiv ℝ K (x₀ + greenLatticeVector S m)) 0 := by
  obtain ⟨F, hvan, hsum⟩ := greenPeriodize_eventually_eq_sum S hK x₀
  refine ⟨F, hvan, ?_⟩
  rw [greenPeriodize_translate_eq]
  have hloc : (fun v => greenPeriodize S K (greenProjection S (x₀ + v))) =ᶠ[𝓝 0]
      fun v => ∑ m ∈ F, K (x₀ + v + greenLatticeVector S m) := by
    filter_upwards [ball_mem_nhds (0 : Phys) one_pos] with v hv using hsum v hv
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hloc
  have hterm (m : Fin 3 → ℤ) : HasFDerivAt (fun v : Phys => K (x₀ + v + greenLatticeVector S m))
      (fderiv ℝ K (x₀ + greenLatticeVector S m)) 0 := by
    have hK' := (hd _ (add_latticeVector_ne_zero S hx₀ m)).hasFDerivAt
    have hmap : HasFDerivAt (fun v : Phys => x₀ + v + greenLatticeVector S m)
        (ContinuousLinearMap.id ℝ Phys) 0 :=
      ((hasFDerivAt_id (0 : Phys)).const_add x₀).add_const _
    rw [← add_zero x₀] at hK'
    have hc := HasFDerivAt.comp (f := fun v : Phys => x₀ + v + greenLatticeVector S m) (0 : Phys)
      hK' hmap
    rw [ContinuousLinearMap.comp_id, add_zero] at hc
    exact hc
  exact HasFDerivAt.fun_sum fun m _ => hterm m

/-- **Differentiability of a periodized kernel in the tag displacement.** If `K` vanishes outside a
ball and is differentiable off the origin, then for `θ ≠ 0` the map
`v ↦ greenPeriodize S K (θ + greenProjection S v)` is differentiable at `0`. -/
theorem greenPeriodize_translate_differentiable (S : Lattice) {K : Phys → ℝ} {b : ℝ}
    (hK : ∀ w, b ≤ ‖w‖ → K w = 0) (hd : ∀ w, w ≠ 0 → DifferentiableAt ℝ K w) {θ : Cell}
    (hθ : θ ≠ 0) :
    DifferentiableAt ℝ (fun v : Phys => greenPeriodize S K (θ + greenProjection S v)) 0 := by
  obtain ⟨x₀, rfl⟩ := greenProjection_surjective_aux S θ
  obtain ⟨F, -, hF⟩ := greenPeriodize_translate_hasFDerivAt_sum S hK hd hθ
  exact hF.differentiableAt

/-- **The derivative of a periodized kernel in the tag displacement** is the periodization of the
derivative: `∂_u [greenPeriodize S K (θ + π v)]_{v=0} = greenPeriodize S (∂_u K) θ`. -/
theorem greenPeriodize_translate_fderiv (S : Lattice) {K : Phys → ℝ} {b : ℝ}
    (hK : ∀ w, b ≤ ‖w‖ → K w = 0) (hd : ∀ w, w ≠ 0 → DifferentiableAt ℝ K w) {θ : Cell}
    (hθ : θ ≠ 0) (u : Phys) :
    fderiv ℝ (fun v : Phys => greenPeriodize S K (θ + greenProjection S v)) 0 u =
      greenPeriodize S (fun w => fderiv ℝ K w u) θ := by
  obtain ⟨x₀, rfl⟩ := greenProjection_surjective_aux S θ
  obtain ⟨F, hvan, hF⟩ := greenPeriodize_translate_hasFDerivAt_sum S hK hd hθ
  rw [hF.fderiv, greenPeriodize_greenProjection, sum_apply]
  refine (tsum_eq_sum fun m hm => ?_).symm
  rw [fderiv_eq_zero_of_ball one_pos (hvan m hm), zero_apply]

/-- The lattice translates of a point of the injectivity ball other than itself lie outside the
ball. -/
private theorem norm_add_latticeVector_gt (S : Lattice) {x : Phys}
    (hx : ‖x‖ < greenInjectivityRadius S) {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    greenInjectivityRadius S < ‖x + greenLatticeVector S m‖ := by
  have h1 := (greenInjectivityRadius_spec S).2.2 m hm
  have h2 : ‖greenLatticeVector S m‖ ≤ ‖x + greenLatticeVector S m‖ + ‖x‖ := by
    have := norm_sub_le (x + greenLatticeVector S m) x
    rwa [add_sub_cancel_left] at this
  linarith

/-- **The periodization at a chart point.** If `K` vanishes outside the injectivity ball and
`‖x‖` is smaller than the injectivity radius, the periodization at the projection of `x` is
`K x`. -/
theorem greenPeriodize_greenProjection_chart (S : Lattice) {K : Phys → ℝ}
    (hK : ∀ w, greenInjectivityRadius S < ‖w‖ → K w = 0) {x : Phys}
    (hx : ‖x‖ < greenInjectivityRadius S) :
    greenPeriodize S K (greenProjection S x) = K x := by
  rw [greenPeriodize_greenProjection, tsum_eq_single 0 fun m hm =>
    hK _ (norm_add_latticeVector_gt S hx hm), greenLatticeVector_zero_aux, add_zero]

/-! ## The smear identity for a periodic Green function -/

/-- The point-split right side is continuous off the pole. -/
private theorem pointSplit_continuousOn {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    {b : ℝ} {η : Phys → ℝ} (hη : GreenSmear b η) :
    ContinuousOn (fun θ => smearPotential S G η θ + greenPeriodize S (pointShort η) θ -
      pointShortMass η / S.vol) ({0}ᶜ : Set Cell) := by
  have hU : Continuous (smearPotential S G η) :=
    greenPhysicalConvolution_continuous S hG.1
      (greenPeriodize_continuous S hη.smooth hη.hasCompactSupport')
  have hW : ContinuousOn (greenPeriodize S (pointShort η)) ({0}ᶜ : Set Cell) := by
    refine greenPeriodize_continuousOn S (b := b)
      (fun w hw => pointShort_zero_outside newtonEnclosedMassLaw hη hw) fun w hw => ?_
    have h1 : ContinuousAt greenBareCoulomb w :=
      continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw)
    exact h1.sub (bare_smear_smooth hη).continuous.continuousAt
  exact (hU.continuousOn.add hW).sub continuousOn_const

/-- **(S1) for the Green kernel.** For a periodic Green function `G`, any local
representative `Ĝ`, a smooth radial smear `η` and every `θ ≠ 0`:
`smearPotential S G η θ =
  Ĝ.value θ - greenPeriodize S (smearKernel η) θ + pointShortMass η / S.vol`. -/
theorem green_smear (S : Lattice) (G : Cell → ℝ) (hG : IsPeriodicGreen S G)
    (Ĝ : GreenLocalRepresentative S G) (b : ℝ) (η : Phys → ℝ) (hη : GreenSmear b η) (θ : Cell)
    (hθ : θ ≠ 0) :
    smearPotential S G η θ =
      Ĝ.value θ - greenPeriodize S (smearKernel η) θ + pointShortMass η / S.vol := by
  have hae : Ĝ.value =ᵐ[μcell] fun θ => smearPotential S G η θ +
      greenPeriodize S (pointShort η) θ - pointShortMass η / S.vol :=
    Ĝ.ae_eq.trans (green_point_split newtonEnclosedMassLaw euclidean_newton_poisson hη hG)
  have heq := μcell.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) isClosed_singleton.isOpen_compl
    Ĝ.continuous (pointSplit_continuousOn hG hη) hθ
  rw [← pointShort_eq_smearKernel_aux]
  simp only at heq
  linarith

/-! ## The canonical representative of a ground ensemble -/

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The canonical off-pole representative of the Green kernel of the ensemble: the `value` of
the library's `GreenLocalRepresentative` (continuous off the pole, smooth lift, unique off the
pole by `GreenLocalRepresentative.unique`). -/
def GroundCell.greenRep (E : GroundCell M l hl) : Cell → ℝ :=
  (green_local_regular green_euclidean_regularity E.cell.green_eq).some.value

theorem GroundCell.greenRep_ae_eq (E : GroundCell M l hl) :
    E.greenRep =ᵐ[μcell] E.cell.green :=
  (green_local_regular green_euclidean_regularity E.cell.green_eq).some.ae_eq

/-- `E.greenRep` is the `value` of a local representative of `E.cell.green`. -/
theorem GroundCell.exists_greenLocalRepresentative (E : GroundCell M l hl) :
    ∃ g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green, g.value = E.greenRep :=
  ⟨_, rfl⟩

/-- **The smear identity for the ensemble kernel**, with the canonical representative. -/
theorem GroundCell.green_smear (E : GroundCell M l hl) {b : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear b η) {θ : Cell} (hθ : θ ≠ 0) :
    smearPotential (Λ.supercell l hl) E.cell.green η θ =
      E.greenRep θ - greenPeriodize (Λ.supercell l hl) (smearKernel η) θ +
        pointShortMass η / (Λ.supercell l hl).vol :=
  ThermalCrystals.Ground.green_smear _ _ E.cell.green_eq
    (green_local_regular green_euclidean_regularity E.cell.green_eq).some b η hη θ hθ

/-- The periodic lift of `E.greenRep` is smooth off the lattice. -/
theorem GroundCell.greenRep_lift_contDiffOn (E : GroundCell M l hl) :
    ContDiffOn ℝ ∞ ((Λ.supercell l hl).lift E.greenRep) (greenOffPole (Λ.supercell l hl)) :=
  (green_local_regular green_euclidean_regularity E.cell.green_eq).some.smooth

/-- **Near-pole expansion of `E.greenRep`.** Inside the injectivity ball, off the origin, the lift
of `E.greenRep` is `‖x‖⁻¹ + h x + (2π/(3 vol)) ‖x‖²` with `h` smooth and harmonic on the ball. -/
theorem GroundCell.greenRep_expansion (E : GroundCell M l hl) :
    ∃ h : Phys → ℝ,
      ContDiffOn ℝ ∞ h (ball 0 (greenInjectivityRadius (Λ.supercell l hl))) ∧
      (∀ x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)), Δ h x = 0) ∧
      ∀ x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)), x ≠ 0 →
        (Λ.supercell l hl).lift E.greenRep x =
          ‖x‖⁻¹ + h x + (2 * Real.pi / (3 * (Λ.supercell l hl).vol)) * ‖x‖ ^ 2 := by
  let g := (green_local_regular green_euclidean_regularity E.cell.green_eq).some
  exact ⟨g.harmonicPart, g.harmonicSmooth, g.harmonic, g.expansion⟩

/-- **Smoothness in the tag displacement.** For `θ ≠ 0` the map
`v ↦ E.greenRep (θ + greenProjection S v)` is `C^∞` at `v = 0`. (At a lift `x₀` of `θ` it is
`v ↦ S.lift E.greenRep (x₀ + v)`; see `GroundCell.greenRep_translate_hasFDerivAt`.) -/
theorem GroundCell.greenRep_translate_contDiffAt (E : GroundCell M l hl) {θ : Cell} (hθ : θ ≠ 0) :
    ContDiffAt ℝ ∞ (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0 := by
  obtain ⟨x₀, rfl⟩ := greenProjection_surjective_aux (Λ.supercell l hl) θ
  have hopen : IsOpen (greenOffPole (Λ.supercell l hl)) :=
    isClosed_singleton.isOpen_compl.preimage
      (greenProjection_openQuotient (Λ.supercell l hl)).continuous
  have hs := (E.greenRep_lift_contDiffOn).contDiffAt (hopen.mem_nhds hθ)
  have he : (fun v : Phys => E.greenRep (greenProjection (Λ.supercell l hl) x₀ +
      greenProjection (Λ.supercell l hl) v)) =
      fun v => (Λ.supercell l hl).lift E.greenRep (x₀ + v) := by
    funext v
    rw [← greenProjection_add]
    rfl
  rw [he]
  exact ContDiffAt.comp (g := (Λ.supercell l hl).lift E.greenRep) (0 : Phys)
    (by simpa using hs) (contDiffAt_const.add contDiffAt_id)

/-- The tag displacement map is differentiable at `0` off the pole. -/
theorem GroundCell.greenRep_translate_differentiableAt (E : GroundCell M l hl) {θ : Cell}
    (hθ : θ ≠ 0) :
    DifferentiableAt ℝ (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v)) 0 :=
  (E.greenRep_translate_contDiffAt hθ).differentiableAt (by simp)

/-- The derivative in the tag displacement is the derivative of the lift at any lift `x₀` of
`θ ≠ 0`. -/
theorem GroundCell.greenRep_translate_hasFDerivAt (E : GroundCell M l hl) {θ : Cell} (hθ : θ ≠ 0)
    {x₀ : Phys} (hx₀ : greenProjection (Λ.supercell l hl) x₀ = θ) :
    HasFDerivAt (fun v : Phys => E.greenRep (θ + greenProjection (Λ.supercell l hl) v))
      (fderiv ℝ ((Λ.supercell l hl).lift E.greenRep) x₀) 0 := by
  subst hx₀
  have hopen : IsOpen (greenOffPole (Λ.supercell l hl)) :=
    isClosed_singleton.isOpen_compl.preimage
      (greenProjection_openQuotient (Λ.supercell l hl)).continuous
  have hs := ((E.greenRep_lift_contDiffOn).contDiffAt (hopen.mem_nhds hθ)).differentiableAt
    (by simp)
  have he : (fun v : Phys => E.greenRep (greenProjection (Λ.supercell l hl) x₀ +
      greenProjection (Λ.supercell l hl) v)) =
      fun v => (Λ.supercell l hl).lift E.greenRep (x₀ + v) := by
    funext v
    rw [← greenProjection_add]
    rfl
  rw [he]
  have hmap : HasFDerivAt (fun v : Phys => x₀ + v) (ContinuousLinearMap.id ℝ Phys) 0 :=
    (hasFDerivAt_id (0 : Phys)).const_add x₀
  have hs' := hs.hasFDerivAt
  rw [← add_zero x₀] at hs'
  have hc := HasFDerivAt.comp (f := fun v : Phys => x₀ + v) (0 : Phys) hs' hmap
  rw [ContinuousLinearMap.comp_id, add_zero] at hc
  exact hc

end Cell

end ThermalCrystals.Ground

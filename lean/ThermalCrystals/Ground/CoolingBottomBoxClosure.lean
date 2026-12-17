import ThermalCrystals.Ground.CoolingBottomBoxGradient
import ThermalCrystals.Ground.GroundWard

/-!
# The cooling chain of a fixed positive target, without a hypothesis

`CoolingBottomBoxGradient A n` is the one hypothesis of the chain

`FixedTargetCoolingBound ⇐ CoolingOrbitalBounds ⇐ CoolingGroundBounds ⇐ CoolingHolderBounds
  ⇐ CoolingBottomBoxGradient`.

It asks, uniformly at large inverse temperature, in the potential and in the Bloch
representation of the target `n`, for an essential upper bound and an `L⁶` gradient bound of
the bottom orbital at `Γ`.

* `coolingBottomBoxGradient`: the input holds for every continuous `H²` target with a positive
  floor. The upper bound is `cooling_bottom_upper`, the floor is `cooling_bottom_floor`, and
  the gradient bound in the resulting box is `cooling_bottom_gradient`.
* `fixedTargetCoolingBound`, `fixedTargetCoolingBound_row`: the cooling bound, the second in
  the shape of the premise `hcool` of `zero_temperature_limit_physical_of_ground_estimates`.
* The closing `example` is that row without its cooling premise.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ThermalCrystals.Ground
open ContinuumTarget

/-- **The bottom orbital of a positive target has a cooling-uniform box and gradient bound.**
For a continuous target with a positive floor and a square-integrable Laplacian, every bottom
orbital `g = |φ_i(0)|` of every exact zero-gauge representation at `β ≥ β₀` satisfies
`g ≤ U` almost everywhere and `‖∇g‖_{L⁶} ≤ W`, with `β₀`, `U`, `W` depending on the lattice and
the target only. -/
theorem coolingBottomBoxGradient (A : Lattice) {n g₀ : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g₀)
    (hg₀ : MemLp g₀ 2 μcell) : CoolingBottomBoxGradient A n := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hn.continuousOn
  have box (x : Cell) : m ≤ n x ∧ n x ≤ n x₀ := ⟨floor x, hx₀ (mem_univ x)⟩
  have hK : eLpNorm g₀ 2 μcell ≤ ENNReal.ofReal (eLpNorm g₀ 2 μcell).toReal := by
    rw [ENNReal.ofReal_toReal hg₀.ne]
  obtain ⟨β₀, hβ₀, U, hU, up⟩ := cooling_bottom_upper A hn hm floor lap hg₀
  obtain ⟨_, _, a, ha, fl⟩ := cooling_bottom_floor A (M := n x₀)
    (K := (eLpNorm g₀ 2 μcell).toReal) hβ₀ hm
  have hd : 0 < a^2 := by positivity
  have hb : 0 < max (U^2) (a^2) := hd.trans_le (le_max_right _ _)
  obtain ⟨W, hW, gr⟩ := cooling_bottom_gradient A hn hm floor lap hg₀ hβ₀ hd hb
  refine ⟨β₀, hβ₀, U, hU, W, hW, fun {β} hβ v B i g hgid heig hdiam => ?_⟩
  have hup := up hβ v B i g hgid heig hdiam
  have hfl := (fl hβ v lap box hK B i g hgid heig hdiam).2
  have hpos : ∀ x, 0 ≤ g x := fun x => by rw [hgid]; exact norm_nonneg _
  refine ⟨hup, gr hβ v B i g hgid heig hdiam ?_⟩
  filter_upwards [hfl, hup] with x h1 h2
  exact ⟨pow_le_pow_left₀ ha.le h1 2,
    (pow_le_pow_left₀ (hpos x) h2 2).trans (le_max_left _ _)⟩

/-- **Fixed-target cooling bound.** Along the cooling of a continuous target with a positive
floor and a square-integrable Laplacian `g`, the exact potentials are bounded in `L²` and
their distance to `g / (4 n)` is bounded in `L³`. -/
theorem fixedTargetCoolingBound (A : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    (hfloor : ∃ c > (0 : ℝ), ∀ x, c ≤ n x) (lap : IsLaplacian A n g) (hg : MemLp g 2 μcell) :
    FixedTargetCoolingBound A n g := by
  obtain ⟨c, hc, hcn⟩ := hfloor
  exact fixedTargetCoolingBound_of_orbital_bounds A hn hc hcn lap hg
    (coolingOrbitalBounds_of_ground_bounds A hn hc hcn lap hg
      (coolingGroundBounds_of_holder_bounds A
        (coolingHolderBounds_of_box_gradient A hn hc hcn lap hg
          (coolingBottomBoxGradient A hn hc hcn lap hg))))

/-- The cooling bound in the shape of the premise `hcool` of
`zero_temperature_limit_physical_of_ground_estimates`. Neither the `W^{2,2}` premise nor the
mass identity of that shape is used. -/
theorem fixedTargetCoolingBound_row (Λ : Lattice) (q : ℝ) :
    ∀ n : Cell → ℝ, Continuous n → InW2p Λ 2 n →
      (∃ c > (0 : ℝ), ∀ x, c ≤ n x) → Λ.vol * (∫ x, n x ∂μcell) = q →
      ∀ g, IsLaplacian Λ n g → MemLp g 2 μcell → FixedTargetCoolingBound Λ n g :=
  fun _ hn _ hfloor _ _ lap hg => fixedTargetCoolingBound Λ hn hfloor lap hg

/-- The zero-temperature statement `zero_temperature_limit_physical_of_ground_estimates` without its
cooling premise. -/
example {Λ : Lattice} (M : NeutralMotif Λ)
    (G : GroundSequence M) (ν : Measure Cell) [IsFiniteMeasure ν] (hconv : G.Converges ν)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    (hcontact : GroundContact M)
    (moment : GroundCountExpMoment M) (transfer : GroundTaggedShellTransfer M)
    {green : Cell → ℝ} (hgreen : IsPeriodicGreen Λ green)
    (hward : GroundSignedWardEstimates M (PhysicalBoundary.nuclear Λ M green)) :
    ∃ (n v : Cell → ℝ) (μ : ℝ) (O : GroundOccupation Λ v μ M.q),
      Continuous n ∧ InW2p Λ 2 n ∧ Λ.vol * (∫ x, n x ∂μcell) = M.q ∧
      (∀ f : C(Cell, ℝ), Λ.vol * (∫ x, f x * n x ∂μcell) = ∫ x, f x ∂ν) ∧
      TendstoUniformly G.density n atTop ∧ (∃ c > (0 : ℝ), ∀ x, c ≤ n x) ∧
      O.density =ᵐ[μcell] n ∧ Kato Λ v ∧
      MemLp (fun x => v x + PhysicalBoundary.nuclear Λ M green x) 3 μcell ∧
      WeakCellL3 v ∧
      (∀ {w μ'}, (W : GroundOccupation Λ w μ' M.q) → Kato Λ w →
        W.density =ᵐ[μcell] n → ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c) ∧
      ¬ ∃ (w : Cell → ℝ) (μ' : ℝ) (W : GroundOccupation Λ w μ' M.q),
        MemLp w 3 μcell ∧ W.density =ᵐ[μcell] n :=
  zero_temperature_limit_physical_of_ground_estimates M G ν hconv hInput hcontact moment
    transfer hgreen (fixedTargetCoolingBound_row Λ M.q) hward

end ThermalCrystals.Ground

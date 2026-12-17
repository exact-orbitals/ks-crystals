import ThermalCrystals.Ground.G2TopTaylorSplit
import ThermalCrystals.Ground.G1ReceiverRayRow
import ThermalCrystals.Ground.G1ReceiverEulerShell
import ThermalCrystals.Ground.AngularHardy

/-! # The extra Taylor order in the upper source -/

noncomputable section
open Set Metric
open scoped ContDiff Topology

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q*l^3-2

/-- On the cleared chart the order-m normalized Euler input is exactly
the Cartesian subtraction in the depth-zero output multiplier. The
identity holds for the whole function of x, including x = 0. -/
theorem g2_top_remainder_symbol (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ T D : ℝ} (hT : 0 < T)
    (fit : ‖toCoordCLM Λ‖ * (T + ρ) < 2 * (δ / 2))
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖)
    (clear : T + ρ ≤ D) (inj : max T ρ < greenInjectivityRadius S)
    (y : Phys) {V : Set Phys} (hV : IsOpen V)
    (hL : ContDiffOn ℝ ∞ ((Λ.supercell l hl).lift g.value) V)
    (hxy : ∀ x ∈ ball (0 : Phys) T, R-c+y-x ∈ V) (m : ℕ) (p : ColumnIndex' ncol) :
    let b := fun x => E.firstTagSymbol hN g c R (δ/2) x y
    let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) ((8*δ)/(l:ℝ)) ncol
    let F := E.twoHoleFieldSymbol η c R Z ζ o
    let B := fun x => E.g1ReceiverCartesianSymbol g η c R Z ζ o δ 0 m [] y x p
    ContDiffOn ℝ ∞ B (ball 0 T) ∧
      ∀ x, B x = j p * (g1CartesianRemainder b m x p / F p) := by
  intro b j F B
  let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) ncol
  let U := ball (0 : Phys) T
  let N (x : Phys) := twoHoleOneTagIncrement M l hl g (cellPoint S c) x p.2.2.2
  have h0 : (0 : Phys) ∈ U := mem_ball_self hT
  have hU : IsOpen U := isOpen_ball
  have hn : M.q*l^3 = ncol + 2 := (Nat.sub_add_cancel hN).symm
  have hNreg (hp : p ∈ A) : ContDiffOn ℝ ∞ N U :=
    (((normingRegularTag_smooth M l hl E.cell.green_eq η hη (cellPoint S c) p.2.2.2).sub
      contDiff_const).contDiffOn).congr
      (g1_oneTag_eq_regular_on_support_holds M l hl E.cell.green_eq g η hη hn c R
        hT fit sep clear inj p hp)
  have hb : ContDiffOn ℝ ∞ (fun x => b x p) U := by
    by_cases hp : p ∈ A
    · have hP : ContDiffOn ℝ ∞ (pairTaylorFn ((Λ.supercell l hl).lift g.value) (R-c+y)) U :=
        (hL.comp (contDiffOn_const.sub contDiffOn_id) hxy).sub contDiffOn_const
      refine ((hNreg hp).add hP).congr ?_
      intro x _
      change A.indicator (fun q => E.twoHoleFirstTagIncrement hN g c R x y q.2.2.2) p = _
      rw [indicator_of_mem hp, E.twoHoleFirstTagIncrement_eq_bSource, firstTag_pair_eq] <;> rfl
    · exact (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Phys => (0:ℝ)) U).congr
        (fun _ _ => indicator_of_notMem hp _)
  have he (x : Phys) : B x = j p * (g1CartesianRemainder b m x p / F p) := by
    let u := ‖x‖⁻¹ • x
    have hu : ‖x‖ • u = x := by
      by_cases hx : x = 0
      · simp [u,hx]
      · simp only [u,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    have hr := g1_cartesianRemainder_ray_holds b hU h0 p hb m ‖x‖ u
    rw [hu] at hr
    rw [hr]
    by_cases hp : p ∈ A
    · have hN₀ : ContDiffAt ℝ ∞ (fun t : ℝ => N (t • u)) 0 := by
        have hpath : ContDiffAt ℝ ∞ (fun t : ℝ => t • u) (0 : ℝ) :=
          contDiffAt_id.smul contDiffAt_const
        exact ContDiffAt.fun_comp (f := fun t : ℝ => t • u) (g := N) (0 : ℝ)
          ((hNreg hp).contDiffAt (hU.mem_nhds (by simpa using h0))) hpath
      have hy : R-c+y ∈ V := by simpa only [sub_zero] using hxy 0 h0
      have h := E.g1_normalizedReceiverRayRow_zero_holds hN g η c R Z ζ o δ 0 m ‖x‖ u y p
        hV hL hy hN₀
      have h' : B x = j p / F p * (b x p - g1RayTaylor m (fun t => b (t • u) p) ‖x‖) := by
        have hu' : ‖x‖ • (‖x‖⁻¹ • x) = x := hu
        simpa only [B,g1ReceiverCartesianSymbol,u,j,F,b,pow_zero,div_one,hu'] using h
      rw [h']
      ring
    · have hz : (fun t : ℝ => b (t • u) p) = fun _ => 0 := funext fun _ => indicator_of_notMem hp _
      have hx : b x p = 0 := indicator_of_notMem hp _
      have hB : B x = 0 := by
        change _ * A.indicator _ p = 0
        rw [indicator_of_notMem hp, mul_zero]
      rw [hB,hz,hx]
      simp [g1RayTaylor]
  refine ⟨?_,he⟩
  have hrem : ContDiffOn ℝ ∞ (fun x => g1CartesianRemainder b m x p) U := by
    unfold g1CartesianRemainder
    refine hb.sub (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ι _ => ?_)
    exact (contDiff_peval (monoPoly ι)).contDiffOn.mul contDiffOn_const
  have hs : ContDiffOn ℝ ∞ (fun x => j p * (g1CartesianRemainder b m x p / F p)) U := by
    simp only [div_eq_mul_inv]
    exact contDiffOn_const.mul (hrem.mul contDiffOn_const)
  exact hs.congr (fun x _ => he x)

/-- The tail also gains one power. Its order-one subtraction is exactly
the original increment because the constant coefficient vanishes. -/
theorem g2_top_tail_subtraction (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green) (c R : Phys) (δ : ℝ) (y : Phys) :
    let b := fun x => E.firstTagSymbol hN g c R (δ/2) x y
    g1CartesianRemainder b 1 = b := by
  intro b
  have hz (p : ColumnIndex' ncol) : b 0 p = 0 := by
    simp [b,firstTagSymbol,twoHoleFirstTagIncrement]
  funext x p
  simp [g1CartesianRemainder,Finset.range_one,g1CartesianCoeff,iteratedFDeriv_zero_apply,hz]

end ThermalCrystals.Ground.GroundCell

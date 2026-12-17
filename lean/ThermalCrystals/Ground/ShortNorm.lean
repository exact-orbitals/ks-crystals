import ThermalCrystals.Ground.OriginReadLocal

/-! Norming survives passage to a retained Hessian row and three traces. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport AxisBootstrap

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

theorem retained_norming
    {green : T.TestGreen} {s ε U : ℝ} {b : Fin (2*T.q+1)} {i : Fin 3}
    {φ : ℕ → ℕ} {Ξ : ∀ n, T.TestColumn (φ n)}
    (hε : 0 < ε) (mono : StrictMono φ) (read : T.testRead green s ε U b i φ Ξ)
    {H : Fin 3 → Fin 3 → ℝ} {π : Fin 3 → ℂ}
    (row : H i = cfinalGDHessian (fun z => ‖z‖⁻¹) (c - R) i)
    (origin : ∀ j, Tendsto (fun n => inner ℂ (Ξ n)
      ((T.seq.ensemble (φ n)).twoHoleLeadingTrace (T.two (φ n)) c R Z (M.charge T.p.1) s T.q b j))
      atTop (𝓝 (π j))) :
    ε^2/8 ≤ (∑ j : Fin 3, (H i j : ℂ) * π j).re := by
  clear hε
  obtain ⟨A,lim,agree⟩ := cfinalGD_pairHessian_limit Λ c R T.pair.ne_centre.symm
  let Hn := fun (n : ℕ) (a j : Fin 3) =>
    if a = i then A (T.seq.size (φ n)) i j else H a j
  have sizes : Tendsto (fun n => T.seq.size (φ n)) atTop atTop :=
    T.seq.size_tendsto.comp mono.tendsto_atTop
  have conv (a j : Fin 3) : Tendsto (fun n => Hn n a j) atTop (𝓝 (H a j)) := by
    by_cases e : a = i
    · subst a
      simp only [Hn, if_pos rfl, row]
      exact ((continuous_id.matrix_elem i j).continuousAt.tendsto.comp lim).comp sizes
    · simp only [Hn, if_neg e]
      exact tendsto_const_nhds
  refine theoremJ_norming Hn (fun n j => inner ℂ (Ξ n)
    ((T.seq.ensemble (φ n)).twoHoleLeadingTrace (T.two (φ n)) c R Z
      (M.charge T.p.1) s T.q b j)) H π i ε conv origin ?_
  filter_upwards [read, sizes.eventually agree] with n hn he
  have det := hn.2
  rw [GroundCell.inner_twoHoleNormingVector] at det
  have eq := he (T.seq.size_pos (φ n)) (T.seq.ensemble (φ n)) (green (φ n))
  simp only [Hn, if_pos rfl, eq]
  exact det

end CFinalGDRetained
end ThermalCrystals.Ground

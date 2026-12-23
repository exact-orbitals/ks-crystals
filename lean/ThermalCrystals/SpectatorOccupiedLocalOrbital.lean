module

public import ThermalCrystals.SpectatorLocalOrbitalNet
public import ThermalCrystals.SpectatorLocalOrbitalHamiltonian

/-!
# A localized orbital with positive occupation

Finitely many smooth normalized orbitals of one spin, supported in a fixed ball and with bounded
kinetic operator, contain one with occupation at least `p > 0` in every Gibbs state. Here the
electrons with spin in the given set have a fixed positive mass per primitive cell. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff
namespace ThermalCrystals.Interacting
open Spectator Crowding

/-- In every supercell and every Gibbs state, one of finitely many translates of a fixed orbital,
with spin in `T`, has occupation at least `p`. The orbitals are normalized, their kinetic
operators are bounded by `K`, and they are supported in the ball of radius `R`. -/
theorem exists_uniform_localized_orbital {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0<β) (T : Finset (Fin 2)) {q₀ : ℝ} (hq : 0<q₀) :
    ∃ (u : Phys → ℝ) (hu : UnitBump u) (a : ℝ) (ha : 0<a) (P : Finset Phys) (p R K : ℝ),
      0<p ∧ ∀ l (hl : 1≤l) (B : GibbsCell M β l hl), q₀ ≤ (B.spinMeasure T).real univ → let S := Λ.supercell l hl
      ∃ s ∈ T, ∃ z ∈ P, let V := orbitalTranslate (localOrbital hu S ha) (greenProjection S z)
        let f := orbitalSpinLift S s V
        ‖f‖=1 ∧ p≤B.orbitalOccupation f ∧
        (∃ g : sectorMemH2 S (oneElectron S f), ‖kineticOrbital S f g‖ ≤ K) ∧
        (∀ θ, θ ∉ greenProjection S '' closedBall 0 R → V θ=0) ∧
        (∀ᵐ q ∂spaceSpinMeasure S, f q = if q.2=s then V q.1 else 0) := by
  classical
  obtain ⟨u,hu,a,ha,P,p,hp,clear,bank⟩ := exists_finite_orbital_family M hβ T hq
  let w := bumpRoot u a 0
  obtain ⟨smooth,compact,supp⟩ := compact_orbital_root_spec hu ha
  let K := localOrbitalGraphConst w
  have kin := exists_localOrbital_graph_bound smooth compact supp
  let R := (∑ z ∈ P, ‖z‖) + a
  refine ⟨u,hu,a,ha,P,p,R,K,hp,fun l hl B hm => ?_⟩
  let S := Λ.supercell l hl
  have hsr : a<greenInjectivityRadius S := by
    rw [window_supercell_injectivity]
    exact (show a<greenInjectivityRadius Λ by linarith).trans_le (le_mul_of_one_le_left (greenInjectivityRadius_spec Λ).1.le (by exact_mod_cast hl))
  obtain ⟨s,hs,z,hz,unit,occ⟩ := bank l hl B hm
  let U := orbitalTranslate (localOrbital hu S ha) (greenProjection S z)
  refine ⟨s,hs,z,hz,unit,occ,kin S hsr s (greenProjection S z),fun θ outside => ?_,?_⟩
  · change (periodizedSmear S w (greenProjection S z-θ):ℂ) = 0
    rcases cellWindow_common_lift hu S ha hsr.le 0 (greenProjection S z-θ) with zero | ⟨x,hx,hr,_⟩
    · exact_mod_cast (by simpa only [mul_one] using zero (fun _=>1) : periodizedSmear S w (greenProjection S z-θ)=0)
    · exfalso
      apply outside
      refine ⟨z-x,?_,?_⟩
      · have hs := Finset.single_le_sum (f:=fun y:Phys => ‖y‖) (fun i _ => norm_nonneg i) hz
        have hh : ‖x‖≤a := by simpa using hr.le
        exact mem_closedBall.mpr (by simpa only [dist_zero_right] using (norm_sub_le z x).trans (add_le_add hs hh))
      · have q := greenProjection_add S (z-x) x
        rw [sub_add_cancel] at q
        rw [hx] at q
        exact (eq_sub_of_add_eq q.symm).trans (sub_sub_cancel _ _)
  · filter_upwards [orbitalSpinLift_ae S s U] with q hq
    rw [hq]
    by_cases hs : q.2=s <;> simp [hs, U]; rfl

end ThermalCrystals.Interacting

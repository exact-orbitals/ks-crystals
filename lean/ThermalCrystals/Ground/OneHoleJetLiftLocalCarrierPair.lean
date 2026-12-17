import ThermalCrystals.Ground.OneHoleJetLiftLocalFormDifference
import ThermalCrystals.PhysicalSmearChoice

/-! # The physical coefficient on the entire shifted carrier

The prescribed smear clears the half gate. Extend the multiplier off that
support using a half-radius auxiliary smear, so the displaced pair formula
holds on the full quarter-width carrier. On the gate the two symbols
agree pointwise. The physical field, its weight and its centre are unchanged.
The radius and minimum shift work simultaneously at all derivative orders.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
open private form_lipschitz from ThermalCrystals.Ground.OneHoleJetLiftLocalFormDifference

theorem oneHole_carrier_pair_jets {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (θ : NeutralSmear) (hθ : GreenSmear (ρ/2) θ.profile) (s T : ℝ) (L : ℕ),
      0 < s ∧ s ≤ ρ_c ∧ s ≤ r_obs/4 ∧ 0 ≤ T ∧
      ∀ d : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ), T ≤ shift →
      ∀ Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift,
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let β := E.oneHoleIncrementRep θ hθ c
        (∀ x : Phys, ‖x‖ ≤ s → ∀ p : ColumnIndex (spectators M l),
          p ∈ oneHoleSupport z (δ / 2 / (l : ℝ)) (spectators M l) →
            β x p.2.2 = E.oneHoleIncrementRep η hη c x p.2.2) ∧
        ∀ u v : Q.Carrier, ∃ P : Phys → ℂ,
          ∀ x : Phys, ‖x‖ ≤ s →
          ContDiffAt ℝ ∞ P x ∧ ‖iteratedFDeriv ℝ d P x‖ ≤ D*(‖u‖*‖v‖) ∧
          inner ℂ (Q.evaluation u) (columnMult S (β x) (Q.evaluation v)) = P x - P 0 ∧
          ‖P x - P 0‖ ≤ (1/4:ℝ)*(‖u‖*‖v‖) := by
  have hρ := hη.radius_pos
  obtain ⟨θ,hθ⟩ := small_green_smear (half_pos hρ)
  have fit : ‖toCoordCLM Λ‖ * (r_obs/2 + 2*(ρ/2)) < 2*(δ/4) := by
    rw [show r_obs/2 + 2*(ρ/2) = (r_obs + 2*ρ)/2 by ring,← mul_div_assoc]
    linarith only [hfit]
  obtain ⟨L₁,aux⟩ := oneHole_lift_clear_increment_of_fit M c hc
    (δ := δ/4) θ hθ (half_pos hr) fit (by linarith only [hr,hρ,hclear])
  obtain ⟨L₂,orig⟩ := oneHole_lift_clear_increment_of_fit M c hc (δ := δ/2) η hη hr
    (by linarith only [hfit]) hclear
  obtain ⟨a,ha,C,hC,B,hB,L₀,jets⟩ := GroundCell.exists_oneHole_form_pair_derivatives
    M c (show 0 < δ/4 by positivity)
  obtain ⟨A,hA,first⟩ := jets 1
  let s := min (min ρ_c (r_obs/4)) (min a (1/(4*A+1)))
  have hs : 0 < s := lt_min (lt_min hc.radius_pos (by positivity)) (lt_min ha (by positivity))
  have sc : s ≤ ρ_c := (min_le_left _ _).trans (min_le_left _ _)
  have so : s ≤ r_obs/4 := (min_le_left _ _).trans (min_le_right _ _)
  have sa : s ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have small : A*s ≤ 1/4 := by
    have h : s ≤ 1/(4*A+1) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*A+1)).mp h,hs]
  refine ⟨θ,hθ,s,C+B,max L₀ (max L₁ L₂),hs,sc,so,add_nonneg hC hB,?_⟩
  intro d
  obtain ⟨D,hD,jet⟩ := jets d
  refine ⟨D,hD,?_⟩
  intro l hl hL E g shift hshift Q S z β
  obtain ⟨l₀,l₁,l₂⟩ : L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l := by simpa only [max_le_iff] using hL
  have clear (x : Phys) (hx : ‖x‖ ≤ s) := aux l hl l₁ E g x
    (by linarith only [hx,so,hr,hρ])
  constructor
  · intro x hx p hp
    have incl : δ / 4 / (l:ℝ) ≤ δ / 2 / (l:ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hδ]) (Nat.cast_nonneg _)
    have mem : p ∈ oneHoleSupport z (δ/4/(l:ℝ)) (spectators M l) :=
      fun i => (mul_le_mul_of_nonneg_left incl (by norm_num : (0:ℝ) ≤ 2)).trans (hp i)
    exact (clear x hx p mem).symm.trans
      (orig l hl l₂ E g x (by linarith only [hx,so,hr,hρ]) p hp)
  obtain ⟨nuc,pair⟩ := jet l hl l₀ E g
  obtain ⟨_,pair₁⟩ := first l hl l₀ E g
  have nuclear := abs_le.mp (nuc 0 (by simpa using ha.le)).1
  let t := shift + oneHoleNuclearPart M l hl g z 0
  have ct : C ≤ t := by unfold t; linarith only [nuclear.1,hshift]
  let ev := Q.evaluation
  have dom (u : Q.Carrier) : OneHoleFormDomain z (δ/4/(l:ℝ)) (ev u) := Q.evaluation_mem u
  let Z₀ := twoHoleSiteCharge M l hl z
  let q := fun f : Q.Carrier => E.oneHoleRegularForm g z Z₀ 0 (ev f) + C*‖ev f‖^2
  have sq (f : Q.Carrier) : Real.sqrt (q f) ≤ ‖f‖ := by
    have normsq : ‖f‖^2 = E.oneHoleRegularForm g z Z₀ 0 (ev f) + t*‖ev f‖^2 := by
      rw [← E.re_oneHoleShiftedFormPair g z _ t 0 (dom f),← Q.represents f f]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
    rw [← Real.sqrt_sq (norm_nonneg f)]
    apply Real.sqrt_le_sqrt
    rw [normsq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ct (sq_nonneg _))
  intro u v
  let P := fun j => E.oneHoleShiftedFormPair g z C j (ev u) (ev v)
  have prod := mul_le_mul (sq u) (sq v) (Real.sqrt_nonneg _) (norm_nonneg _)
  refine ⟨P,?_⟩
  intro x hx
  obtain ⟨sm,bd⟩ := pair _ _ (dom u) (dom v) x (hx.trans sa)
  refine ⟨sm,bd.trans (mul_le_mul_of_nonneg_left prod hD),?_,?_⟩
  · have law (j : Phys) (hj : ‖j‖ ≤ s) :
        E.oneHoleRegularFormPair g z Z₀ j (ev u) (ev v) =
          inner ℂ u v - inner ℂ (ev u) ((t : ℂ) • ev v - columnMult S (β j) (ev v)) :=
      oneHole_lift_form_pair E g c j _ shift Q u v (β j) _ (dom u) (clear j hj)
    have zero : β 0 = 0 := by
      apply ContinuousMap.ext
      intro p
      rw [GroundCell.oneHoleIncrementRep_apply,sub_self] <;> rfl
    have hz : columnMult S (β 0) (ev v) = 0 := by
      rw [← columnMultRepCLM_apply,zero,map_zero]
    unfold P
    rw [E.oneHoleShiftedFormPair_sub,law x hx,law 0 (by simpa using hs.le),
      hz,sub_zero,inner_sub_right]
    abel
  · have lip : ‖P x - P 0‖ ≤ A * (‖u‖*‖v‖) * ‖x-0‖ := by
      refine form_lipschitz (a := a) ?_ (by simpa using ha.le) (hx.trans sa)
      intro y hy
      obtain ⟨h,b⟩ := pair₁ _ _ (dom u) (dom v) y hy
      exact ⟨h,b.trans (mul_le_mul_of_nonneg_left prod hA)⟩
    rw [sub_zero,mul_right_comm] at lip
    exact lip.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx hA).trans small) (by positivity))

end ThermalCrystals.Ground

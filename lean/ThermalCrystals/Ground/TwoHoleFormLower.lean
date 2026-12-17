import ThermalCrystals.Ground.TwoHoleColumnSum
import ThermalCrystals.Ground.TwoHoleExteriorEnergy
import ThermalCrystals.Ground.EmptyShellClearance

/-! # The two-hole variational bound on the common physical form domain -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator
open private greenProjection_eq_zero_iff greenProjection_add from ThermalCrystals.GreenLocalRepresentative

/-- A translated physical nuclear receiver is separated from all sites except the centre.
Every periodic image of an ion lifts to an actual nucleus of the infinite crystal. -/
theorem twoHole_nuclear_clearance {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {c x : Phys} {a r : ℝ} (sep : ∀ p, crystalNucleus M p = c ∨ a ≤ ‖c-crystalNucleus M p‖)
    (hx : ‖x‖+r ≤ a) (j : Fin 3 → Fin l) (t : M.Site)
    (hne : nucleusCell M l hl j t ≠ greenProjection (Λ.supercell l hl) c) :
    TorusDistGe (Λ.supercell l hl) r
      (greenProjection (Λ.supercell l hl) (c+x) - nucleusCell M l hl j t) := by
  let S := Λ.supercell l hl
  intro v hv
  let p := M.nuclearPosition l j t
  have hc : greenProjection S (p-(c+x-v)) = 0 := by
    rw [greenProjection_sub, greenProjection_sub, hv]
    change nucleusCell M l hl j t - (_ - (_ - nucleusCell M l hl j t)) = 0
    abel
  obtain ⟨m,hm⟩ := (greenProjection_eq_zero_iff S _).mp hc
  let site := (⟨t, fun i => ((j i : ℕ) : ℤ) - (l:ℤ)*m i⟩ : (_ : M.Site) × (Fin 3 → ℤ))
  have eqs : crystalNucleus M site = c+x-v := by
    change crystalNucleus M ⟨t,_⟩ = _
    rw [← nuclearPosition_sub_fromCoord M l hl j t m]
    change p-greenLatticeVector S m = _
    rw [hm]; abel
  have hsite : crystalNucleus M site ≠ c := by
    intro he
    have he' : greenProjection S (c+x-v) = greenProjection S c := congrArg _ (eqs.symm.trans he)
    rw [greenProjection_sub, hv] at he'
    apply hne
    convert he' using 1
    abel
  have hlen := (sep site).resolve_left hsite
  rw [eqs, show c-(c+x-v)=v-x by abel] at hlen
  linarith [norm_sub_le v x]

private theorem packet_pair_clearance {S : Lattice} {X Y : Phys} {r : ℝ}
    (hd : Disjoint (twoHolePacketSet S X r) (twoHolePacketSet S Y r)) :
    TorusDistGe S (r+r) (greenProjection S Y-greenProjection S X) := by
  intro v hv
  by_contra! h
  let m := (1/2:ℝ) • v
  have hm : ‖m‖ < r := by
    rw [show ‖m‖ = (1/2:ℝ)*‖v‖ by simp [m,norm_smul]]
    linarith
  have hm2 : m+m=v := by rw [← two_smul ℝ m]; dsimp only [m]; rw [smul_smul]; norm_num
  have hπ := congrArg (greenProjection S) hm2
  rw [greenProjection_add, hv] at hπ
  have he : greenProjection S (Y-m) = greenProjection S (X+m) := by
    rw [greenProjection_sub, greenProjection_add]
    rw [sub_eq_iff_eq_add.mp hπ.symm]
    abel
  let p := (greenProjection S (X+m), (0 : Fin 2))
  have hx : p ∈ twoHolePacketSet S X r :=
    ⟨X+m, by simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hm.le, rfl⟩
  have hy : p ∈ twoHolePacketSet S Y r :=
    ⟨Y-m, by simpa only [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hm.le, he⟩
  exact Set.disjoint_left.mp hd hx hy

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "L" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- Both physical radial insertions bound the entire regular two-tag quadratic form on
the fixed common exterior H¹ domain, including the ensemble and both ordered spin indices. -/
theorem twoHoleRegularForm_lower {n : ℕ} (hN : N=n+2) (g : GreenLocalRepresentative L E.cell.green)
    {c R x y : Phys} {a₁ a₂ r s δ C : ℝ} {v : ColumnSpace' L n}
    (hv : TwoHoleFormDomain (greenProjection L c) (greenProjection L R) (δ/(l:ℝ)) v)
    (hx : ‖x‖ ≤ a₁) (hy : ‖y‖ ≤ a₂)
    (h₁ : ‖toCoordCLM Λ‖*(a₁+r) < 2*δ) (h₂ : ‖toCoordCLM Λ‖*(a₂+s) < 2*δ)
    (hsep : 4*(δ/(l:ℝ)) ≤ dist (greenProjection L c) (greenProjection L R))
    {spin₁ spin₂ : Fin 2} (f : TwoHoleTrialOrbital L (c+x) r spin₁ C) (t : TwoHoleTrialOrbital L (R+y) s spin₂ C)
    (hr : r < greenInjectivityRadius L) (hs : s < greenInjectivityRadius L)
    (hxc : x ∈ ball 0 (greenInjectivityRadius L)) (hyR : y ∈ ball 0 (greenInjectivityRadius L))
    (hn₁ : ∀ j a, nucleusCell M l hl j a ≠ greenProjection L c →
      TorusDistGe L r (greenProjection L (c+x)-nucleusCell M l hl j a))
    (hn₂ : ∀ j a, nucleusCell M l hl j a ≠ greenProjection L R →
      TorusDistGe L s (greenProjection L (R+y)-nucleusCell M l hl j a))
    (hp : TorusDistGe L (r+s) (greenProjection L (R+y)-greenProjection L (c+x))) :
    let X := greenProjection L c
    let Y := greenProjection L R
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    Integrable (fun p : ColumnIndex' n => E.twoHoleRegularPotential hN g X Y Z ζ x y p.2.2.2 * ‖v p‖^2)
      (columnMeasure' L n) ∧
      -(C/r^2+C/s^2)*‖v‖^2 ≤ E.twoHoleRegularForm hN g X Y Z ζ x y v := by
  let X := greenProjection L c
  let Y := greenProjection L R
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  let P := E.twoHoleRegularPotential hN g X Y Z ζ x y
  have Gm : Measurable g.value := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have Pm : Measurable P := by
    have Cq : Measurable (fun q => twoHoleFrozenCoulomb M l hl hN g.value (X+greenProjection L x)
        (Y+greenProjection L y) q) :=
      (coulomb_measurable_of M l hl Gm).comp ((twoTagJoin hN).measurable.comp
        (measurable_const.prodMk measurable_id))
    exact ((Cq.add_const _).add_const _).sub_const _
  exact twoHole_column_form_lower hv Pm _ (E.twoHole_regular_slice_estimates hN g hv hx hy h₁ h₂ hsep f t
    hr hs hxc hyR hn₁ hn₂ hp)


/-- For any two distinct physical centres, sufficiently thin fixed reduced holes admit a
common chart, an energy shift, and a supercell threshold. The shifted form dominates the
full squared norm at every pair of chart points, for all ensembles and exterior vectors.
The first centre can be interstitial. The two packets have independent normalized spins. -/
theorem exists_twoHole_coercive_chart {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    ∀ x y : Phys, ‖x‖ ≤ a → ‖y‖ ≤ a →
    ∀ v : ColumnSpace' S n, TwoHoleFormDomain X Y (δ/(l:ℝ)) v →
      Integrable (fun p : ColumnIndex' n => E.twoHoleRegularPotential hN g X Y Z ζ x y p.2.2.2 * ‖v p‖^2)
        (columnMeasure' S n) ∧
      ‖v‖^2 ≤ E.twoHoleRegularForm hN g X Y Z ζ x y v + C*‖v‖^2 := by
  obtain ⟨d,hd,L₁,gap⟩ := eventually_dist_twoHoleProjection_ge Λ hne
  obtain ⟨dc,hdc,sc⟩ := exists_crystalNucleus_clearance M c
  obtain ⟨dR,hdR,sR⟩ := exists_crystalNucleus_clearance M R
  obtain ⟨K,hK,packet⟩ := exists_twoHoleTrialOrbital
  refine ⟨d/4, by positivity, ?_⟩
  intro δ hδ small
  let KΛ := ‖toCoordCLM Λ‖
  let a := min (δ/(2*(KΛ+1))) (min (dc/4) (dR/4))
  have hKΛ : 0 ≤ KΛ := norm_nonneg _
  have ha : 0 < a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ac : a+a ≤ dc := by
    have h : a ≤ dc/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have aR : a+a ≤ dR := by
    have h : a ≤ dR/4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have fit : KΛ*(a+a) < 2*δ := by
    have h := (le_div_iff₀ (show 0 < 2*(KΛ+1) by positivity)).mp (show a ≤ δ/(2*(KΛ+1)) from min_le_left ..)
    nlinarith
  obtain ⟨L₂,inj⟩ := exists_supercell_injectivity_gt Λ a
  refine ⟨a,ha,1+(K/a^2+K/a^2),by positivity,max L₁ L₂,?_⟩
  intro l hl large E n hN g S X Y Z ζ x y hx hy v hv
  have hpos : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have sep : 4*(δ/(l:ℝ)) ≤ dist X Y := by
    calc 4*(δ/(l:ℝ)) = (4*δ)/(l:ℝ) := by ring
         _ ≤ d/(l:ℝ) := div_le_div_of_nonneg_right (by linarith) hpos.le
         _ ≤ dist X Y := gap l hl ((le_max_left ..).trans large)
  have hi := inj l hl ((le_max_right ..).trans large)
  obtain ⟨f⟩ := packet S (c+x) ha hi (0 : Fin 2)
  obtain ⟨t⟩ := packet S (R+y) ha hi (1 : Fin 2)
  have ex : dist (c+x) c ≤ a := by simpa [dist_eq_norm] using hx
  have ey : dist (R+y) R ≤ a := by simpa [dist_eq_norm] using hy
  have ds := disjoint_twoHolePacketSet ex ey fit fit sep
  have bound := E.twoHoleRegularForm_lower hN g hv hx hy fit fit sep f t hi hi
    (mem_ball_zero_iff.mpr (hx.trans_lt hi)) (mem_ball_zero_iff.mpr (hy.trans_lt hi))
    (twoHole_nuclear_clearance M l hl sc (by linarith))
    (twoHole_nuclear_clearance M l hl sR (by linarith)) (packet_pair_clearance ds)
  refine ⟨bound.1, ?_⟩
  linarith only [bound.2]

end GroundCell
end ThermalCrystals.Ground

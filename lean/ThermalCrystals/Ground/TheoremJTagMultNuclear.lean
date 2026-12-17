import ThermalCrystals.Ground.TransportNuclearPotential
import ThermalCrystals.Ground.TwoHolePotentialIncrement
import ThermalCrystals.Ground.EmptyShellClearance
import ThermalCrystals.Ground.TwoHoleFormLower
import ThermalCrystals.BoundaryPeriodicGreen
import ThermalCrystals.Ground.EmptyShellGreen

/-!
# The nuclear part of the one-tag multiplication increment

The one-tag increment `twoHoleOneTagIncrement` splits into a spectator part and the nuclear
part `oneTagNuclearPart`. The nuclear part is the supercell nuclear potential at the moved tag
minus the bare pole of the tag's own site. On a fixed ball around the centre it is smooth, and
off the centre it equals the primitive nuclear potential minus the bare pole, independently of
the supercell size. Hence all its derivatives are bounded on smaller balls uniformly in the
supercell size and the Green representative.
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

open private greenProjection_add greenProjection_zero
  greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

/-- The nuclear part of the one-tag increment at centre `c`. -/
def oneTagNuclearPart {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}
    (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c x : Phys) : ℝ :=
  Transport.nuclearPotential M l hl g.value
      (greenProjection (Λ.supercell l hl) c + greenProjection (Λ.supercell l hl) x) -
    twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c) * twoHolePoleCorrection g x

/-- Splitting of the one-tag increment into spectator and nuclear parts. -/
theorem twoHoleOneTagIncrement_eq_parts {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c x : Phys) {n : ℕ}
    (q : SectorConfig n) :
    let S := Λ.supercell l hl
    twoHoleOneTagIncrement M l hl g (greenProjection S c) x q =
      (∑ i, g.value ((q i).1 - (greenProjection S c + greenProjection S x))) -
        oneTagNuclearPart M l hl g c x -
        ((∑ i, g.value ((q i).1 - greenProjection S c)) - oneTagNuclearPart M l hl g c 0) := by
  intro S
  simp only [twoHoleOneTagIncrement, oneTagNuclearPart, greenProjection_zero, add_zero]
  unfold twoHoleTaggedPotential Transport.nuclearPotential
  ring

/-- The nuclear part as a sum of site terms: the own sites contribute their regular part. -/
private theorem oneTagNuclearPart_eq_sum {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c x : Phys) :
    oneTagNuclearPart M l hl g c x =
      (letI := M.fintypeSite
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        if nucleusCell M l hl j s = greenProjection (Λ.supercell l hl) c then
          M.charge s * twoHoleOwnRegular g x
        else M.charge s * g.value (greenProjection (Λ.supercell l hl) c +
          greenProjection (Λ.supercell l hl) x - nucleusCell M l hl j s)) := by
  let := M.fintypeSite
  unfold oneTagNuclearPart Transport.nuclearPotential twoHoleSiteCharge
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [h, add_sub_cancel_left]
    unfold twoHolePoleCorrection
    change M.charge s * (Λ.supercell l hl).lift g.value x -
      M.charge s * ((Λ.supercell l hl).lift g.value x - twoHoleOwnRegular g x) = _
    ring
  · ring

/-- The nuclear part is smooth on every ball which avoids the other nuclei and lies inside
the injectivity radius. -/
private theorem oneTagNuclearPart_smooth {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ)
    (hl : 1 ≤ l) {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) {c : Phys}
    {D a : ℝ} (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖)
    (haD : a ≤ D / 2) (ha : a ≤ greenInjectivityRadius (Λ.supercell l hl)) :
    ContDiffOn ℝ ∞ (oneTagNuclearPart M l hl g c) (ball 0 a) := by
  let := M.fintypeSite
  let S := Λ.supercell l hl
  have hfun : oneTagNuclearPart M l hl g c = fun x =>
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        if nucleusCell M l hl j s = greenProjection S c then
          M.charge s * twoHoleOwnRegular g x
        else M.charge s * g.value (greenProjection S c + greenProjection S x -
          nucleusCell M l hl j s) := by
    funext x
    exact oneTagNuclearPart_eq_sum M l hl g c x
  rw [hfun]
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun s _ => ?_
  split_ifs with h
  · exact contDiffOn_const.mul ((twoHoleOwnRegular_smooth g).mono (ball_subset_ball ha))
  · refine contDiffOn_const.mul ?_
    obtain ⟨z, hz⟩ := (greenProjection_openQuotient S).surjective (nucleusCell M l hl j s)
    have heq : (fun x => g.value (greenProjection S c + greenProjection S x -
        nucleusCell M l hl j s)) = S.lift g.value ∘ fun x => c + x - z := by
      funext x
      change _ = g.value (greenProjection S (c + x - z))
      rw [greenProjection_sub, greenProjection_add, hz]
    rw [heq]
    refine g.smooth.comp ((contDiff_const.add contDiff_id).sub contDiff_const).contDiffOn ?_
    intro x hx
    have hxa := mem_ball_zero_iff.mp hx
    have hxn : ‖x‖ + D / 2 ≤ D := by linarith
    have hd := twoHole_nuclear_clearance M l hl sep hxn j s h
    have hne := hd.ne_zero (by linarith [norm_nonneg x])
    change greenProjection S (c + x - z) ≠ 0
    rw [greenProjection_sub, hz]
    exact hne

/-- Off the centre, the nuclear part is the primitive nuclear potential minus the bare pole,
for every supercell size. -/
private theorem oneTagNuclearPart_eq_primitive {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ)
    (hl : 1 ≤ l) {G G₁ : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (hG₁ : IsPeriodicGreen Λ G₁) (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (Ĝ₁ : GreenLocalRepresentative Λ G₁) {c x : Phys} {D : ℝ}
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖)
    (hxD : ‖x‖ < D) (hxρ : x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)))
    (hx0 : x ≠ 0) :
    oneTagNuclearPart M l hl g c x =
      nuclear Λ M Ĝ₁.value (cellPoint Λ (c + x)) - centreCharge M c * ‖x‖⁻¹ := by
  have hnuc : ∀ p, crystalNucleus M p ≠ c + x := by
    intro p hp
    rcases sep p with h | h
    · apply hx0
      have : c + x = c + 0 := by rw [← hp, h, add_zero]
      exact add_left_cancel this
    · rw [hp, sub_add_cancel_left, norm_neg] at h
      linarith
  have hP := Transport.nuclearPotential_primitive M l hl G G₁ hG hG₁ g Ĝ₁ (c + x) hnuc
  have hZ : twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c) = centreCharge M c :=
    (centreCharge_eq_siteCharge M l hl c).symm
  unfold oneTagNuclearPart
  rw [← greenProjection_add, show greenProjection (Λ.supercell l hl) (c + x) =
    cellPoint (Λ.supercell l hl) (c + x) from rfl, hP, hZ,
    twoHolePoleCorrection_offSite g hxρ hx0]

/-- Two functions smooth on an open set that agree off one point have the same derivatives
on the whole set. -/
private theorem iteratedFDeriv_eqOn_of_eqOn_punctured {f h : Phys → ℝ} {U : Set Phys} {y : Phys}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (heq : EqOn f h (U \ {y})) (K : ℕ) :
    EqOn (iteratedFDeriv ℝ K f) (iteratedFDeriv ℝ K h) U := by
  have hU' : IsOpen (U \ {y}) := hU.sdiff isClosed_singleton
  have hK : ((K : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have cont {φ : Phys → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) :
      ContinuousOn (iteratedFDeriv ℝ K φ) U :=
    (hφ.continuousOn_iteratedFDerivWithin hK hU.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen K hU).symm
  have off : ∀ x ∈ U \ {y}, iteratedFDeriv ℝ K f x = iteratedFDeriv ℝ K h x := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] h := Filter.eventuallyEq_of_mem (hU'.mem_nhds hx) heq
    exact (hev.iteratedFDeriv ℝ K).eq_of_nhds
  intro x hx
  by_cases hxy : x = y
  · subst hxy
    have h1 := ((cont hf).continuousAt (hU.mem_nhds hx)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({x}ᶜ : Set Phys)))
    have h2 := ((cont hh).continuousAt (hU.mem_nhds hx)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({x}ᶜ : Set Phys)))
    have hev : iteratedFDeriv ℝ K f =ᶠ[𝓝[≠] x] iteratedFDeriv ℝ K h := by
      have hmem : U ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)
      filter_upwards [hmem, self_mem_nhdsWithin] with z hzU hz
      exact off z ⟨hzU, hz⟩
    exact tendsto_nhds_unique (h1.congr' hev) h2
  · exact off x ⟨hx, hxy⟩

/-- The nuclear part is smooth on a fixed ball and all its derivatives are bounded there
uniformly in the cell size and the Green representative. -/
theorem oneTagNuclearPart_bounds {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) :
    ∃ a > (0:ℝ),
      (∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
        ∀ g : GreenLocalRepresentative (Λ.supercell l hl) G,
          ContDiffOn ℝ ∞ (oneTagNuclearPart M l hl g c) (ball 0 a)) ∧
      ∀ (K : ℕ) {r : ℝ}, r < a → ∃ B ≥ (0:ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
        IsPeriodicGreen (Λ.supercell l hl) G → ∀ g : GreenLocalRepresentative (Λ.supercell l hl) G,
          ∀ x ∈ ball (0:Phys) r, ‖iteratedFDeriv ℝ K (oneTagNuclearPart M l hl g c) x‖ ≤ B := by
  obtain ⟨D, hD, sep⟩ := exists_crystalNucleus_clearance M c
  have hρ := (greenInjectivityRadius_spec Λ).1
  set a := min (D / 2) (greenInjectivityRadius Λ) with ha_def
  have ha : 0 < a := lt_min (by linarith) hρ
  have haD : a ≤ D / 2 := min_le_left _ _
  have haρ (l : ℕ) (hl : 1 ≤ l) : a ≤ greenInjectivityRadius (Λ.supercell l hl) :=
    (min_le_right _ _).trans (greenInjectivityRadius_le_supercell Λ l hl)
  have smooth (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}
      (g : GreenLocalRepresentative (Λ.supercell l hl) G) :
      ContDiffOn ℝ ∞ (oneTagNuclearPart M l hl g c) (ball 0 a) :=
    oneTagNuclearPart_smooth M l hl g sep haD (haρ l hl)
  refine ⟨a, ha, fun l hl G _ g => smooth l hl g, fun K r hr => ?_⟩
  -- A fixed primitive Green representative.
  obtain ⟨G₁, hG₁, -⟩ := periodicGreen_exists Λ
  obtain ⟨Ĝ₁⟩ := green_local_regular green_euclidean_regularity hG₁
  -- A fixed reference level.
  obtain ⟨G₀, hG₀, -⟩ := periodicGreen_exists (Λ.supercell 1 le_rfl)
  obtain ⟨g₀⟩ := green_local_regular green_euclidean_regularity hG₀
  let f₀ := oneTagNuclearPart M 1 le_rfl g₀ c
  have prim (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
      (g : GreenLocalRepresentative (Λ.supercell l hl) G) :
      EqOn (oneTagNuclearPart M l hl g c)
        (fun x => nuclear Λ M Ĝ₁.value (cellPoint Λ (c + x)) - centreCharge M c * ‖x‖⁻¹)
        (ball 0 a \ {0}) := by
    intro x hx
    have hxa := mem_ball_zero_iff.mp hx.1
    exact oneTagNuclearPart_eq_primitive M l hl hG hG₁ g Ĝ₁ sep (by linarith)
      (mem_ball_zero_iff.mpr (hxa.trans_le (haρ l hl))) hx.2
  have hK : ContinuousOn (iteratedFDeriv ℝ K f₀) (ball 0 a) := by
    have hK' : ((K : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact ((smooth 1 le_rfl g₀).continuousOn_iteratedFDerivWithin hK' isOpen_ball.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen K isOpen_ball).symm
  have hsub : closedBall (0:Phys) r ⊆ ball 0 a := closedBall_subset_ball hr
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:Phys) r).exists_bound_of_continuousOn
    (hK.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun l hl G hG g x hx => ?_⟩
  have hxa : x ∈ ball (0:Phys) a := hsub (ball_subset_closedBall hx)
  have heq : EqOn (oneTagNuclearPart M l hl g c) f₀ (ball 0 a \ {0}) := fun z hz =>
    (prim l hl hG g hz).trans (prim 1 le_rfl hG₀ g₀ hz).symm
  rw [iteratedFDeriv_eqOn_of_eqOn_punctured isOpen_ball (smooth l hl g) (smooth 1 le_rfl g₀)
    heq K hxa]
  exact (hC x (ball_subset_closedBall hx)).trans (le_max_left _ _)

end ThermalCrystals.Ground

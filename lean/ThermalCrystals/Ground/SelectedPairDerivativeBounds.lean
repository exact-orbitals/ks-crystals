module

public import ThermalCrystals.Ground.MultiplierSelectedPair
public import ThermalCrystals.EuclideanCalculus

/-! # All physical derivatives of the selected pair on separated charts -/

@[expose] public noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open Interacting

theorem affine_jet_bound {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (T : E →L[ℝ] P) (b : P) {f : P → ℝ} {U : Set P} (op : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ f U) (x : E) (inside : b+T x∈U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z => f (b+T z)) x‖ ≤ ‖iteratedFDeriv ℝ j f (b+T x)‖ * ‖T‖^j := by
  let V := (fun z : P => b+z) ⁻¹' U
  let g := fun z : P => f (b+z)
  have vop : IsOpen V := op.preimage (continuous_const.add continuous_id)
  have sm : ContDiffOn ℝ ∞ g V := smooth.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h => h)
  have t := T.iteratedFDerivWithin_comp_right sm vop.uniqueDiffOn (vop.preimage T.continuous).uniqueDiffOn
    (x:=x) (show T x∈V from inside) (i:=j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j (vop.preimage T.continuous) inside,
    iteratedFDerivWithin_of_isOpen j vop (show T x∈V from inside)] at t
  change ‖iteratedFDeriv ℝ j (g ∘ T) x‖ ≤ _
  rw [t]
  have bd := (iteratedFDeriv ℝ j g (T x)).norm_compContinuousLinearMap_le (fun _ => T)
  simpa only [g,iteratedFDeriv_comp_add_left,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using bd

private theorem compact_jet_bounds {f : Phys → ℝ} {U S : Set Phys} (op : IsOpen U) (sm : ContDiffOn ℝ ∞ f U)
    (compact : IsCompact S) (sub : S⊆U) :
    ∃ C : ℕ→ℝ, (∀ j, 0≤C j) ∧ ∀ j z, z∈S → ‖iteratedFDeriv ℝ j f z‖ ≤ C j := by
  have one (j : ℕ) : ∃ C ≥ (0:ℝ), ∀ z∈S, ‖iteratedFDeriv ℝ j f z‖≤C := by
    obtain ⟨C,cap⟩ := compact.bddAbove_image
      ((ContinuousOn.continuousOn_iteratedFDeriv (k:=j) sm op (by simp)).norm.mono sub)
    exact ⟨max 0 C,le_max_left ..,fun z h => (cap (mem_image_of_mem _ h)).trans (le_max_right ..)⟩
  choose C hn h using one
  exact ⟨C,hn,h⟩

/-- On a fixed physical ball separated from the origin, every Green jet is
bounded uniformly in the supercell and in the chosen Green representative.
The same size threshold works for all orders. -/
theorem separated_green_derivative_bounds (Λ : Lattice) (d : Phys) (hd : d≠0) :
    ∃ C : ℕ→ℝ, (∀ j, 0≤C j) ∧ ∃ L : ℕ, ∀ l≥L, ∀ (hl : 1≤l) {H : Cell → ℝ}
      (_hH : IsPeriodicGreen (Λ.supercell l hl) H) (k : GreenLocalRepresentative (Λ.supercell l hl) H),
      ∀ z∈closedBall d (‖d‖/2), ContDiffAt ℝ ∞ ((Λ.supercell l hl).lift k.value) z ∧
        ∀ j, ‖iteratedFDeriv ℝ j ((Λ.supercell l hl).lift k.value) z‖ ≤ C j := by
  let U := ({0}ᶜ : Set Phys)
  have op : IsOpen U := isClosed_singleton.isOpen_compl
  have nonzero : closedBall d (‖d‖/2) ⊆ U := by
    intro z hz zero
    have h : z=0 := zero
    subst z
    have e := mem_closedBall.mp hz
    rw [dist_zero_left] at e
    linarith [norm_pos_iff.mpr hd]
  have bare : ContDiffOn ℝ ∞ greenBareCoulomb U :=
    (contDiffOn_id.norm ℝ (fun z (hz : z∈U) => hz)).inv (fun z (hz : z∈U) => norm_ne_zero_iff.mpr hz)
  obtain ⟨Cb,hb,capb⟩ := compact_jet_bounds op bare (isCompact_closedBall ..) nonzero
  obtain ⟨G,hG,_,_⟩ := periodicGreen_exists Λ
  obtain ⟨g⟩ := green_local_regular hG
  let R := twoHoleOwnRegular g
  let ρ := greenInjectivityRadius Λ
  let δ := ρ/2
  have hp : 0<ρ := (greenInjectivityRadius_spec Λ).1
  have hδ : 0<δ := half_pos hp
  have hρ : δ<ρ := half_lt_self hp
  have sm : ContDiffOn ℝ ∞ R (ball 0 ρ) := twoHoleOwnRegular_smooth g
  obtain ⟨Cr,hr,capr⟩ := compact_jet_bounds isOpen_ball sm (isCompact_closedBall 0 δ) (closedBall_subset_ball hρ)
  obtain ⟨L,large⟩ := exists_nat_gt (2*‖d‖/δ)
  refine ⟨fun j => Cb j+Cr j,fun j => add_nonneg (hb j) (hr j),L,?_⟩
  intro l hL hl H hH k z hz
  let S := Λ.supercell l hl
  let a := (l:ℝ)⁻¹
  let T := a • ContinuousLinearMap.id ℝ Phys
  have hl1 : 1≤(l:ℝ) := by exact_mod_cast hl
  have hlp : 0<(l:ℝ) := zero_lt_one.trans_le hl1
  have ha : 0<a := inv_pos.mpr hlp
  have ha1 : a≤1 := inv_le_one_of_one_le₀ hl1
  have tz (w : Phys) : T w=a • w := rfl
  have cT : ‖T‖≤1 := by simpa [T,norm_smul,Real.norm_of_nonneg ha.le] using ha1
  have lim : 2*‖d‖ < (l:ℝ)*δ := (div_lt_iff₀ hδ).mp (large.trans_le (Nat.cast_le.mpr hL))
  have size : ‖z‖≤2*‖d‖ := by
    have n := norm_add_le (z-d) d
    rw [sub_add_cancel] at n
    have q := mem_closedBall.mp hz
    rw [dist_eq_norm] at q
    linarith [norm_nonneg d]
  have scaled : T z∈closedBall 0 δ := by
    rw [mem_closedBall_zero_iff,tz,norm_smul,Real.norm_of_nonneg ha.le]
    dsimp [a]
    rw [←div_eq_inv_mul,div_le_iff₀ hlp,mul_comm]
    exact size.trans lim.le
  have fit : z∈ball 0 (greenInjectivityRadius S) := by
    rw [mem_ball_zero_iff,Crowding.window_supercell_injectivity]
    exact (size.trans_lt lim).trans (mul_lt_mul_of_pos_left hρ hlp)
  have sur : ((S.lift k.value) : Phys → ℝ) =ᶠ[𝓝 z] fun v => greenBareCoulomb v+a • R (0+T v) := by
    filter_upwards [isOpen_ball.mem_nhds fit,op.mem_nhds (nonzero hz)] with v ok nz
    rw [twoHoleOwnRegular_expansion k ok nz,twoHole_regular_scale hG g l hl hH k ok]
    simp [greenBareCoulomb,R,tz,a]
  have rb : ContDiffAt ℝ ∞ (fun v => R (0+T v)) z := by
    simpa only [zero_add,Function.comp_def] using (sm.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hρ scaled))).comp z T.contDiff.contDiffAt
  have bb := bare.contDiffAt (op.mem_nhds (nonzero hz))
  refine ⟨(bb.add (rb.const_smul a)).congr_of_eventuallyEq sur,?_⟩
  intro j
  have localBound := affine_jet_bound T 0 isOpen_ball sm z (by simpa only [zero_add] using closedBall_subset_ball hρ scaled) j
  simp only [zero_add] at localBound
  have bound : ‖iteratedFDeriv ℝ j (fun v => R (0+T v)) z‖ ≤ Cr j := by
    simp only [zero_add]
    exact localBound.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) cT)).trans (capr j _ scaled))
  have bsum := (sur.iteratedFDeriv ℝ j).eq_of_nhds
  rw [bsum]
  change ‖iteratedFDeriv ℝ j (greenBareCoulomb+(fun v => a • R (0+T v))) z‖≤_
  rw [iteratedFDeriv_add_apply (bb.of_le (by simp)) ((rb.const_smul a).of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (rb.of_le (by simp))]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg ha.le]
  exact add_le_add (capb j _ hz) ((mul_le_of_le_one_left (norm_nonneg _) ha1).trans bound)

end ThermalCrystals.Ground

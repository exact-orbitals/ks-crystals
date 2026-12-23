module

public import ThermalCrystals.SpectatorLocalOrbitalShift
public import ThermalCrystals.SpectatorLocalOrbitalCovariance
public import ThermalCrystals.SpectatorLocalOrbitalSupercells

/-! # Finitely many orbitals suffice for all supercells -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff
namespace ThermalCrystals.Interacting
open Spectator Crowding

/-- The orbital is smooth and supported in the ball of radius `a`. -/
theorem compact_orbital_root_spec {u : Phys → ℝ} (hu : UnitBump u) {a : ℝ} (ha : 0 < a) :
    let f := bumpRoot u a 0
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ Function.support f ⊆ closedBall 0 a := by
  intro f
  have test := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') (0:Phys)
  refine ⟨contDiff_const.mul test.1, test.2.1.mul_left, ?_⟩
  intro x hx
  have hn : u (a⁻¹ • (x-0)) ≠ 0 := fun h => hx (by
    change Real.sqrt ((a^3)⁻¹) * u (a⁻¹ • (x-0)) = 0
    rw [h,mul_zero])
  have h := mem_ball_zero_iff.mp (hu.root_test.2.2 (subset_tsupport _ hn))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),sub_zero,←div_eq_inv_mul] at h
  exact mem_closedBall.mpr (by simpa only [dist_zero_right, one_mul] using ((div_lt_iff₀ ha).mp h).le)

/-- For every supercell and every Gibbs state, one of finitely many translates of a fixed
normalized orbital, with spin in `T`, has occupation at least `p > 0`. -/
theorem exists_finite_orbital_family {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0<β)
    (T : Finset (Fin 2)) {q₀ : ℝ} (hq : 0<q₀) :
    ∃ (u : Phys → ℝ) (hu : UnitBump u) (a : ℝ) (ha : 0<a) (P : Finset Phys) (p : ℝ), 0<p ∧ 2*a < greenInjectivityRadius Λ ∧
      ∀ l (hl : 1≤l) (B : GibbsCell M β l hl), q₀ ≤ (B.spinMeasure T).real univ → let S := Λ.supercell l hl
      ∃ s ∈ T, ∃ z ∈ P, let f := orbitalSpinLift S s (orbitalTranslate (localOrbital hu S ha) (greenProjection S z))
        ‖f‖=1 ∧ p≤B.orbitalOccupation f := by
  classical
  obtain ⟨u,hu,a,ha,p,hp,clear,occ⟩ := exists_uniformly_occupied_orbital M hβ T hq
  let f := bumpRoot u a 0
  obtain ⟨smooth,compact,supp⟩ := compact_orbital_root_spec hu ha
  obtain ⟨δ,hδ,hda,mod⟩ := orbital_euclidean_modulus smooth compact ha supp (by positivity : 0<p/4)
  obtain ⟨A,hA,cover⟩ := Metric.totallyBounded_iff.mp (orbitalPrimitiveCentres_compact Λ).totallyBounded δ hδ
  let P := hA.toFinset
  refine ⟨u,hu,a,ha,P,p/2,by positivity,clear,fun l hl B hm => ?_⟩
  let S := Λ.supercell l hl
  let U := localOrbital hu S ha
  let F s (x : Phys) := orbitalSpinLift S s (orbitalTranslate U (greenProjection S x))
  have hgreen := (greenInjectivityRadius_spec Λ).1
  have hlr : 1≤(l:ℝ) := by exact_mod_cast hl
  have rad : 2*a < greenInjectivityRadius S := by
    rw [window_supercell_injectivity]
    exact clear.trans_le (le_mul_of_one_le_left hgreen.le hlr)
  have unit s x : ‖F s x‖=1 := orbitalTranslate_unit S U (localOrbital_unit hu S ha (by linarith)) s _
  obtain ⟨s,hs,y,_,hy⟩ := occ l hl B hm
  obtain ⟨x,hx,t,ht,hyt⟩ := orbitalCentre_representative Λ l hl y
  have transfer := GibbsCell_orbital_primitive B s U y t ht
  rw [hyt] at transfer
  have kept : p≤B.orbitalOccupation (F s x) := hy.trans_eq transfer
  have encl := cover hx
  simp only [mem_iUnion,mem_ball] at encl
  obtain ⟨z,hz,hd⟩ := encl
  have close : ‖z-x‖<δ := by simpa only [dist_eq_norm,norm_sub_rev] using hd
  have diff := orbital_nearby_distance S smooth compact supp rad (close.le.trans hda) U (fun _=>rfl) s
  have near : ‖F s x-F s z‖≤p/4 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (diff.le.trans (mod _ close))
  obtain ⟨w,hw,hwocc⟩ := B.exists_occupied_nearby_orbital P (F s) (fun i _=>unit s i) (unit s x)
    kept ⟨z,hA.mem_toFinset.mpr hz,near⟩
  exact ⟨s,hs,w,hw,unit s w,hwocc⟩

end ThermalCrystals.Interacting

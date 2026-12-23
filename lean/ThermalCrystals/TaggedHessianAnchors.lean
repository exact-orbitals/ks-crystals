module

public import ThermalCrystals.TaggedHessianPacking
public import ThermalCrystals.TaggedHessianAnchorImage
public import ThermalCrystals.TaggedHessianAnchorCost
public import ThermalCrystals.SpectatorFixedSpin
public import ThermalCrystals.CountBall

/-! # The new orbitals of the tagged electron -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff
namespace ThermalCrystals.Interacting.TaggedHessian
open Spectator

/-- **The new orbitals.** Near every small cube there are `J` normalized orbitals of a given spin
with disjoint supports in the ball of radius `4h`. Their squared kinetic norms are at most `C h⁻⁴
J^{4/3}`, and the mean of their densities is at most `C h⁻³`. The constant does not depend on the
lattice. -/
theorem exists_newOrbitals :
    ∃ C ≥ (0:ℝ), ∀ (S : Lattice) (s : Fin 2) (c : Phys) (J : ℕ) (_ : 0<J)
      (h : ℝ) (_ : 0<h), 4*h < greenInjectivityRadius S →
      ∃ (g : Fin J → Lp ℂ 2 (spaceSpinMeasure S)) (U : Fin J → Set Cell),
        (∀ j, ‖g j‖=1 ∧ modeSpin s (g j) ∧ MeasurableSet (U j) ∧
          U j ⊆ greenProjection S '' closedBall c (4*h) ∧
          (∀ᵐ t ∂spaceSpinMeasure S,t.1∉U j → g j t=0) ∧
          ∃ d : sectorMemH2 S (oneElectron S (g j)),
            ‖kineticOrbital S (g j) d‖^2 ≤ C*h⁻¹^4*(J:ℝ)^(4/3:ℝ)) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        ∀ᵐ t ∂spaceSpinMeasure S,(J:ℝ)⁻¹*∑ j,‖g j t‖^2 ≤ C*h⁻¹^3 := by
  classical
  obtain ⟨b,hb,sb,unit,B,hB,bmax⟩ := exists_anchor_profile
  let A := localOrbitalGraphConst b
  let C := max (24^3*B) (24^4*A^2)
  have pC : 0 ≤ C := (mul_nonneg (by norm_num) hB).trans (le_max_left ..)
  refine ⟨C,pC,?_⟩
  intro S s c J hJ h hh small
  let r := anchorRadius J h
  obtain ⟨z,hr,disj,collar⟩ := anchor_grid J hJ h hh c
  have hsmall : r<greenInjectivityRadius S := by
    let j : Fin J := ⟨0,hJ⟩
    let v := EuclideanSpace.single (0:Fin 3) r
    have n : ‖v‖=r := by simp [v]; exact hr.le
    have E : (z j+v)∈closedBall (z j) r := by simp [mem_closedBall,dist_eq_norm,n]
    have E' : (z j-v)∈closedBall (z j) r := by simp [mem_closedBall,n]
    have inequality := dist_triangle_right (z j+v) (z j-v) c
    have dist : dist (z j+v) (z j-v) = 2*r := by
      rw [dist_eq_norm,show z j+v-(z j-v) = (2:ℝ) • v by rw [two_smul]; abel,norm_smul,n]
      norm_num
    linarith [mem_closedBall.mp (collar j _ E),mem_closedBall.mp (collar j _ E')]
  let f := anchorWave b 0 r
  have hs : tsupport f ⊆ closedBall 0 r := anchorWave_support sb 0 hr
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (hb.comp ((contDiff_id.sub contDiff_const).const_smul _))
  have hc : HasCompactSupport f := (isCompact_closedBall (0:Phys) r).of_isClosed_subset (isClosed_tsupport _) hs
  let u := compactProfile S hf hc
  let g (j : Fin J) := orbitalSpinLift S s (orbitalTranslate u (greenProjection S (z j)))
  let U (j : Fin J) := greenProjection S '' closedBall (z j) r
  have m (j) : MeasurableSet (U j) := measurableSet_radialCoreBall S (z j) r
  have actual (j) := orbitalSpinLift_ae S s (orbitalTranslate u (greenProjection S (z j)))
  have val (j) (θ : Cell) (ne : u (greenProjection S (z j)-θ) ≠ 0) :
      θ∈U j ∧ ‖u (greenProjection S (z j)-θ)‖^2 ≤ B/r^3 := by
    have val : periodizedSmear S f (greenProjection S (z j)-θ) ≠ 0 := by
      intro e; apply ne; change (periodizedSmear S f _:ℂ)=0; rw [e]; rfl
    obtain ⟨x,eqn,im,hit⟩ := translated_anchor_image S hsmall hs (z j) θ val
    refine ⟨⟨_,hit,im⟩,?_⟩
    change ‖(periodizedSmear S f _:ℂ)‖^2 ≤ _
    rw [←eqn,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    change ((Real.sqrt (r^3))⁻¹ * b _)^2 ≤ B / r^3
    rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0≤r^3),div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (bmax _) (by positivity)
  have separate : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro θ ⟨x,hx,p⟩ ⟨y,hy,q⟩
    have eqn := projected_ball_unique S c small (collar i x hx) (collar j y hy) (p.trans q.symm)
    exact Set.disjoint_left.mp (disj ne) hx (eqn ▸ hy)
  have squares j : ∀ᵐ t ∂spaceSpinMeasure S,‖g j t‖^2 ≤ if t.1∈U j then B/r^3 else 0 := by
    filter_upwards [actual j] with t eqn
    change g j t = _ at eqn
    rw [eqn]
    by_cases spin : t.2=s
    · rw [ite_eq_left spin,one_mul]
      change ‖u (greenProjection S (z j)-t.1)‖^2 ≤ _
      by_cases ne : u (greenProjection S (z j)-t.1) = 0
      · rw [ne,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
        split_ifs <;> positivity
      · rw [ite_eq_left (val j _ ne).1]
        exact (val j _ ne).2
    · rw [ite_eq_right spin,zero_mul,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
      split_ifs <;> positivity
  have mass : (∫ θ, ‖u θ‖^2 ∂cellMeasure S)=1 := by
    simp only [u,compactProfile,ContinuousMap.coe_mk,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact (orbital_periodized_squared S hf hc hsmall ((subset_tsupport _).trans hs)).trans (anchorWave_mass unit 0 hr)
  refine ⟨g,U,?_,separate,?_⟩
  · intro j
    refine ⟨orbitalTranslate_unit S u mass s _,?_,m j,Set.image_mono (fun x hx => (collar j x hx)),?_,?_⟩
    · filter_upwards [actual j] with t ht ne
      change g j t = _ at ht
      simp [ht,ne]
    · filter_upwards [squares j] with t ht ne
      rw [ite_eq_right ne] at ht
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (g j t)])
    · obtain ⟨d,bd⟩ := exists_localOrbital_graph_bound hf hc ((subset_tsupport _).trans hs) S hsmall s (greenProjection S (z j))
      refine ⟨d,?_⟩
      rw [show localOrbitalGraphConst f = _ from anchorWave_graph_bound hb 0 hr] at bd
      have cap := pow_le_pow_left₀ (norm_nonneg _) bd 2
      change ‖kineticOrbital S (g j) d‖^2 ≤ _ at cap
      rw [mul_pow,←pow_mul] at cap
      apply cap.trans
      have packed := (anchorRadius_cost hJ hh).2
      have cost := mul_le_mul_of_nonneg_right packed (sq_nonneg A)
      have cmax := mul_le_mul_of_nonneg_right (le_max_right (24^3*B) (24^4*A^2))
        (mul_nonneg (by positivity : 0≤h⁻¹^4) (Real.rpow_nonneg (Nat.cast_nonneg J) (4/3:ℝ)))
      dsimp only [r,A,C] at *
      nlinarith only [cost,cmax]
  · filter_upwards [ae_all_iff.mpr squares] with t ht
    have one : (∑ j,‖g j t‖^2) ≤ B/r^3 := by
      by_cases hit : ∃ j,t.1∈U j
      · obtain ⟨j,jh⟩ := hit
        apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ht j)).trans_eq
        rw [Finset.sum_eq_single j]
        · exact ite_eq_left jh
        · intro k _ kn
          exact ite_eq_right fun h => Set.disjoint_left.mp (separate kn) h jh
        · simp
      · push Not at hit
        simpa [hit] using (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ht j)).trans (by simp [hit]; positivity : _ ≤ B/r^3)
    apply (mul_le_mul_of_nonneg_left one (by positivity)).trans
    have p := (anchorRadius_cost hJ hh).1
    change r⁻¹^3/(J:ℝ) ≤ _ at p
    calc
      _ = B*(r⁻¹^3/(J:ℝ)) := by simp only [div_eq_mul_inv,inv_pow]; ring
      _ ≤ B*(24^3*h⁻¹^3) := mul_le_mul_of_nonneg_left p hB
      _ ≤ C*h⁻¹^3 := by dsimp only [C]; nlinarith only [mul_le_mul_of_nonneg_right (le_max_left (24^3*B) (24^4*A^2)) (by positivity : 0≤h⁻¹^3)]

end ThermalCrystals.Interacting.TaggedHessian

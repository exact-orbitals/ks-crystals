module

public import ThermalCrystals.ClampedChargePeriodicity
public import ThermalCrystals.CellCoordinates

/-!
# Localized orbitals for a trial state

Each primitive cell is divided along one axis into `q` parts, and each part holds one copy of a
smooth orbital with small support. The orbitals have disjoint supports. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
namespace ThermalCrystals.Interacting

/-- A smooth radial nonnegative function `wave` with integral of the square one and support so
small that its copies on the grid are disjoint. -/
structure TrialBump (Λ : Lattice) (q : ℕ) where
  wave : Phys → ℝ
  smooth : ContDiff ℝ ∞ wave
  compact : HasCompactSupport wave
  nonneg : ∀ x, 0 ≤ wave x
  radial : ∀ x y, ‖x‖ = ‖y‖ → wave x = wave y
  unit : (∫ x, wave x ^ 2) = 1
  narrow : ∀ x, wave x ≠ 0 → ∀ i, |toCoord Λ x i| < 1 / (4 * (q : ℝ))

/-- The square of the orbital as a charge density. -/
def TrialBump.cloud {Λ q} (b : TrialBump Λ q) : NeutralSmear where
  profile x := b.wave x ^ 2
  smooth := b.smooth.pow 2
  compact := b.compact.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  radial := fun x y h => congrArg (· ^ 2) (b.radial x y h)
  nonneg := fun _ => sq_nonneg _
  mass := b.unit

theorem trialBump_exists (Λ : Lattice) {q : ℕ} (hq : 0 < q) : Nonempty (TrialBump Λ q) := by
  have hc : Continuous (toCoord Λ) := (Matrix.toLin' Λ.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  have z : toCoord Λ 0 = 0 := Matrix.mulVec_zero _
  have near : {x : Phys | ‖toCoord Λ x‖ < 1 / (4*(q:ℝ))} ∈ 𝓝 0 :=
    (isOpen_lt hc.norm continuous_const).mem_nhds (by
      change ‖toCoord Λ 0‖ < 1 / (4*(q:ℝ))
      rw [z,norm_zero]; positivity)
  obtain ⟨r,hr,hin⟩ := Metric.mem_nhds_iff.mp near
  let f : Phys → ℝ := fun x => expNegInvGlue (r^2 - ‖x‖^2)
  have hs : ContDiff ℝ ∞ f := expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hrad (x y : Phys) (h : ‖x‖ = ‖y‖) : f x = f y := by simp [f,h]
  have hball (x : Phys) (hx : f x ≠ 0) : x ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    have h := lt_of_not_ge (fun he => hx (expNegInvGlue.zero_iff_nonpos.mpr he))
    nlinarith [norm_nonneg x]
  have hcomp : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall 0 r)
    (fun x hx => by_contra (fun h => hx (ball_subset_closedBall (hball x h))))
  let m := ∫ x, f x ^ 2
  have hm : 0 < m := (hs.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hcomp.comp_left (g := fun t : ℝ => t^2) (by norm_num)) (fun _ => sq_nonneg _)
    (x := 0) (by simp [f, expNegInvGlue.zero_iff_nonpos, hr.ne'])
  let w := fun x => f x / Real.sqrt m
  refine ⟨⟨w, hs.div_const _, hcomp.comp_left (g := fun t => t / Real.sqrt m) (zero_div _),
    fun x => div_nonneg (expNegInvGlue.nonneg _) (Real.sqrt_nonneg _),
    fun x y h => congrArg (· / Real.sqrt m) (hrad x y h), ?_, ?_⟩⟩
  · simp only [w, div_pow, integral_div, Real.sq_sqrt hm.le]
    exact div_self hm.ne'
  · intro x hx i
    have hf : f x ≠ 0 := fun h => hx (by simp [w,h])
    exact (norm_le_pi_norm (toCoord Λ x) i).trans_lt (hin (hball x hf))

/-- The number of orbitals per primitive cell along each axis: `q` along the first and one along
the others. -/
def trialAxis (q : ℕ) (i : Fin 3) := if i = 0 then q else 1
/-- The grid points in the supercell of side `l`. -/
abbrev TrialSites (q l : ℕ) := (i : Fin 3) → Fin (trialAxis q i * l)

theorem trialSites_card (q l : ℕ) : Fintype.card (TrialSites q l) = q*l^3 := by
  rw [Fintype.card_pi]
  simp [trialAxis, Fin.prod_univ_succ]
  ring

/-- The reduced coordinates of a grid point in the supercell. -/
def trialCenter {q l : ℕ} (a : TrialSites q l) (i : Fin 3) : ℝ :=
  (a i : ℕ) / ((trialAxis q i * l : ℕ) : ℝ)

/-- The orbital about a grid point, as a periodic function on the supercell. -/
def TrialBump.orbital {Λ q} (b : TrialBump Λ q) (l : ℕ) (hl : 1 ≤ l)
    (a : TrialSites q l) (θ : Cell) : ℝ :=
  periodizedSmear (Λ.supercell l hl) b.wave (θ - toCell (trialCenter a))

/-- The displacement of the point `u` from the periodic image `m` of the grid point `a`. -/
private def imagePoint {q l : ℕ} (Λ : Lattice) (hl : 1 ≤ l) (u : Fin 3 → ℝ)
    (a : TrialSites q l) (m : Fin 3 → ℤ) : Phys :=
  fromCoord (Λ.supercell l hl) ((u-trialCenter a) + fun i => (m i : ℝ))

private theorem axis_pos {q : ℕ} (hq : 0 < q) (i : Fin 3) : 0 < trialAxis q i := by
  simp [trialAxis]; split <;> omega

private theorem axis_le {q : ℕ} (hq : 0 < q) (i : Fin 3) : trialAxis q i ≤ q := by
  simp [trialAxis]; split <;> omega

/-- At every point at most one periodic image of one orbital is nonzero. -/
private theorem active_unique {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l)
    (u : Fin 3 → ℝ) {a a' : TrialSites q l} {m m' : Fin 3 → ℤ}
    (h : b.wave (imagePoint Λ hl u a m) ≠ 0) (h' : b.wave (imagePoint Λ hl u a' m') ≠ 0) :
    a = a' ∧ m = m' := by
  have both (i : Fin 3) : a i = a' i ∧ m i = m' i := by
    let s := trialAxis q i
    let d := s*l
    have hs : 0 < (s:ℝ) := by exact_mod_cast axis_pos hq i
    have hdNat : 0 < d := Nat.mul_pos (axis_pos hq i) (by omega)
    have hd : 0 < (d:ℝ) := by exact_mod_cast hdNat
    have bound (c : TrialSites q l) (k : Fin 3 → ℤ) (hh : b.wave (imagePoint Λ hl u c k) ≠ 0) :
        |(d:ℝ)*u i + ((d:ℤ)*k i - (c i : ℕ) : ℤ)| < 1/2 := by
      have raw := b.narrow _ hh i
      rw [imagePoint, toCoord_supercell_fromCoord] at raw
      change |(l:ℝ)*(u i - (c i : ℕ)/(d:ℝ) + (k i:ℝ))| < _ at raw
      have mul := mul_lt_mul_of_pos_left raw hs
      have rat : (s:ℝ)*(1/(4*(q:ℝ))) ≤ 1/4 := by
        have le : (s:ℝ) ≤ q := by exact_mod_cast axis_le hq i
        rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 4*(q:ℝ))]
        linarith
      have eqn : (d:ℝ)*u i + ((d:ℤ)*k i - (c i : ℕ) : ℤ) =
          (s:ℝ)*((l:ℝ)*(u i - (c i : ℕ)/(d:ℝ) + (k i:ℝ))) := by
        push_cast
        have he : (d:ℝ) = (s:ℝ)*(l:ℝ) := Nat.cast_mul ..
        field_simp [hd.ne']
        rw [he]
        ring
      rw [eqn, abs_mul, abs_of_pos hs]
      linarith
    have h₁ := abs_lt.mp (bound a m h)
    have h₂ := abs_lt.mp (bound a' m' h')
    let z := (d:ℤ)*m i - (a i : ℕ)
    let z' := (d:ℤ)*m' i - (a' i : ℕ)
    have lo : (z:ℝ) < (z':ℝ)+1 := by linarith only [h₁.2,h₂.1]
    have hi : (z':ℝ) < (z:ℝ)+1 := by linarith only [h₂.2,h₁.1]
    have lo' : z < z'+1 := by exact_mod_cast lo
    have hi' : z' < z+1 := by exact_mod_cast hi
    have eqn : z = z' := by omega
    have modEq := congrArg (fun x : ℤ => (-x) % d) eqn
    have ca : ((a i : ℕ) : ℤ) % d = (a i : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a i).isLt)
    have cb : ((a' i : ℕ) : ℤ) % d = (a' i : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a' i).isLt)
    simp only [z,z', neg_sub, Int.sub_mul_emod_self_left, ca, cb] at modEq
    have aa : a i = a' i := Fin.ext (by exact_mod_cast modEq)
    change (d:ℤ)*m i - (a i : ℕ) = (d:ℤ)*m' i - (a' i : ℕ) at eqn
    rw [aa] at eqn
    exact ⟨aa, mul_left_cancel₀ (by exact_mod_cast hd.ne') (sub_left_inj.mp eqn)⟩
  exact ⟨funext fun i => (both i).1, funext fun i => (both i).2⟩

private theorem periodized_on_cover {Λ q l} (hl : 1 ≤ l) (f : Phys → ℝ) (a : TrialSites q l)
    (u : Fin 3 → ℝ) :
    periodizedSmear (Λ.supercell l hl) f (toCell u - toCell (trialCenter a)) =
      ∑' m, f (imagePoint Λ hl u a m) := by
  exact periodizedSmear_toCell _ _ (u-trialCenter a)

theorem TrialBump.orbital_smooth {Λ q} (b : TrialBump Λ q) (l : ℕ) (hl : 1 ≤ l)
    (a : TrialSites q l) : IsSmoothCell (b.orbital l hl a) :=
  (periodizedSmear_smooth (Λ.supercell l hl) b.smooth b.compact).comp
    (show ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => x-trialCenter a) from contDiff_id.sub contDiff_const)

/-- The square of the periodic orbital is the sum of the images of the squared orbital, because
the images are disjoint. -/
theorem TrialBump.orbital_sq {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l)
    (a : TrialSites q l) (θ : Cell) :
    (b.orbital l hl a θ)^2 = periodizedSmear (Λ.supercell l hl) b.cloud.profile
      (θ - toCell (trialCenter a)) := by
  obtain ⟨u,rfl⟩ := toCell_surjective θ
  unfold orbital
  rw [periodized_on_cover, periodized_on_cover]
  change (∑' m, b.wave (imagePoint Λ hl u a m))^2 =
    ∑' m, (b.wave (imagePoint Λ hl u a m))^2
  by_cases h : ∃ k, b.wave (imagePoint Λ hl u a k) ≠ 0
  · obtain ⟨k,hk⟩ := h
    have only (j) (hj : j ≠ k) : b.wave (imagePoint Λ hl u a j) = 0 :=
      by_contra fun hv => hj (active_unique b hq hl u hv hk).2
    rw [tsum_eq_single k only, tsum_eq_single k (fun j hj => by rw [only j hj]; norm_num)]
  · push Not at h
    simp [h]

/-- Orbitals about different grid points have disjoint supports. -/
theorem TrialBump.orbital_mul_of_ne {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l)
    {a a' : TrialSites q l} (ha : a ≠ a') (θ : Cell) :
    b.orbital l hl a θ * b.orbital l hl a' θ = 0 := by
  obtain ⟨u,rfl⟩ := toCell_surjective θ
  unfold orbital
  rw [periodized_on_cover, periodized_on_cover]
  by_cases h : ∃ k, b.wave (imagePoint Λ hl u a k) ≠ 0
  · obtain ⟨k,hk⟩ := h
    have z (j) : b.wave (imagePoint Λ hl u a' j) = 0 :=
      by_contra fun hv => ha (active_unique b hq hl u hk hv).1
    simp [z]
  · push Not at h
    simp [h]

theorem TrialBump.orbital_orthonormal {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l)
    (a a' : TrialSites q l) :
    (∫ θ, b.orbital l hl a θ * b.orbital l hl a' θ ∂cellMeasure (Λ.supercell l hl)) =
      if a = a' then 1 else 0 := by
  classical
  by_cases ha : a = a'
  · subst a'
    simp only [ite_true, ← sq, b.orbital_sq hq hl]
    let S := Λ.supercell l hl
    let f := periodizedSmear S b.cloud.profile
    have tr : (∫ θ, f (θ-toCell (trialCenter a)) ∂cellMeasure S) = ∫ θ, f θ ∂cellMeasure S := by
      let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
      simp only [sub_eq_add_neg, cellMeasure, integral_smul_measure, integral_add_right_eq_self]
    exact tr.trans ((periodizedSmear_mass S b.cloud.smooth b.cloud.compact).trans b.unit)
  · simp [ha,b.orbital_mul_of_ne hq hl ha]

/-- The reduced coordinates of the grid point `a` in a primitive cell. -/
def gridSite {q : ℕ} (a : Fin q) (i : Fin 3) : ℝ :=
  if i = 0 then (a:ℕ) / (q:ℝ) else 0

/-- Unit charges at the grid points of one primitive cell, as a motif. -/
def occupiedMotif (Λ : Lattice) (q : ℕ) (hq : 0 < q) : NeutralMotif Λ where
  Site := Fin q
  nonemptySite := ⟨⟨0,hq⟩⟩
  site a := fromCoord Λ (gridSite a)
  charge _ := 1
  charge_pos _ := zero_lt_one
  q := q
  q_pos := hq
  charge_sum := by simp
  site_distinct := by
    intro a b ne
    rintro ⟨n,h⟩
    have e : fromCoord Λ (gridSite b) = fromCoord Λ (gridSite a) + fromCoord Λ (fun i => (n i:ℝ)) :=
      congrArg (WithLp.toLp 2) h
    have h₀ := congrArg (toCoord Λ) e
    rw [toCoord_fromCoord, show toCoord Λ (fromCoord Λ (gridSite a) + fromCoord Λ (fun i => (n i : ℝ))) =
      toCoord Λ (fromCoord Λ (gridSite a)) + toCoord Λ (fromCoord Λ (fun i => (n i:ℝ))) from Matrix.mulVec_add ..,
      toCoord_fromCoord,toCoord_fromCoord] at h₀
    have ha := congrFun h₀ (0 : Fin 3)
    simp only [gridSite, ite_true, Pi.add_apply] at ha
    have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
    have al : ((a:ℕ):ℝ)/(q:ℝ) < 1 := (div_lt_one qpos).mpr (by exact_mod_cast a.isLt)
    have bl : ((b:ℕ):ℝ)/(q:ℝ) < 1 := (div_lt_one qpos).mpr (by exact_mod_cast b.isLt)
    have ap : 0 ≤ ((a:ℕ):ℝ)/(q:ℝ) := by positivity
    have bp : 0 ≤ ((b:ℕ):ℝ)/(q:ℝ) := by positivity
    have nz : n 0 = 0 := by
      have h₁ : (-1:ℤ) < n 0 := by exact_mod_cast (show (-1:ℝ) < n 0 by linarith)
      have h₂ : n 0 < (1:ℤ) := by exact_mod_cast (show (n 0:ℝ) < 1 by linarith)
      omega
    rw [nz,Int.cast_zero,add_zero] at ha
    exact ne (Fin.ext (by exact_mod_cast (div_left_inj₀ qpos.ne').mp ha.symm))

/-- The grid point given by a primitive cell of the supercell and a grid point in it. -/
private def copySite {q l : ℕ} (ja : (Fin 3 → Fin l) × Fin q) : TrialSites q l :=
  fun i => if h : i = 0 then (finProdFinEquiv (ja.1 i,ja.2)).cast (by simp [trialAxis,h,mul_comm])
    else (ja.1 i).cast (by simp [trialAxis,h])

/-- Every grid point has this form for exactly one pair. -/
private def copySiteEquiv (q l : ℕ) : ((Fin 3 → Fin l) × Fin q) ≃ TrialSites q l :=
  Equiv.ofBijective copySite ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    rintro ⟨j,a⟩ ⟨k,b⟩ h
    have e : (j 0,a) = (k 0,b) := by
      apply finProdFinEquiv.injective
      apply Fin.ext
      simpa [copySite] using congrArg Fin.val (congrFun h 0)
    have ab : a = b := congrArg Prod.snd e
    refine Prod.ext ?_ ab
    funext i
    by_cases hi : i=0
    · subst i; exact congrArg Prod.fst e
    · apply Fin.ext
      simpa [copySite,hi] using congrArg Fin.val (congrFun h i), by
    rw [trialSites_card]
    simp [mul_comm]⟩)

private theorem center_copy (Λ : Lattice) {q l : ℕ} (hq : 0 < q) (hl : 1 ≤ l)
    (j : Fin 3 → Fin l) (a : Fin q) :
    trialCenter (copySite (j,a)) = toCoord (Λ.supercell l hl) ((occupiedMotif Λ q hq).nuclearPosition l j a) := by
  let S := Λ.supercell l hl
  let v := (occupiedMotif Λ q hq).nuclearPosition l j a
  have h : fromCoord S (trialCenter (copySite (j,a))) = v := by
    apply Function.LeftInverse.injective (g := fromCoord Λ) (fromCoord_toCoord Λ)
    rw [toCoord_supercell_fromCoord]
    change (l:ℝ) • trialCenter (copySite (j,a)) =
      toCoord Λ (fromCoord Λ (gridSite a) + fromCoord Λ (fun i => ((j i:ℕ):ℝ)))
    rw [show toCoord Λ (fromCoord Λ (gridSite a) + fromCoord Λ (fun i => ((j i:ℕ):ℝ))) =
      toCoord Λ (fromCoord Λ (gridSite a)) + toCoord Λ (fromCoord Λ (fun i => ((j i:ℕ):ℝ))) from Matrix.mulVec_add ..,
      toCoord_fromCoord,toCoord_fromCoord]
    funext i
    have lpos : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    have qpos : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    by_cases hi : i = 0
    · subst i
      simp [gridSite,trialCenter,copySite,trialAxis,finProdFinEquiv,Pi.smul_apply,smul_eq_mul]
      change (l:ℝ) * ((((a:ℕ) + q*(j 0:ℕ) : ℕ):ℝ) / ((q:ℝ)*l)) = _
      push_cast
      field_simp
    · simp [gridSite,trialCenter,copySite,trialAxis,hi,Pi.smul_apply,smul_eq_mul]
      change (l:ℝ) * (((j i:ℕ):ℝ) / l) = _
      field_simp
  exact (toCoord_fromCoord S _).symm.trans (congrArg (toCoord S) h)

/-- The sum of the squares of the orbitals is the periodic density of the smeared unit charges. -/
theorem TrialBump.density_eq_occupied {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l)
    (θ : Cell) : (∑ a : TrialSites q l, (b.orbital l hl a θ)^2) =
      smearedCharge (Λ.supercell l hl) b.cloud (clampedCharges (occupiedMotif Λ q hq) l hl) θ := by
  classical
  rw [← (copySiteEquiv q l).sum_comp]
  simp only [b.orbital_sq hq hl]
  change (∑ ja : (Fin 3 → Fin l) × Fin q, periodizedSmear _ _ (θ-toCell (trialCenter (copySite ja)))) = _
  simp only [smearedCharge,clampedCharges,List.map_map,Function.comp_def,Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  rintro ⟨j,a⟩ _
  rw [center_copy Λ hq hl]
  exact (one_mul _).symm

end ThermalCrystals.Interacting

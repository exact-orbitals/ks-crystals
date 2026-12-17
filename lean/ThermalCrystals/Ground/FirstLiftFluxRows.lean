import ThermalCrystals.Ground.FirstLiftCutColumn

/-! # Localized kinetic rows for one differentiated receiver drift -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open LiftRegularity
open private firstLift_column_gradient firstLift_column_mass firstLift_column_read
  firstLift_weak_axes from ThermalCrystals.Ground.FirstLiftCutColumn
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {d : ℕ} {r s ε κ A : ℝ} {V : List (Fin 3) → PartialWaveSpace d × Phys → H}

/-- Column of a localized, already differentiated receiver mode. -/
def firstLiftFluxRow {n : ℕ} (φ : Cutoff n) («ω» : Cutoff 3) (f : Space n × Phys → H) :
    Column n (Column 3 H) :=
  jetColumn (mixedSlice (firstLiftCutRow φ «ω» f))

/-- One pre-cell bound for the value and each difference in direction i. -/
def firstLiftFluxRowCost (d : ℕ) (r ε κ A : ℝ) (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (i : Fin (2*d+3)) : ℝ :=
  let M := firstLiftReceiverMass d r ε κ A
  let N := firstLiftCartesianMass d r ε κ A
  let b := firstLiftCutFactor φ «ω»
  let e := firstLiftCutFactor (cutDeriv i φ) «ω»
  Real.sqrt (b^2*M) + Real.sqrt (2*(e^2*M+b^2*N))

theorem FirstLiftOrdered.flux_row (src : FirstLiftOrdered d r s ε κ A V)
    (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 (r/2)) (hω : tsupport «ω» ⊆ ball 0 s)
    (w : List (Fin 3)) (hw : w.length < 2) (t : Fin 3) (i : Fin (2*d+3)) :
    let u := firstLiftFluxRow φ «ω» (V (t::w))
    let B := firstLiftFluxRowCost d r ε κ (2^w.length*A) φ «ω» i
    (∀ᵐ x ∂volume, ⇑(u x) =ᵐ[volume] fun y => firstLiftCutRow φ «ω» (V (t::w)) (x,y)) ∧
    ‖u‖ ≤ B ∧ ∀ h, ‖difference (EuclideanSpace.single i 1) h u‖ ≤ B := by
  intro u B
  have rows := src.cut_letter φ «ω» hφ hω w hw t
  obtain ⟨m,c,_⟩ := rows i
  choose G mg cost test using fun k => (rows k).2.2
  let g := fun k => jetColumn (mixedSlice (G k))
  have weak : HasHilbertWeakGradientN u (fun k => g k) := firstLift_column_gradient m mg test
  refine ⟨firstLift_column_read m,?_,?_⟩
  · have h := (firstLift_column_mass m).trans_le c
    exact ((Real.le_sqrt (norm_nonneg u) ((sq_nonneg _).trans h)).mpr h).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · intro h
    have b := (firstLift_column_mass (mg i)).trans_le (cost i)
    exact (difference_norm_le u g weak i h).trans
      (((Real.le_sqrt (norm_nonneg (g i)) ((sq_nonneg _).trans b)).mpr b).trans
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)))

private theorem firstLift_flux_slices {n : ℕ} {F : Space n × Phys → H}
    (hf : MemLp F 2 (volume.restrict (ball 0 r ×ˢ ball 0 s))) :
    ∀ᵐ x ∂(volume : Measure (Space n)).restrict (ball 0 r),
      MemLp (fun y => F (x,y)) 2 (volume.restrict (ball 0 s)) := by
  rw [Measure.volume_eq_prod (Space n) Phys,← Measure.prod_restrict] at hf
  filter_upwards [(hf.integrable_norm_pow (by norm_num)).prod_right_ae,
    hf.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq_norm hm).2 hx

private theorem firstLift_flux_axis (src : FirstLiftOrdered d r s ε κ A V)
    (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 (r/2)) (hω : tsupport «ω» ⊆ ball 0 s)
    (t l : Fin 3) :
    let u := firstLiftFluxRow φ «ω» (V [t])
    let g := firstLiftFluxRow φ (cutDeriv l «ω») (V [t]) + firstLiftFluxRow φ «ω» (V [l,t])
    ∀ᵐ x ∂volume, ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, fderiv ℝ ψ y (EuclideanSpace.single l 1) • u x y) = -∫ y, ψ y • g x y := by
  intro u g
  let a := firstLiftFluxRow φ (cutDeriv l «ω») (V [t])
  let b := firstLiftFluxRow φ «ω» (V [l,t])
  let i : Fin (2*d+3) := 0
  have hr := src.flux_row φ «ω» hφ hω [] (by simp) t i
  have ha := src.flux_row φ (cutDeriv l «ω») hφ ((firstLift_cut_support «ω» l).trans hω)
    [] (by simp) t i
  have hb := src.flux_row φ «ω» hφ hω [t] (by simp) l i
  have prev := firstLift_flux_slices (src [] (by simp) t).2.1.1
  have succRow := firstLift_flux_slices (src [t] (by simp) l).2.1.1
  filter_upwards [hr.1,ha.1,hb.1,Lp.coeFn_add a b,
    (ae_restrict_iff' measurableSet_ball).mp prev,
    (ae_restrict_iff' measurableSet_ball).mp succRow,
    (ae_restrict_iff' measurableSet_ball).mp (src [t] (by simp) l).1] with x hu h₁ h₂ e hf hg law
  intro ψ hd hc
  let F (y : Phys) := V [t] (x,y)
  let G (y : Phys) := V [l,t] (x,y)
  let D (y : Phys) := fderiv ℝ ψ y (EuclideanSpace.single l 1)
  have lhs : (∫ y, D y • u x y) = φ x • (∫ y, D y • («ω» y • F y)) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    change u x y = «ω» y • (φ x • F y) at hy
    rw [hy,smul_comm («ω» y) (φ x),smul_comm (D y) (φ x)]
  have rhs : (∫ y, ψ y • g x y) =
      φ x • (∫ y, ψ y • (cutDeriv l «ω» y • F y + «ω» y • G y)) := by
    have ex : g x = a x + b x := e
    rw [ex,← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (a x) (b x),h₁,h₂] with y add h k
    change a x y = cutDeriv l «ω» y • (φ x • F y) at h
    change b x y = «ω» y • (φ x • G y) at k
    rw [add,Pi.add_apply,h,k,smul_comm (cutDeriv l «ω» y) (φ x),
      smul_comm («ω» y) (φ x),← smul_add,smul_comm (ψ y) (φ x)]
  change (∫ y, D y • u x y) = -∫ y, ψ y • g x y
  rw [lhs,rhs]
  by_cases hx : x ∈ ball (0 : PartialWaveSpace d) (r/2)
  · have h := firstLift_cut_partial l «ω» hω (hf hx) (hg hx) (law hx) ψ hd hc
    exact (congrArg (φ x • ·) h).trans (smul_neg _ _)
  · have zero : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h))
    rw [zero,zero_smul,zero_smul,neg_zero]

/-- The weak y gradient of the localized first receiver derivative.
The derivative of the outer cutoff is retained, including at the pole. -/
theorem FirstLiftOrdered.flux_gradient (src : FirstLiftOrdered d r s ε κ A V)
    (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 (r/2)) (hω : tsupport «ω» ⊆ ball 0 s) (t : Fin 3) :
    let u := firstLiftFluxRow φ «ω» (V [t])
    let g := fun l => firstLiftFluxRow φ (cutDeriv l «ω») (V [t]) + firstLiftFluxRow φ «ω» (V [l,t])
    ∀ᵐ x ∂volume, HasHilbertWeakGradientN (u x) (fun l => g l x) := by
  intro u g
  have axes : ∀ᵐ x ∂volume, ∀ l, ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, fderiv ℝ ψ y (EuclideanSpace.single l 1) • u x y) = -∫ y, ψ y • g l x y :=
    ae_all_iff.mpr fun l => firstLift_flux_axis src φ «ω» hφ hω t l
  filter_upwards [axes] with x h
  exact firstLift_weak_axes (g := fun l => g l x) (Lp.memLp (u x)) (fun l => Lp.memLp (g l x)) h

end ThermalCrystals.Ground

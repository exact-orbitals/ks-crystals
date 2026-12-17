import ThermalCrystals.QuotientGradientData

/-! Initial physical-gradient data for the same bounded canonical Γ ground and
actual sampled quotient, with its source normalized on every smaller ball. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Interior
open CoulombSystems ThermalCrystals.Quotient QuotientRegularity GridMinimizer

/-- This constant absorbs the explicit inverse chart radius, the cutoff derivative,
and the two ellipticity bounds. The amplitude polynomial is stated for a nonnegative
spectral gap. -/
def gradientStartConst (L : Lattice) (d b X : ℝ) : ℝ :=
  Real.sqrt (8/d*(4*cutoffGradientConst^2*b*(2*X+1)^2/(chartRadius L)^2 + 4*b*X*(2*X+1)))

theorem gradient_start_polynomial (L : Lattice) {d b X e : ℝ}
    (hd : 0 < d) (hb : 0 ≤ b) (hX : 0 ≤ X) (he : 0 ≤ e) :
    let M := X*(1+e)^5
    Real.sqrt (initialGradientSquare (energyRadius L e) d b (2*e*b*M) M) ≤
      gradientStartConst L d b X*(1+e)^6 := by
  let t := 1+e
  let A := 2*X+1
  let f := 4*cutoffGradientConst^2*b/(chartRadius L)^2
  let P := 8/d*(f*A^2+4*b*X*A)
  have hr := (chartRadius_bounds L).1
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let M := X*t^5
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcap : 2*M+1 ≤ A*t^5 := by
    dsimp [M,A]
    nlinarith only [one_le_pow₀ ht (n:=5)]
  have e1 : e ≤ t := by dsimp [t]; linarith
  have hkin : 4*cutoffGradientConst^2*b*(2*M+1)^2/(energyRadius L e)^2 ≤ f*A^2*t^11 := by
    rw [energyRadius,abs_of_nonneg he,div_pow,Real.sq_sqrt (by linarith)]
    calc
      _ = f*(2*M+1)^2*t := by dsimp [f,t]; rw [div_div_eq_mul_div]; ring
      _ ≤ f*(A*t^5)^2*t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcap _) hf) ht0
      _ = _ := by ring
  have hsource : 2*(2*e*b*M)*(2*M+1) ≤ (4*b*X*A)*t^11 := by
    calc
      _ ≤ 2*(2*t*b*M)*(A*t^5) := by gcongr
      _ = _ := by dsimp [M]; ring
  have hbound : initialGradientSquare (energyRadius L e) d b (2*e*b*M) M ≤ P*t^12 := by
    calc
      _ ≤ 8/d*(f*A^2*t^11+(4*b*X*A)*t^11) := mul_le_mul_of_nonneg_left
        (add_le_add hkin hsource) (by positivity)
      _ = P*t^11 := by dsimp [P]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 11 ≤ 12)) hP
  have hconst : P = (8/d*(4*cutoffGradientConst^2*b*(2*X+1)^2/(chartRadius L)^2 + 4*b*X*(2*X+1))) := by
    dsimp [P,A,f]; ring
  have hs := Real.sqrt_le_sqrt hbound
  rw [show t^12 = (t^6)^2 by ring,Real.sqrt_mul hP,Real.sqrt_sq (by positivity),hconst] at hs
  exact hs

/-- All physical input data, with the very same Γ ground and actual quotient. The
representative a is only required to equal g² a.e. in normalized Haar measure and
have the stated reduced-cell Hölder modulus. The field norm is for physical Lebesgue
volume, the coefficient is g², and the phase uses the physical reciprocal momentum. -/
theorem canonical_gradient_data {L : Lattice} {β d b M₀ α H : ℝ} {i₀ N : ℕ}
    {v ρ g a : Cell → ℝ} (R : GridFDRep L β 0 v ρ N) (hN : 0 < N)
    (hρ : ∀ᵐ θ ∂μcell, ρ θ ≤ M₀) (hg : IsCanonicalGridGround R i₀ g)
    (hd : 0 < d) (hb : 0 < b) (hbox : ∀ᵐ t ∂μcell, d ≤ g t^2 ∧ g t^2 ≤ b)
    (hα : 0 < α) (hH : 0 ≤ H) (hae : a =ᵐ[μcell] fun t => g t^2)
    (hhold : ∀ t s, |a t - a s| ≤ H*dist t s^α)
    (j : Fin 3 → Fin N) (n : ℕ) (c : Phys) :
    let κ := gridPoint N j
    let gap := (R.E κ).ε n - (R.E 0).ε i₀
    let r := energyRadius L gap
    let χ := fun t => (R.E κ).φ n t/(g t : ℂ)
    let phase := gaugePhase (L.momentum κ 0)
    let U := fun x => phase x*L.lift χ x
    let A := L.lift (fun t => g t^2)
    ∃ hχ : MemH1 χ, ∀ T : ℂ →L[ℝ] ℝ,
      let S := fun x => T (U x)
      let D := fun i x => T (phase x*L.lift (covGrad L κ hχ i) x)
      let F := fun x => (2*gap)*(A x*S x)
      let X := ‖T‖*max 0 (orbitalBoundConst L d b)
      let M := X*(1+gap)^5
      GradientBallData c r S D A F (L.lift a c) d (H*(invCoordLip L)^α) α
        (2*gap*b*M) (gradientStartConst L d b X*(1+gap)^6) := by
  intro κ gap r χ phase U A
  have hgap : 0 ≤ gap := sub_nonneg.mpr (hg.2.2.2.2.2 j n)
  have hf := hbox.mono fun t ht => Real.sqrt_le_iff.mpr ⟨hg.2.1 t,ht.1⟩
  have hu := hbox.mono fun t ht => Real.le_sqrt_of_sq_le ht.2
  have hel : ∀ᵐ x ∂(volume : Measure Phys), d ≤ A x ∧ A x ≤ b := by
    simpa only [Real.sq_sqrt hd.le,Real.sq_sqrt hb.le] using lifted_ground_ellipticity L
      (Real.sqrt_nonneg d) (hf.and hu)
  obtain ⟨hχ,hA,hT⟩ := grid_quotient_real_components R hN hρ hg.2.2.2.1
    (canonicalGround_memLp_top R hN hρ hg).ofReal (Real.sqrt_pos.mpr hd) hf j n c
  refine ⟨hχ,?_⟩
  intro T S D F X M
  have hX : 0 ≤ X := mul_nonneg (norm_nonneg _) (le_max_left ..)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : 0 ≤ 2*gap*b*M := by positivity
  obtain ⟨hD,hw⟩ := hT T
  have hweak : WeakBallEquation c (2*r) A F D := by
    intro η hη
    have hw' := (hw η hη.1 hη.2.1 hη.2.2).2.2
    refine hw'.trans ?_
    rw [← integral_const_mul]
    apply integral_congr_ae; filter_upwards with x
    change (2*gap)*(A x*(S x*η x)) = (2*gap)*(A x*S x)*η x
    ring
  have hF : MemLp F 2 (volume.restrict (ball c (2*r))) := (hA.fun_mul (r:=2) (hD 0).1).const_mul _
  have hχcap := canonical_orbital_bound R hN hρ hg hd hb hbox j n
  have hl := ae_lift_eq_of_ae L (hχcap.mono fun t ht => (min_eq_left ht).symm)
  have hS : ∀ᵐ x ∂volume, |S x| ≤ M := by
    filter_upwards [hl] with x hx
    change ‖L.lift χ x‖ = min ‖L.lift χ x‖ (orbitalBoundConst L d b*(1+gap)^5) at hx
    have hUx : ‖U x‖ ≤ max 0 (orbitalBoundConst L d b)*(1+gap)^5 := by
      rw [show ‖U x‖ = ‖L.lift χ x‖ by simp [U,phase,norm_gaugePhase]]
      exact (hx.le.trans (min_le_right ..)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hUx (norm_nonneg T)).trans_eq (by dsimp [M,X]; ring))
  have hFb : ∀ᵐ x ∂volume, |F x| ≤ 2*gap*b*M := by
    filter_upwards [hel,hS] with x hx hs
    simp only [F,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hgap),
      abs_of_nonneg (hd.le.trans hx.1)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hx.2 hs (abs_nonneg _) hb.le) (by positivity)).trans_eq (by ring)
  have hE := ball_level_energy_of_bounded_source hD hweak hA hF hd.le (ae_restrict_of_ae hel) (ae_restrict_of_ae hFb)
  have data := gradient_ball_data (energyRadius_bounds L gap).1 hd hb.le hK hM hα hH hae
    (hbox.mono fun _ hx => hx.1) hhold hD hE (ae_restrict_of_ae hS) hA hF (ae_restrict_of_ae hFb) hweak
  exact ⟨data.floor,data.initial.trans (mul_le_mul_of_nonneg_right (gradient_start_polynomial L hd hb.le hX hgap)
    (Real.sqrt_nonneg _)),data.subball⟩

end ThermalCrystals.Interior

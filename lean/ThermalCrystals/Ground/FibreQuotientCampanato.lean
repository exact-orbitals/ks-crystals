import ThermalCrystals.QuotientGradientResidualCampanato
import ThermalCrystals.QuotientGridComponents

/-!
# The Campanato gradient bound for the quotients of an arbitrary Bloch fibre

The warm development proves the interior Campanato gradient estimate
(`Interior.canonicalCampanatoGradient`) for the quotients of the sampled fibres of a finite-grid
representation. Its grid input is used only for the essential boundedness of the orbital. This
file states and proves the same estimate for one bounded weak eigenfunction in an arbitrary fibre
`κ`, divided by a positive weak bottom eigenfunction at `κ = 0`, so that it applies to every fibre
of a Bloch–Fermi–Dirac representation on the whole zone.

* `fibre_quotient_sup`: the weighted Moser bound `‖φ/g‖ ≤ C (1+λ)^5` (`Interior.orbital_bound`).
* `fibre_quotient_local_solution`, `fibre_quotient_real_components`, `fibre_gradient_data`:
  fibre copies of the grid lemmas `grid_quotient_local_solution`,
  `grid_quotient_real_components`, `canonical_gradient_data`.
* `fibre_campanato_gradient`: for ellipticity bounds `d ≤ g² ≤ b` and a Hölder representative of
  `g²`, constants `A, k` such that every such quotient has
  `PhysicalGradientControl L κ hχ λ A k`. The constants precede the potential, the fibre and
  the band.
-/

open MeasureTheory Filter Set Metric Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Ground
open ThermalCrystals.Quotient QuotientRegularity Interior CoulombSystems

/-- Fibre version of `grid_quotient_local_solution`. -/
theorem fibre_quotient_local_solution {L : Lattice} {v g : Cell → ℝ} {κ : Fin 3 → ℝ}
    {φ : Cell → ℂ} {ε m ε₀ : ℝ} (hφ : IsWeakEigen L v κ φ ε) (hφB : MemLp φ ∞ μcell)
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (hm : 0 < m)
    (hfloor : ∀ᵐ θ ∂μcell, m ≤ g θ) (c : Phys) :
    let k := L.momentum κ 0
    let d := ε - ε₀
    let B := Metric.ball c (2 * QuotientRegularity.energyRadius L d)
    let χ := fun θ => φ θ / (g θ : ℂ)
    let U := fun x => gaugePhase k x * L.lift χ x
    let w := L.lift (fun θ => (g θ : ℂ)^2)
    ∃ hχ : MemH1 χ,
      let D := fun i x => gaugePhase k x * L.lift (covGrad L κ hχ i) x
      MemLp U 2 (volume.restrict B) ∧
      (∀ i, MemLp (D i) 2 (volume.restrict B)) ∧
      ∀ (ψ : Phys → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        (∀ i, (∫ x, conj (D i x) * ψ x) = -(∫ x, conj (U x) * physicalPartial ψ i x)) ∧
        (∑ i, ∫ x, w x * (conj (D i x) * physicalPartial ψ i x)) =
          (2 * (d : ℂ)) * ∫ x, w x * (conj (U x) * ψ x) := by
  let d := ε - ε₀
  let a := fun i => toCoord L c i - 1/2
  have hwin : Metric.ball c (2 * QuotientRegularity.energyRadius L d) ⊆ chartWindow L a := by
    intro x hx i
    exact (Ioo_subset_Ioc_self (QuotientRegularity.double_ball_subset_chart L c
      (QuotientRegularity.energyRadius_bounds L d).2.1 hx i))
  have hmon := Measure.restrict_mono_set (μ := (volume : Measure Phys)) hwin
  obtain ⟨hχ, heq⟩ := weak_quotient_equation hg hφ hgB hφB hm hfloor
  refine ⟨hχ, (gauged_lift_memLp hχ.1 L κ a).mono_measure hmon, fun i =>
    (gauged_lift_memLp (Lp.memLp (covGrad L κ hχ i)) L κ a).mono_measure hmon, ?_⟩
  intro ψ hψ hc hs
  exact ⟨fun i => gauged_lift_weakDerivative L κ a hχ i hψ hc (hs.trans hwin),
    localGauge_weakEquation L κ a _ hχ _ heq hψ hc (hs.trans hwin)⟩

/-- Fibre version of `grid_quotient_real_components`. -/
theorem fibre_quotient_real_components {L : Lattice} {v g : Cell → ℝ} {κ : Fin 3 → ℝ}
    {φ : Cell → ℂ} {ε m ε₀ : ℝ} (hφ : IsWeakEigen L v κ φ ε) (hφB : MemLp φ ∞ μcell)
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (hm : 0 < m)
    (hfloor : ∀ᵐ θ ∂μcell, m ≤ g θ) (c : Phys) :
    let k := L.momentum κ 0
    let d := ε - ε₀
    let B := Metric.ball c (2 * QuotientRegularity.energyRadius L d)
    let χ := fun θ => φ θ / (g θ : ℂ)
    let U := fun x => gaugePhase k x * L.lift χ x
    let a := L.lift (fun θ => (g θ)^2)
    ∃ hχ : MemH1 χ,
      let D := fun i x => gaugePhase k x * L.lift (covGrad L κ hχ i) x
      MemLp a ∞ (volume.restrict B) ∧ ∀ T : ℂ →L[ℝ] ℝ,
        (∀ i, HasWeakPartialOn (fun x => T (U x)) (fun x => T (D i x)) B i) ∧
        ∀ η : Phys → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ B →
          (∀ i, Integrable (fun x => a x * (T (D i x) * fderiv ℝ η x (EuclideanSpace.single i 1)))) ∧
          Integrable (fun x => a x * (T (U x) * η x)) ∧
          (∑ i, ∫ x, a x * (T (D i x) * fderiv ℝ η x (EuclideanSpace.single i 1))) =
            2*d*∫ x, a x * (T (U x) * η x) := by
  let d := ε - ε₀
  let b := fun i => toCoord L c i - 1/2
  have hwin : Metric.ball c (2 * QuotientRegularity.energyRadius L d) ⊆ chartWindow L b := by
    intro x hx i
    exact Ioo_subset_Ioc_self (QuotientRegularity.double_ball_subset_chart L c
      (QuotientRegularity.energyRadius_bounds L d).2.1 hx i)
  have hz := (memLp_lift_window (hgB.fun_mul (r := ∞) hgB) L b).mono_measure
    (Measure.restrict_mono_set volume hwin)
  have ha : MemLp (L.lift (fun θ => (g θ)^2)) ∞
      (volume.restrict (Metric.ball c (2 * QuotientRegularity.energyRadius L d))) := by
    convert hz.continuousLinearMap_comp Complex.reCLM using 1
    ext x
    simp [Lattice.lift, pow_two, Complex.mul_re]
  obtain ⟨hχ,hU,hD,hweak⟩ := fibre_quotient_local_solution hφ hφB hg hgB hm hfloor c
  refine ⟨hχ, ha, fun T => ?_⟩
  have h := real_component_weak_equation Metric.isOpen_ball ha hU hD
    (d := d) (fun ψ hψ hc hs => by
      simpa only [Lattice.lift, Complex.ofReal_pow] using (hweak ψ hψ hc hs)) T
  exact h

/-- The weighted Moser bound for one fibre quotient. -/
theorem fibre_quotient_sup {L : Lattice} {v g : Cell → ℝ} {κ : Fin 3 → ℝ}
    {φ : Cell → ℂ} {ε ε₀ d b : ℝ} (hφ : IsWeakEigen L v κ φ ε) (hφB : MemLp φ ∞ μcell)
    (hunit : (∫ x, ‖φ x‖^2 ∂μcell) = 1)
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀) (hpos : ∀ x, 0 ≤ g x)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (hd : 0 < d) (hb : 0 < b)
    (hbox : ∀ᵐ x ∂μcell, d ≤ g x^2 ∧ g x^2 ≤ b) (hgap : ε₀ ≤ ε) :
    ∀ᵐ x ∂μcell, ‖φ x / (g x : ℂ)‖ ≤ orbitalBoundConst L d b * (1 + (ε - ε₀))^5 := by
  let χ := fun x => φ x/(g x:ℂ)
  have hgb : MemLp (fun x => g x^2) ∞ μcell := by
    have h := hgB.fun_mul (r := ∞) hgB
    convert h.continuousLinearMap_comp Complex.reCLM using 1
    ext x; simp [pow_two, Complex.mul_re]
  have hfloor : ∀ᵐ x ∂μcell, Real.sqrt d ≤ g x :=
    hbox.mono fun x hx => (Real.sqrt_le_iff.mpr ⟨hpos x,hx.1⟩)
  obtain ⟨hχ,he⟩ := weak_quotient_equation hg hφ hgB hφB (Real.sqrt_pos.mpr hd) hfloor
  have hinv := memLp_top_inv_of_floor hg.1.1 (Real.sqrt_pos.mpr hd) hfloor
  have hχB : MemLp χ ∞ μcell := by
    simpa only [χ,div_eq_mul_inv] using hφB.fun_mul (r := ∞) hinv
  have hunit' : (∫ x, g x^2*‖χ x‖^2 ∂μcell) = 1 := by
    apply Eq.trans _ hunit
    apply integral_congr_ae
    filter_upwards [hfloor] with x hx
    have hne := ((Real.sqrt_pos.mpr hd).trans_le hx).ne'
    simp only [χ,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]
    field_simp [hne]
  exact orbital_bound L κ hd hb hgb hbox hχ hχB (sub_nonneg.mpr hgap) hunit'.le he

/-- Fibre version of `canonical_gradient_data`: all physical input data of the scalar
gradient iteration for one quotient of one fibre. -/
theorem fibre_gradient_data {L : Lattice} {v g a : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ}
    {ε ε₀ d b α H : ℝ} (hφ : IsWeakEigen L v κ φ ε) (hφB : MemLp φ ∞ μcell)
    (hunit : (∫ x, ‖φ x‖^2 ∂μcell) = 1)
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀) (hpos : ∀ x, 0 ≤ g x)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (hgap' : ε₀ ≤ ε)
    (hd : 0 < d) (hb : 0 < b) (hbox : ∀ᵐ t ∂μcell, d ≤ g t^2 ∧ g t^2 ≤ b)
    (hα : 0 < α) (hH : 0 ≤ H) (hae : a =ᵐ[μcell] fun t => g t^2)
    (hhold : ∀ t s, |a t - a s| ≤ H*dist t s^α) (c : Phys) :
    let gap := ε - ε₀
    let r := energyRadius L gap
    let χ := fun t => φ t/(g t : ℂ)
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
  intro gap r χ phase U A
  have hgap : 0 ≤ gap := sub_nonneg.mpr hgap'
  have hf := hbox.mono fun t ht => Real.sqrt_le_iff.mpr ⟨hpos t,ht.1⟩
  have hu := hbox.mono fun t ht => Real.le_sqrt_of_sq_le ht.2
  have hel : ∀ᵐ x ∂(volume : Measure Phys), d ≤ A x ∧ A x ≤ b := by
    simpa only [Real.sq_sqrt hd.le,Real.sq_sqrt hb.le] using lifted_ground_ellipticity L
      (Real.sqrt_nonneg d) (hf.and hu)
  obtain ⟨hχ,hA,hT⟩ := fibre_quotient_real_components hφ hφB hg hgB (Real.sqrt_pos.mpr hd) hf c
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
  have hχcap := fibre_quotient_sup hφ hφB hunit hg hpos hgB hd hb hbox hgap'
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


/-- **Fibre Campanato gradient bound.** For ellipticity bounds `d ≤ g² ≤ b` and a Hölder
representative of `g²`, one polynomial bound on the physical covariant gradient of every quotient
of every bounded normalized weak eigenfunction in every fibre. -/
theorem fibre_campanato_gradient (L : Lattice) {d b α H : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hα : 0 < α) (hα4 : α ≤ 1/4) (hH : 0 ≤ H) :
    ∃ A ≥ (0:ℝ), ∃ k : ℕ, ∀ {v g a : Cell → ℝ} {κ : Fin 3 → ℝ} {φ : Cell → ℂ} {ε ε₀ : ℝ},
      IsWeakEigen L v κ φ ε → MemLp φ ∞ μcell → (∫ x, ‖φ x‖^2 ∂μcell) = 1 →
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀ → (∀ x, 0 ≤ g x) →
      MemLp (fun x => (g x : ℂ)) ∞ μcell → ε₀ ≤ ε →
      (∀ᵐ z ∂μcell, d ≤ g z^2 ∧ g z^2 ≤ b) →
      a =ᵐ[μcell] (fun z => g z^2) → (∀ x y, |a x-a y| ≤ H*dist x y^α) →
      ∀ {χ : Cell → ℂ}, χ =ᵐ[μcell] (fun x => φ x / (g x : ℂ)) → ∀ hχ : MemH1 χ,
      PhysicalGradientControl L κ hχ (ε - ε₀) A k := by
  have h : ScalarBallGradientEstimate := fun _ _ _ hd hJ ha ha1 =>
    GradientIteration.gradient_bound_of_ball_data hd hJ ha ha1
  let J := H*(invCoordLip L)^α
  have hJ : 0 ≤ J := mul_nonneg hH (Real.rpow_nonneg (invCoordLip_nonneg L) _)
  obtain ⟨Z,hZ,Hscalar⟩ := h d J α hd hJ hα (by linarith)
  let X (T : ℂ →L[ℝ] ℝ) := ‖T‖*max 0 (orbitalBoundConst L d b)
  let C (T : ℂ →L[ℝ] ℝ) := Z*(gradientStartConst L d b (X T) + 2*b*X T)
  have hX T : 0 ≤ X T := mul_nonneg (norm_nonneg _) (le_max_left _ _)
  have hC T : 0 ≤ C T := mul_nonneg hZ.le (add_nonneg (Real.sqrt_nonneg _) (by
    exact mul_nonneg (mul_nonneg (by norm_num) hb.le) (hX T)))
  refine ⟨C Complex.reCLM+C Complex.imCLM,add_nonneg (hC _) (hC _),6,?_⟩
  intro v g a κ φ ε ε₀ hφ hφB hunit hg hpos hgB hgap' hbox heq hh χ hr hχ
  let gap := ε - ε₀
  have hgap : 0 ≤ gap := sub_nonneg.mpr hgap'
  let r := energyRadius L gap
  have hr0 := (energyRadius_bounds L gap).1
  have hr1 : r ≤ 1 := ((energyRadius_bounds L gap).2.1.trans (chartRadius_bounds L).2.1).trans (by norm_num)
  let raw := fun x => φ x / (g x : ℂ)
  let phase := gaugePhase (L.momentum κ 0)
  let rawH : MemH1 raw := GridMinimizer.memH1_congr_ae hr hχ
  let Gv (i : Fin 3) (x : Phys) := phase x * L.lift (covGrad L κ rawH i : Cell → ℂ) x
  let u (x : Phys) := phase x * L.lift raw x
  let A := L.lift (fun t => g t^2)
  have component (T : ℂ →L[ℝ] ℝ) (i : Fin 3) : ∀ᵐ x ∂volume, |T (Gv i x)| ≤ C T*(1+gap)^6 := by
    let D := fun j x => T (Gv j x)
    let S := fun x => T (u x)
    let F := fun x => (2*gap)*(A x*S x)
    let K := 2*gap*b*(X T*(1+gap)^5)
    let E := gradientStartConst L d b (X T)*(1+gap)^6
    have hK : 0 ≤ K := by dsimp [K]; positivity [hX T]
    have Hdata (c : Phys) : ∃ a₀, GradientBallData c r S D A F a₀ d J α K E := by
      obtain ⟨_,hh'⟩ := fibre_gradient_data hφ hφB hunit hg hpos hgB hgap' hd hb hbox hα hH heq hh c
      exact ⟨L.lift a c,hh' T⟩
    have hp := Hscalar hr0 hr1 hK Hdata
    have hpower : gap*(1+gap)^5 ≤ (1+gap)^6 := by
      have he : gap ≤ 1+gap := by linarith
      simpa only [pow_succ (1+gap) 5,mul_comm gap _] using
        mul_le_mul_of_nonneg_left he (pow_nonneg (by linarith) 5)
    have hsrc : K ≤ (2*b*X T)*(1+gap)^6 := by
      exact (show K = (2*b*X T)*(gap*(1+gap)^5) by dsimp [K]; ring).le.trans
        (mul_le_mul_of_nonneg_left hpower (by positivity [hX T]))
    have hbound : Z*(E+K) ≤ C T*(1+gap)^6 := by
      apply (mul_le_mul_of_nonneg_left (add_le_add_right hsrc E) hZ.le).trans_eq
      dsimp [C,E]; ring
    filter_upwards [hp] with x hx
    have hcoord := PiLp.norm_apply_le (derivativeField D x) i
    rw [field_coord] at hcoord
    exact hcoord.trans (hx.trans hbound)
  intro i c
  apply ae_restrict_of_ae
  have hD : covGrad L κ hχ i = covGrad L κ rawH i := by
    apply covGrad_eq_of_coeff
    intro t
    rw [coeff_covGrad,coeff_congr_ae hr]
  filter_upwards [component Complex.reCLM i,component Complex.imCLM i] with x hre him
  change ‖phase x * L.lift (covGrad L κ hχ i : Cell → ℂ) x‖ ≤ _*(1+|gap|)^6
  rw [hD,abs_of_nonneg hgap]
  exact (Complex.norm_le_abs_re_add_abs_im (Gv i x)).trans
    ((add_le_add hre him).trans_eq (by rw [add_mul]))

end ThermalCrystals.Ground

import ThermalCrystals.SharedWardKineticStress
import ThermalCrystals.GibbsExteriorSampling
import ThermalCrystals.SharedFoldedDensityCoherence


/-! The squared relative-coordinate marginal of any finite-volume many-body
H² wave has a continuous density. The two opposite momentum shifts implement
the shear between one physical tag and its separation from another. -/
noncomputable section
open MeasureTheory Set Complex
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.SharedWard
variable {N : ℕ}
local notation "Mode" => Fin 3 → ℤ

private theorem relative_frequency_energy (S : Lattice) (i : Fin N) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    Summable (fun p : SectorSpin N × SectorFreq N => (primitiveWeight (p.2 i)*‖sectorCoeff S u p.1 p.2‖)^2) := by
  let c := kinCoercConst S
  have hc : 0<c := kinCoercConst_pos S
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by intro j _; simp
  let K := 7+c⁻¹
  rw [summable_prod_of_nonneg fun _ => sq_nonneg _]
  refine ⟨fun s => ?_,Summable.of_finite⟩
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ((hu s).mul_left (K^2))
  intro n
  have kin := kin_ge_of_mem_BZ S h0 (n i)
  have kin' := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => S.kin 0 (n j)) (fun j _ => kin_nonneg S 0 (n j)) (Finset.mem_univ i)
  change S.kin 0 (n i) ≤ sectorSymbol S n at kin'
  change c*(∑ j, (n i j:ℝ)^2)-6*c ≤ S.kin 0 (n i) at kin
  have x : (∑ j, (n i j:ℝ)^2) ≤ 6 + (sectorSymbol S n)/c := by
    apply (mul_le_mul_iff_of_pos_right hc).mp
    rw [add_mul,div_mul_cancel₀ _ hc.ne']
    linarith
  have wt : primitiveWeight (n i) ≤ K*(1+2*sectorSymbol S n) := by
    dsimp only [K,primitiveWeight]
    rw [div_eq_mul_inv] at x
    nlinarith [inv_nonneg.mpr hc.le,sectorSymbol_nonneg S n,
      mul_nonneg (sectorSymbol_nonneg S n) (inv_nonneg.mpr hc.le)]
  have sqbd := pow_le_pow_left₀ (primitiveWeight_pos _).le wt 2
  rw [mul_pow] at sqbd ⊢
  exact (mul_le_mul_of_nonneg_right sqbd (sq_nonneg _)).trans_eq (by ring)

/-- The continuous bound here is at a single supercell size. It controls
removal of the collision regulator without asserting a uniform pair ceiling. -/
theorem relative_square_fourier (S : Lattice) (i j : Fin N) (ne : j≠i) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) :
    ∃ d : Cell → ℝ, Integrable d μcell ∧
      Summable (fun k => (primitiveWeight k*‖coeff (fun x => (d x:ℂ)) k‖)^2) ∧
      Measure.map (fun q : SectorConfig N => (q i).1-(q j).1)
      ((fermionConfigMeasure S N).withDensity fun q => ENNReal.ofReal (‖u q‖^2)) =
      μcell.withDensity (fun x => ENNReal.ofReal (d x)) := by
  let μ := fermionConfigMeasure S N
  let V q := ENNReal.ofReal (‖u q‖^2)
  let δ (q : SectorConfig N) := (q i).1-(q j).1
  let ν := Measure.map δ (μ.withDensity V)
  have md : Measurable δ := by dsimp only [δ]; fun_prop
  have sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  let : IsFiniteMeasure (μ.withDensity V) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable sq.aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)).mpr sq)
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have qm : QuasiMeasurePreserving δ μ μcell := by
    cases N with
    | zero => exact i.elim0
    | succ n =>
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
      exact PhysicalBoundary.exterior_centered_tag S i (fun q => (q k).1) (measurable_fst.comp (measurable_pi_apply k))
  have ac : ν ≪ μcell := (qm.mono_left (withDensity_absolutelyContinuous μ V)).absolutelyContinuous
  let d (x : Cell) := (ν.rnDeriv μcell x).toReal
  have idn : Integrable d μcell := integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (μ:=ν) (ν:=μcell) (measure_ne_top _ _))
  let I := SectorSpin N × SectorFreq N
  let a (p : I) := sectorCoeff S u p.1 p.2
  let b (p : I) := p.2 i
  let e (k : Mode) : I ≃ I := (Equiv.refl (SectorSpin N)).prodCongr (Equiv.addRight (Pi.single i k + Pi.single j (-k)))
  have shift k p : b (e k p)=b p+k := by
    change ((p.2 + (Pi.single i k + Pi.single j (-k)) : SectorFreq N) i) = p.2 i+k
    simp [ne.symm]
  let c (k : Mode) := coeff (fun x => (d x:ℂ)) k
  have raw (k : Mode) : HasSum (fun p : I => conj (a (e k p))*a p) (c (-k)) := by
    let T := tagModeKet S i (-k) (tagModeKet S j k u)
    have eqn : (∫ x, UnitAddTorus.mFourier k x ∂ν) = inner ℂ T u := by
      rw [show ν = _ from rfl,integral_map md.aemeasurable (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),L2.inner_def]
      apply integral_congr_ae
      filter_upwards [tagModeKet_ae S i (-k) (tagModeKet S j k u),tagModeKet_ae S j k u] with q h g
      have one (t : ℤ) (x y : UnitAddCircle) : fourier (T:=1) t (x-y)=fourier (T:=1) t x*fourier (T:=1) (-t) y := by
        rw [sub_eq_add_neg,fourier_apply,smul_add,smul_neg,AddCircle.toCircle_add,Circle.coe_mul,
          ←fourier_apply,←neg_smul,←fourier_apply]
      have phase (x y : Cell) : UnitAddTorus.mFourier k (x-y) = UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
        simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Pi.sub_apply,Pi.neg_apply,one,Finset.prod_mul_distrib]
      simp only [T,h,g,δ,phase,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,
        RCLike.inner_apply,tagMode,UnitAddTorus.mFourier_neg,map_mul,starRingEnd_self_apply,
        Complex.ofReal_pow]
      rw [← Complex.conj_mul' (u q)]
      ring
    have rhs : c (-k) = inner ℂ T u := by
      rw [←eqn,←integral_rnDeriv_smul ac]
      unfold c coeff
      simp only [neg_neg]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by change _ = (d x:ℂ)*_; ring
    rw [rhs]
    apply (sector_parseval S T u).congr_fun
    intro p
    have hT : sectorCoeff S T p.1 p.2 =
        sectorCoeff S u p.1 (p.2 + (Pi.single i k + Pi.single j (-k))) := by
      rw [show T = tagModeKet S i (-k) (tagModeKet S j k u) from rfl, tagModeKet_coeff,
        tagModeKet_coeff, neg_neg, add_assoc]
    rw [hT]
    rfl
  have z := (folded_coherence_square b e shift a (fun k => c (-k)) raw (relative_frequency_energy S i u hu)).1
  have norm : Summable (fun k => (primitiveWeight k*‖c k‖)^2) := by
    apply ((Equiv.neg Mode).summable_iff.mpr z).congr
    intro k
    simp [primitiveWeight]
  refine ⟨d,idn,norm,(Measure.withDensity_rnDeriv_eq _ _ ac).symm.trans (withDensity_congr_ae ?_)⟩
  exact (Measure.rnDeriv_lt_top ν μcell).mono fun x hx => (ENNReal.ofReal_toReal hx.ne).symm

end ThermalCrystals.SharedWard

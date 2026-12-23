module

public import ThermalCrystals.CountTrial
public import ThermalCrystals.CountCoreGain
public import ThermalCrystals.CountSelectedKinetic
public import ThermalCrystals.CountOccupiedKinetic

/-! # The trial construction with its constants

The trial states of all charts are chosen on one ball, with constants that depend only on the
primitive lattice. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Metric Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Crowding
open Interacting RadialCountCutoff SmoothMultiplier

/-- **The trial construction.** There are constants depending only on the primitive lattice such
that for every large supercell, every ball and every count there are a radius `t` and a cutoff with
the following properties. The electrons in the inner ball gain at least `K² / (256 r)` in repulsion
where the cutoff is not zero, up to the bound `lowInnerCountBound`; the postselected mass and the
kinetic energy of the cutoff are controlled; the new inside orbitals have bounded kinetic energy in
every chart; the outside electrons keep their reduced density matrix; and the variational comparison
holds with the trial operator, which has trace `p` on the antisymmetric sector. -/
theorem exists_count_trial (Λ : Lattice) :
    ∃ (u : Phys → ℝ) (U W C A D : ℝ), UnitBump u ∧ (∀ x, |u x|≤U) ∧ GreenSmear 1 (fun x => u x^2) ∧
    8≤W ∧ 0≤C ∧ 0≤A ∧ 0≤D ∧ ∀ (r : ℝ) (hr : 0<r),
    ∃ ζ : NeutralSmear, GreenSmear (W*r) ζ.profile ∧
    let lo := (2*W+2)*r
    let a := lo+3*r
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1≤l) (M : NeutralMotif Λ) (β : ℝ) (B : GibbsCell M β l hl)
      (z : Phys) (K α b : ℝ), 4≤K → 0<b →
      let S := Λ.supercell l hl
      let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
      let ν := B.configurationLaw
      let H := {x : SectorConfig (M.q*l^3) | K ≤ electronCount (torusBall S z r) x ∧
        electronCount (torusBall S z (2*a)) x ≤ b}
      let tail := {x : SectorConfig (M.q*l^3) | b ≤ electronCount (torusBall S z (2*a)) x}
      let leak := Real.exp (-(1/2:ℝ)*K^(1+α))
      ∃ t ∈ Icc lo (lo+r), ∃ (L : Cell → Phys), Measurable L ∧
        (∀ q ∈ closedBall z (2*a), L (greenProjection S q)=q) ∧
        (∀ y, ‖y-z‖≤2*r → ∀ q, (bumpRoot u (clippedRadius z t W r y) y q)^2=ζ.profile (q-y)) ∧
        ∃ (banks : CountChartTrials B L z t W r ℓ C) (f : Rep (M.q*l^3)) (J : Derivatives S f)
          (hf : ∀ x, |f x|≤1) (ht : 2*r < t) (ha : 0 < a),
          (∀ x, f x = if 2 ≤ electronCount (torusBall S z t) x then
            cutoff K α b (countProfile_cartesian S z hr) (countProfile_cartesian S z ha)
              (collarProfile_cartesian S z ℓ hr ht) x else 0) ∧
          (∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), f (x ∘ σ) = f x) ∧
          let p := ((B.truncatedLaw f) univ).toReal
          let d := fun x : SectorConfig (M.q*l^3) => ∑ ij ∈ radialCorePairs (torusBall S z (2*r)) x,
            (B.green ((x ij.2).1-(x ij.1).1)-radialBumpPair S B.green ζ (x ij.2).1 (x ij.1).1)
          (3/4)*ν.real H≤p+leak ∧ (∀ᵐ x ∂ν, 0≤d x) ∧
          ENNReal.ofReal ((K^2/(256*r))*(p-leak))≤∫⁻ x, ENNReal.ofReal ((f x)^2*d x) ∂ν ∧
          (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤
            4*(((K^α)^2*(D/r^2)*(2*b)+4*A*(D/ℓ^2))*(p+leak))+3*(A*(D/r^2)/b)*ν.real tail ∧
          (∀ x, f x≠0 → ∀ {n : ℕ} (ι : Fin n ↪ Fin (M.q*l^3)),
            (∀ i, (x (ι i)).1∈torusBall S z t) →
              (n:ℝ)<2*b ∧ (n:ℝ)≤r/ℓ ∧ (fun i => x (ι i)) ∈ directInsideLists S L z t W r ℓ n) ∧
          ∀ (hu : UnitBump u) (ub : ∀ x, |u x|≤U),
          (∀ {n m : ℕ} (e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)),
            let tr := banks e hu ub
            tr.IntegratedExterior ∧ tr.Interactions ∧
            (((n+2:ℕ):ℝ)≤r/ℓ → ∀ v j, tr.occupiedEnergy v j ≤
              ((∫ w, (fderiv ℝ u w (EuclideanSpace.single j 1))^2)+(Real.pi/2)^2)*
                (5*(max 1 (64*U^2)+1)^(2/3:ℝ)*(2:ℝ)^(5/3:ℝ)*(2/ℓ)^2))) ∧
          ((B.truncatedLaw f) univ ≠ 0 →
            let T := ∑' I : CrowdedLabels (M.q*l^3) 2, (((windowMultiplicity (placementChart I))⁻¹:ℝ):ℂ) •
              (banks (placementChart I) hu ub).operator f hf
            B.SectorOperatorTrace T p ∧ B.WindowComparison f J hf p T) := by
  obtain ⟨u,U,W,unit,ub,smear,hw,calibrated⟩ := exists_calibrated_inner_ball_gain
  obtain ⟨C,hC,trial⟩ := exists_ball_trial Λ
  obtain ⟨A,hA,D,hD,kin⟩ := selected_cutoff_kinetic
  refine ⟨u,U,W,C,A,D,unit,ub,smear,hw,hC,hA,hD,?_⟩
  intro r hr
  obtain ⟨ζ,hζ,shape,core⟩ := calibrated r hr
  refine ⟨ζ,hζ,?_⟩
  intro lo a
  have loPos : 2*r<lo := by dsimp [lo]; nlinarith [mul_pos hr (show 0<W by linarith)]
  have apos : 0<a := by dsimp [a]; linarith
  have inj := (greenInjectivityRadius_spec Λ).1
  have eventual : ∀ᶠ l : ℕ in atTop, 2*a/greenInjectivityRadius Λ < (l:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [core Λ,eventual] with l gain size
  intro hl M β B z K α b hK hb S ℓ ν H tail leak
  have fit : 2*a<greenInjectivityRadius S := by
    rw [window_supercell_injectivity]
    exact (div_lt_iff₀ inj).mp size
  obtain ⟨t,inI,ht,L,mL,left,banks,f,J,hf,val,cap,sym,der,old,retain,prepare⟩ :=
    trial B z hr apos loPos (le_refl a) fit K α b W hK hb (by linarith)
  refine ⟨t,inI,L,mL,left,fun y hy => shape z y t hy inI.1,banks,f,J,hf,ht,apos,val,sym,?_⟩
  intro p d
  let χ := countProfile_cartesian S z hr
  let ξ := countProfile_cartesian S z apos
  let ρ := collarProfile_cartesian S z ℓ hr ht
  let g := cutoff (N:=M.q*l^3) K α b χ ξ ρ
  have dom (x) : (f x)^2 ≤ (g x)^2 := by
    have eq : f x=if 2≤electronCount (torusBall S z t) x then g x else 0 := val x
    rw [eq]; split <;> simp [sq_nonneg]
  have ae : ∀ᵐ x ∂ν, 0 ≤ d x ∧ (K/2 < electronCount (torusBall S z (2*r)) x → K^2/(256*r) ≤ d x) :=
    B.configurationLaw_ac.ae_le (gain hl M β B z K hK)
  have gCore : ENNReal.ofReal ((K^2/(256*r))*((∫ x, (f x)^2 ∂ν)-Real.exp (-(1/2:ℝ)*K^(1+α)))) ≤
      ∫⁻ x, ENNReal.ofReal ((f x)^2*d x) ∂ν := by
    have mE : MeasurableSet {x : SectorConfig (M.q*l^3) |
        electronCount (torusBall S z (2*r)) x ≤ K/2} :=
      measurableSet_le (measurable_electronCount (measurableSet_radialCoreBall S z (2*r))) measurable_const
    have iw : Integrable (fun x => (f x)^2) ν :=
      (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ig : Integrable (fun x => (g x)^2) ν :=
      (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact ofReal_mul_mass_sub_le_lintegral mE iw (fun _ => sq_nonneg _) (by positivity)
      ((setIntegral_mono_on iw.integrableOn ig.integrableOn mE (fun x _ => dom x)).trans
        (cutoff_low_count_mass S ν z hr (by linarith) K α b hK ξ ρ))
      (ae.mono fun x hx => ⟨hx.1, fun h => hx.2 (lt_of_not_ge h)⟩)
  have mass : (∫ x, (f x)^2 ∂ν)=p := by
    change _=((B.truncatedLaw f) univ).toReal
    rw [GibbsCell.truncatedLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (f.continuous.measurable.pow_const 2).aestronglyMeasurable
  have widths := collar_width_bounds hr hb
  refine ⟨(mul_le_mul_of_nonneg_left old (by norm_num : (0:ℝ)≤3/4)).trans retain,ae.mono fun _ h => h.1,?_,?_,cap,?_⟩
  · rw [←mass]; exact gCore
  · exact kin S ν z hr apos ht widths.1 widths.2.1 (by linarith) (by linarith [inI.2]) fit K α b
        (p+leak) (by linarith) hb retain J der
  intro hu ub
  obtain ⟨charts,operator⟩ := prepare hu ub
  refine ⟨?_,operator⟩
  intro n m e tr
  refine ⟨(charts e).1,(charts e).2,?_⟩
  exact fun hit => integrated_chart_occupied_cost e hu widths.1 widths.2.1 (by linarith [inI.2]) hit tr

end ThermalCrystals.Crowding

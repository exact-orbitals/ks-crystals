module

public import ThermalCrystals.PotentialIncrementBound
public import ThermalCrystals.StateMixture

/-! The expected squared field of a mixture of eigenstates, as a function on the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Interacting

/-- If two potentials are translates of each other, so are their fields. -/
theorem field_translate_of_potential (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (X Y : List (ℝ × Cell)) (p : Cell)
    (h : ∀ q, smearedPotential S G η Y q = smearedPotential S G η X (q-p)) (θ : Cell) :
    neutralField S G η Y θ = neutralField S G η X (θ-p) := by
  have onto : Function.Surjective toCell := (IsOpenQuotientMap.piMap
    (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective
  obtain ⟨t,rfl⟩ := onto θ
  obtain ⟨b,rfl⟩ := onto p
  have sub (r : Fin 3 → ℝ) : toCell (r + -b) = toCell r - toCell b := by
    funext i
    change (((r i + -b i : ℝ) : UnitAddCircle)) = _
    rw [← sub_eq_add_neg, AddCircle.coe_sub]
    rfl
  let P := smearedPotential S G η X ∘ toCell
  have eqn : smearedPotential S G η Y ∘ toCell = fun r => P (r + -b) := by
    funext r
    simpa only [P, Function.comp_apply, sub] using h (toCell r)
  rw [← sub, neutralField_toCell, neutralField_toCell, eqn, fderiv_comp_add_right]

private theorem singleton_field_translate (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (w : ℝ) (p θ : Cell) :
    neutralField S G η [(w,p)] θ = neutralField S G η [(w,0)] (θ-p) := by
  apply field_translate_of_potential
  intro q
  simp only [smearedPotential, smearedCharge, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, sub_zero, sub_right_comm q _ p]

private theorem field_cons (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (p : ℝ × Cell) (X : List (ℝ × Cell)) (θ : Cell) :
    neutralField S G η (p :: X) θ = neutralField S G η [p] θ + neutralField S G η X θ :=
  congrFun (neutralField_superpose S hG η [p] X) θ

theorem continuous_electron_field (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {N : ℕ} (I : List (Fin N)) :
    Continuous (fun t : Cell × SectorConfig N =>
      neutralField S G η (I.map fun i => (-1,(t.2 i).1)) t.1) := by
  induction I with
  | nil => exact (neutralField_continuous S hG η []).comp continuous_fst
  | cons i I ih =>
    have single : Continuous (fun t : Cell × SectorConfig N =>
        neutralField S G η [(-1,(t.2 i).1)] t.1) := by
      have translate : (fun t : Cell × SectorConfig N => neutralField S G η [(-1,(t.2 i).1)] t.1) =
          fun t => neutralField S G η [(-1,0)] (t.1-(t.2 i).1) :=
        funext fun t => singleton_field_translate S G η (-1) (t.2 i).1 t.1
      rw [translate]
      exact (neutralField_continuous S hG η [(-1,0)]).comp
        (continuous_fst.sub (continuous_fst.comp ((continuous_apply i).comp continuous_snd)))
    simp only [List.map_cons, field_cons S hG η _ (List.map _ I)]
    exact single.add ih

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

theorem GibbsCell.continuous_configurationField (B : GibbsCell M β l hl) (η : NeutralSmear) :
    Continuous (fun t : Cell × SectorConfig (M.q*l^3) =>
      neutralField (Λ.supercell l hl) B.green η (chargeList M hl t.2) t.1) := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  simp only [chargeList, neutralField_superpose _ B.green_eq, Pi.add_apply]
  apply Continuous.add ((neutralField_continuous S B.green_eq η _).comp continuous_fst)
  simpa only [List.map_ofFn, Function.comp_def, id_eq] using
    continuous_electron_field S B.green_eq η (List.ofFn (id : Fin (M.q*l^3) → _))

/-- The expectation of the squared field at `θ`. -/
def StateMixture.expectedFieldSquare (B : StateMixture M β l hl) (η : NeutralSmear) (θ : Cell) : ℝ :=
  ∫ x, ‖neutralField (Λ.supercell l hl) B.green η (chargeList M hl x) θ‖^2 ∂B.configurationLaw

theorem StateMixture.expectedFieldSquare_nonneg (B : StateMixture M β l hl) (η : NeutralSmear)
    (θ : Cell) : 0 ≤ B.expectedFieldSquare η θ :=
  integral_nonneg fun _ => sq_nonneg _

theorem StateMixture.continuous_expectedFieldSquare (B : StateMixture M β l hl) (η : NeutralSmear) :
    Continuous (B.expectedFieldSquare η) := by
  let f := fun θ (x : SectorConfig (M.q*l^3)) =>
    ‖neutralField (Λ.supercell l hl) B.green η (chargeList M hl x) θ‖^2
  have hf : Continuous f.uncurry := (B.continuous_configurationField η).norm.pow 2
  change Continuous (fun θ => ∫ x, f θ x ∂B.configurationLaw)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := B.configurationLaw) hf isCompact_univ)

/-- The expected field energy in a compact set is the integral of the expected squared field over
that set. -/
theorem StateMixture.collar_expectedFieldSquare (B : StateMixture M β l hl) (η : NeutralSmear)
    (a : Fin 3 → ℝ) {O : Set Phys} (hO : IsCompact O) :
    let S := Λ.supercell l hl
    (∫⁻ x, ENNReal.ofReal (CubePartition.fieldEnergy O (fullSmearChart B.toGibbsCell η x a)) ∂B.configurationLaw) =
      ENNReal.ofReal (∫ v in O, B.expectedFieldSquare η (toCell (a + toCoord S v))) := by
  intro S
  let q := fun v : Phys => toCell (a + toCoord S v)
  have hc : Continuous q := by
    have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add red)
  let f := fun (x : SectorConfig (M.q*l^3)) (v : Phys) =>
    ‖neutralField S B.green η (chargeList M hl x) (q v)‖^2
  have hf : Continuous f.uncurry := ((B.continuous_configurationField η).comp
    ((hc.comp continuous_snd).prodMk continuous_fst)).norm.pow 2
  have pos (x v) : 0 ≤ f x v := sq_nonneg _
  have physical (x) : ENNReal.ofReal (CubePartition.fieldEnergy O (fullSmearChart B.toGibbsCell η x a)) =
      ∫⁻ v in O, ENNReal.ofReal (f x v) := by
    rw [fullSmearChart_energy]
    exact ofReal_integral_eq_lintegral_ofReal
      ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hO)
      (ae_of_all _ (pos x))
  have avg (v) : ENNReal.ofReal (B.expectedFieldSquare η (q v)) =
      ∫⁻ x, ENNReal.ofReal (f x v) ∂B.configurationLaw :=
    ofReal_integral_eq_lintegral_ofReal
      ((hf.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun x => pos x v)
  have int : IntegrableOn (fun v => B.expectedFieldSquare η (q v)) O volume :=
    ((B.continuous_expectedFieldSquare η).comp hc).continuousOn.integrableOn_compact hO
  simp_rw [physical]
  rw [lintegral_lintegral_swap (f := fun x v => ENNReal.ofReal (f x v)) hf.measurable.ennreal_ofReal.aemeasurable]
  simp_rw [← avg]
  exact (ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun v => B.expectedFieldSquare_nonneg η (q v))).symm

/-- The integral of the expected squared field over the supercell is the expected total squared
field. -/
theorem StateMixture.total_expectedFieldSquare (B : StateMixture M β l hl) (η : NeutralSmear) :
    let S := Λ.supercell l hl
    (∫ θ, B.expectedFieldSquare η θ ∂cellMeasure S) =
      ∫ x, (∫ θ, ‖neutralField S B.green η (chargeList M hl x) θ‖^2 ∂cellMeasure S)
        ∂B.configurationLaw := by
  intro S
  let f := fun θ (x : SectorConfig (M.q*l^3)) => ‖neutralField S B.green η (chargeList M hl x) θ‖^2
  have hc : Continuous f.uncurry := (B.continuous_configurationField η).norm.pow 2
  exact integral_integral_swap (f := f)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

end ThermalCrystals.Interacting

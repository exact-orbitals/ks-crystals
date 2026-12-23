module

public import ThermalCrystals.Ground.LiftEnergyGraph
public import ThermalCrystals.Ground.LiftDifferenceRecovery

/-! # Difference-quotient gain on the energy graph -/

@[expose] public noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace F] [CompleteSpace H] in
/-- A constant fibre map commutes with spatial translation of L² columns. -/
theorem translate_compLp (I : F →L[ℝ] H) (a : Euclid n) (z : Column n F) :
    I.compLpL 2 volume (translate a z) = translate a (I.compLpL 2 volume z) := by
  apply Lp.ext
  have shift := (measurePreserving_add_right (volume : Measure (Euclid n)) a).quasiMeasurePreserving.ae_eq_comp
    (I.coeFn_compLpL z)
  filter_upwards [I.coeFn_compLpL (translate a z),translate_ae a z,
    translate_ae a (I.compLpL 2 volume z),shift] with x hx hv ht hs
  change (I.compLpL 2 volume z) (x+a) = I (z (x+a)) at hs
  rw [hx,hv,ht,hs]

/-- Translation on L² as a linear isometric equivalence. -/
def translationEquiv (a : Euclid n) : Column n H ≃ₗᵢ[ℝ] Column n H :=
  LinearIsometryEquiv.ofSurjective (translate a) fun z =>
    ⟨translate (-a) z, by simp only [translate_add,add_neg_cancel,translate_zero]⟩

/-- Simultaneous translation of the transverse and Cartesian gradient rows. -/
def rowsTranslate (a : Euclid n) : EnergyRows n F H ≃ₗᵢ[ℝ] EnergyRows n F H :=
  LinearIsometryEquiv.withLpProdCongr 2 (translationEquiv a)
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ => translationEquiv a)

omit [CompleteSpace F] [CompleteSpace H] in
theorem valueRow_translate (I : F →L[ℝ] H) (a : Euclid n) (z : EnergyRows n F H) :
    valueRow I (rowsTranslate a z) = translate a (valueRow I z) :=
  translate_compLp I a z.fst

omit [CompleteSpace F] [CompleteSpace H] in
private theorem gradientRow_translate (a : Euclid n) (z : EnergyRows n F H) (j : Fin n) :
    gradientRow j (rowsTranslate a z) = translate a (gradientRow j z) := by
  change Real.sqrt 2 • translate a (z.snd j) = translate a (Real.sqrt 2 • z.snd j)
  rw [map_smul]

/-- Translation acts isometrically on the weak mixed domain, including its transverse form. -/
def energyTranslate (I : F →L[ℝ] H) (a : Euclid n) : energyGraph n I →ₗᵢ[ℝ] energyGraph n I where
  toLinearMap := ((rowsTranslate a).toLinearMap.comp (energyGraph n I).subtype).codRestrict _ (by
    intro z
    apply (mem_energyGraph_iff I _).mpr
    change HasHilbertWeakGradientN (valueRow I (rowsTranslate a z.val))
      (fun j => gradientRow j (rowsTranslate a z.val))
    simp only [valueRow_translate,gradientRow_translate]
    exact weakGradient_translate _ _ ((mem_energyGraph_iff I _).mp z.property) a)
  norm_map' z := (rowsTranslate a).norm_map z.val

end ThermalCrystals.Ground.LiftRegularity

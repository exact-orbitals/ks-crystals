import ThermalCrystals.Ground.LiftEnergyGraph
import ThermalCrystals.Ground.LiftDifferenceEnergy

/-! # Difference-quotient gain on the concrete mixed energy graph -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem translate_compLp (I : F →L[ℝ] H) (a : Space n) (z : Column n F) :
    I.compLpL 2 volume (translate a z) = translate a (I.compLpL 2 volume z) := by
  apply Lp.ext
  have shift := (measurePreserving_add_right (volume : Measure (Space n)) a).quasiMeasurePreserving.ae_eq
    (I.coeFn_compLpL z)
  filter_upwards [I.coeFn_compLpL (translate a z),translate_ae a z,
    translate_ae a (I.compLpL 2 volume z),shift] with x hx hv ht hs
  change (I.compLpL 2 volume z) (x+a) = I (z (x+a)) at hs
  rw [hx,hv,ht,hs]

private def translationEquiv (a : Space n) : Column n H ≃ₗᵢ[ℝ] Column n H :=
  LinearIsometryEquiv.ofSurjective (translate a) fun z =>
    ⟨translate (-a) z, by simp only [translate_add,add_neg_cancel,translate_zero]⟩

private def rowsTranslate (a : Space n) : EnergyRows n F H ≃ₗᵢ[ℝ] EnergyRows n F H :=
  LinearIsometryEquiv.withLpProdCongr 2 (translationEquiv a)
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ => translationEquiv a)

private theorem valueRow_translate (I : F →L[ℝ] H) (a : Space n) (z : EnergyRows n F H) :
    valueRow I (rowsTranslate a z) = translate a (valueRow I z) :=
  translate_compLp I a z.fst

private theorem gradientRow_translate (a : Space n) (z : EnergyRows n F H) (j : Fin n) :
    gradientRow j (rowsTranslate a z) = translate a (gradientRow j z) := by
  change Real.sqrt 2 • translate a (z.snd j) = translate a (Real.sqrt 2 • z.snd j)
  rw [map_smul]

/-- Translation acts isometrically on the weak mixed domain, including its transverse form. -/
def energyTranslate (I : F →L[ℝ] H) (a : Space n) : energyGraph n I →ₗᵢ[ℝ] energyGraph n I where
  toLinearMap := ((rowsTranslate a).toLinearMap.comp (energyGraph n I).subtype).codRestrict _ (by
    intro z
    apply (mem_energyGraph_iff I _).mpr
    change HasHilbertWeakGradientN (valueRow I (rowsTranslate a z.val))
      (fun j => gradientRow j (rowsTranslate a z.val))
    simp only [valueRow_translate,gradientRow_translate]
    exact weakGradient_translate _ _ ((mem_energyGraph_iff I _).mp z.property) a)
  norm_map' z := (rowsTranslate a).norm_map z.val

theorem energyTranslate_undo (I : F →L[ℝ] H) (a : Space n) (z : energyGraph n I) :
    energyTranslate I a (energyTranslate I (-a) z) = z := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change translate a (translate (-a) z.val.fst) = z.val.fst
    simp only [translate_add,add_neg_cancel,translate_zero]
  · apply WithLp.ofLp_injective 2
    funext j
    change translate a (translate (-a) (z.val.snd j)) = z.val.snd j
    simp only [translate_add,add_neg_cancel,translate_zero]

/-- One Cartesian derivative of the physical value belongs to the mixed domain. The
bound controls its transverse form and all its tag gradients together. The flux acts
on the transverse form, so its fiber map may include transverse derivatives. -/
theorem mixed_energy_successor (I : F →L[ℝ] H) (P : F →L[ℝ] V) (w : energyGraph n I)
    (G : Column n H) (S : Column n V) (dS : Fin n → Column n V)
    (fluxGradient : HasHilbertWeakGradientN S (fun j => dS j))
    (equation : ∀ θ : energyGraph n I,
      inner ℝ (energyTransverse I w) (energyTransverse I θ) +
        (1/2:ℝ) * ∑ j, inner ℝ (energyGradient I j w) (energyGradient I j θ) =
        inner ℝ G (energyValue I θ) + inner ℝ S (P.compLpL 2 volume (energyTransverse I θ)))
    (i : Fin n) :
    ∃ z : energyGraph n I, energyValue I z = energyGradient I i w ∧
      ‖z‖ ≤ Real.sqrt 2 * ‖G‖ + ‖P‖ * ‖dS i‖ := by
  let B := (P.compLpL 2 volume).comp (energyTransverse (n := n) I)
  have bc (a : Space n) (θ : energyGraph n I) : B (energyTranslate I a θ) = translate a (B θ) :=
    translate_compLp P a (energyTransverse I θ)
  have commute (a : Space n) (θ : energyGraph n I) :
      energyValue I (energyTranslate I a θ) = translate a (energyValue I θ) :=
    valueRow_translate I a θ.val
  have eqn (θ : energyGraph n I) :
      inner ℝ w θ = inner ℝ G (energyValue I θ) + inner ℝ S (B θ) :=
    (energy_inner I w θ).trans (equation θ)
  have test := energy_successor (n := n) (Q := energyGraph n I) (H := H) (V := V)
  have physical := test (energyTranslate I) (energyTranslate_undo I) (energyValue I) (energyGradient I)
  have boundFor := physical (energyValue_gradient I) commute B bc
  obtain ⟨z,hz,bound⟩ := boundFor w G S dS fluxGradient eqn i
  have op : ‖B‖ ≤ ‖P‖ := by
    apply ContinuousLinearMap.opNorm_le_bound B (norm_nonneg P)
    intro θ
    have point : ‖energyTransverse I θ‖ ≤ ‖θ‖ := WithLp.norm_fst_le _ θ.val
    exact (P.norm_compLp_le (energyTransverse I θ)).trans (mul_le_mul_of_nonneg_left point (norm_nonneg P))
  refine ⟨z,hz,bound.trans ?_⟩
  rw [mul_comm (Real.sqrt 2),mul_comm ‖P‖]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (energyGradient_norm_le I i) (norm_nonneg G))
    (mul_le_mul_of_nonneg_left op (norm_nonneg (dS i)))

end ThermalCrystals.Ground.LiftRegularity

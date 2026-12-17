import ThermalCrystals.Ground.OneHoleJetLiftHessianDrift
import ThermalCrystals.Ground.PhysicalOriginalForcingGradient
import ThermalCrystals.Ground.OneHoleJetLiftWindow

/-! # Split the projected increment from both localized Hessian costs

On the plateau the weighted first derivatives are derivatives of the
same padded mode. This identifies both the actual drift and the kinetic
commutator without differentiating any spectator multiplier in the tag.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private mask_slot driftSlot from ThermalCrystals.Ground.PhysicalOriginalForcingGradient
open private window_cancel from ThermalCrystals.Ground.OneHoleJetLiftWindow
open private scaled_jet from ThermalCrystals.Ground.OneHoleJetLiftHessianDrift

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem padded_rows (I : F →L[ℝ] H) (K : H →L[ℝ] H) (w b : energyGraph n I)
    (ψ φ : Cutoff n) (plateau : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (read : energyValue I b = cutColumn ψ (K.compLpL 2 volume (energyValue I w))) :
    tagMaskedColumn φ K (energyValue I w) = tagCutMap φ (energyValue I b) ∧
    ∀ i, tagMaskedColumn φ K (energyGradient I i w) = tagCutMap φ (energyGradient I i b) := by
  let v := K.compLpL 2 volume (energyValue I w)
  let g := fun i => K.compLpL 2 volume (energyGradient I i w)
  have collapse (u : Column n H) : cutColumn φ u = cutColumn φ (cutColumn ψ u) := by
    apply Lp.ext
    filter_upwards [cutColumn_ae φ u,cutColumn_ae φ (cutColumn ψ u),cutColumn_ae ψ u] with x a c d
    rw [a,c,d]
    by_cases hx : x ∈ tsupport (⇑φ)
    · rw [(plateau x hx).eq_of_nhds,one_smul]
    · simp only [image_eq_zero_of_notMem_tsupport hx,zero_smul]
  constructor
  · rw [read]
    exact collapse v
  intro i
  have a := difference_tendsto _ _ (energyValue_gradient I b) i
  rw [read] at a
  have d := cutColumn_gradient ψ v g (weakGradient_fiber K _ _ (energyValue_gradient I w))
  have eq : energyGradient I i b = cutColumn (cutDeriv i ψ) v + cutColumn ψ (g i) :=
    tendsto_nhds_unique a (difference_tendsto _ _ d i)
  change cutColumn φ (g i) = cutColumn φ (energyGradient I i b)
  rw [eq,window_cancel ψ φ i v (cutColumn ψ (g i)) plateau]
  exact collapse (g i)

private theorem drift_split (hn : 2 < n) (I : F →L[ℝ] H) (K : H →L[ℝ] H)
    (w b : energyGraph n I) (ψ φ : Cutoff n)
    (plateau : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (read : energyValue I b = cutColumn ψ (K.compLpL 2 volume (energyValue I w)))
    (κ t : ℝ) (f : Column n H) :
    tagMaskedColumn φ K (originalDriftForcing I κ (⇑f) w) =
      tagMaskedColumn φ K (f - t • energyValue I w) +
        cutColumn φ (originalDriftForcing I κ (fun x => t • energyValue I b x) b) := by
  obtain ⟨val,grad⟩ := padded_rows I K w b ψ φ plateau read
  let L := ContinuousLinearMap.id ℝ H
  have ident (u : Column n H) : tagMaskedColumn φ L u = tagCutMap φ u := by
    have idu : L.compLpL 2 volume u = u := Lp.ext (L.coeFn_compLpL u)
    change tagCutMap φ (L.compLpL 2 volume u) = _
    rw [idu]
  have slot (j : Fin n) :
      tagMaskedColumn φ K (driftSlot κ j (energyGradient I j w)) =
        tagCutMap φ (driftSlot κ j (energyGradient I j b)) := by
    rw [mask_slot hn,grad,← ident (driftSlot κ j (energyGradient I j b)),
      mask_slot hn,ident (energyGradient I j b)]
  have coe (u : Column n H) : jetColumn (⇑u) = u := by simp [jetColumn,Lp.memLp]
  have sc := scaled_jet t (Lp.memLp (energyValue I b))
  rw [coe] at sc
  change _ = _ + tagCutMap φ (originalDriftForcing I κ (fun x => t • energyValue I b x) b)
  unfold driftSlot at slot
  simp only [originalDriftForcing,coe,sc,map_add,map_sub,map_smul,map_sum,slot,val]
  abel

private theorem chart_split (I : F →L[ℝ] H) (K : H →L[ℝ] H) (w b : energyGraph n I)
    (ψ φ : Cutoff n) (plateau : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (read : energyValue I b = cutColumn ψ (K.compLpL 2 volume (energyValue I w))) :
    K.compLpL 2 volume (chartError I φ w) = chartError I φ b := by
  simp only [chartError,map_sum,map_add,map_smul,cutColumn_compLp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have s : tsupport (cutDeriv i φ) ⊆ tsupport (⇑φ) :=
    tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))
  have d : tsupport (cutDeriv i (cutDeriv i φ)) ⊆ tsupport (⇑φ) :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans s
  have first := (padded_rows I K w b ψ (cutDeriv i φ) (fun x h => plateau x (s h)) read).2 i
  have second := (padded_rows I K w b ψ (cutDeriv i (cutDeriv i φ))
    (fun x h => plateau x (d h)) read).1
  exact congrArg₂ (· + ·) first (congrArg ((1/2 : ℝ) • ·) second)


/-- Split the exact signed right-hand side of the localized weak law.
The shift is extracted once. The two remaining terms use the same padded
mode, and the kinetic commutator is subtracted. -/
theorem oneHole_lift_localized_split (hn : 2 < n) (I : F →L[ℝ] H) (K : H →L[ℝ] H)
    (w b : energyGraph n I) (ψ φ : Cutoff n)
    (plateau : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (read : energyValue I b = cutColumn ψ (K.compLpL 2 volume (energyValue I w)))
    (κ t : ℝ) (f : Column n H) :
    K.compLpL 2 volume (cutColumn φ (originalDriftForcing I κ (⇑f) w) - chartError I φ w) =
      (tagMaskedColumn φ K (f - t • energyValue I w) +
        cutColumn φ (originalDriftForcing I κ (fun x => t • energyValue I b x) b)) -
      chartError I φ b := by
  rw [map_sub,cutColumn_compLp,chart_split I K w b ψ φ plateau read]
  exact congrArg (· - chartError I φ b) (drift_split hn I K w b ψ φ plateau read κ t f)

end ThermalCrystals.Ground.LiftRegularity

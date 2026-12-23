module

public import ThermalCrystals.Ground.LiftChartEnergy
public import ThermalCrystals.Ground.TwoTagChartGradient

/-! The two Cartesian slice gradients and the spectator form value determine the two-tag energy
graph. -/

@[expose] public noncomputable section

open MeasureTheory
namespace ThermalCrystals.Ground.LiftRegularity

open ColumnRegularity

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

-- The real inner product induced by the complex inner product.
local instance flatInnerReal : InnerProductSpace ℝ K :=
  InnerProductSpace.rclikeToReal ℂ K

set_option maxHeartbeats 2000000 in
omit [CompleteSpace Q] in
/-- A square-integrable form-space representative and square-integrable weak
gradients on almost every slice give a Cartesian energy graph with the
prescribed value. -/
theorem flatGraph_of_slices (I : Q →L[ℝ] K)
    {q : Phys × Phys → Q} (mq : MemLp q 2 (volume : Measure (Phys × Phys)))
    {f : Phys × Phys → K} {dx dy : Fin 3 → Phys × Phys → K}
    (mf : MemLp f 2 (volume : Measure (Phys × Phys)))
    (mx : ∀ j, MemLp (dx j) 2 (volume : Measure (Phys × Phys)))
    (my : ∀ j, MemLp (dy j) 2 (volume : Measure (Phys × Phys)))
    (hread : (fun p => I (q p)) =ᵐ[volume] f)
    (wx : ∀ᵐ y ∂(volume : Measure Phys),
      HasHilbertWeakGradient (fun x => f (x, y)) (fun j x => dx j (x, y)))
    (wy : ∀ᵐ x ∂(volume : Measure Phys),
      HasHilbertWeakGradient (fun y => f (x, y)) (fun j y => dy j (x, y))) :
    ∃ w : energyGraph 6 I, ⇑(energyValue I w) =ᵐ[volume] fun z => f (jointTagCoords z) := by
  let μ : Measure (Euclid 6) := volume
  let J : Euclid 6 → Phys × Phys := ⇑jointTagCoords
  have hJ : MeasurePreserving J μ (volume : Measure (Phys × Phys)) := jointTagCoords_preserving
  let q₆ : Euclid 6 → Q := fun z => q (J z)
  let f₆ : Euclid 6 → K := fun z => f (J z)
  have mq₆ : MemLp q₆ 2 μ := mq.comp_measurePreserving hJ
  let u : Lp Q 2 μ := mq₆.toLp q₆
  let df (j : Fin 6) : Euclid 6 → K := fun z => Fin.addCases dx dy j (J z)
  have dx₆ (i : Fin 3) : MemLp (fun z : Euclid 6 => dx i (J z)) 2 μ :=
    (mx i).comp_measurePreserving hJ
  have dy₆ (i : Fin 3) : MemLp (fun z : Euclid 6 => dy i (J z)) 2 μ :=
    (my i).comp_measurePreserving hJ
  have md (j : Fin 6) : MemLp (df j) 2 μ := by
    refine Fin.addCases (m := 3) (n := 3) (fun i => ?_) (fun i => ?_) j
    · simpa only [df, Fin.addCases_left] using dx₆ i
    · simpa only [df, Fin.addCases_right] using dy₆ i
  let du (j : Fin 6) : Lp K 2 μ := (md j).toLp (df j)
  have hu₀ : ⇑(I.compLpL 2 μ u) =ᵐ[μ] fun z : Euclid 6 => I (u z) :=
    I.coeFn_compLpL u
  have hqu : ⇑u =ᵐ[μ] q₆ := mq₆.coeFn_toLp
  have hu₁ : (fun z : Euclid 6 => I (u z)) =ᵐ[μ] fun z => I (q₆ z) :=
    hqu.mono fun z hz => congrArg (fun a : Q => I a) hz
  have hu₂ : (fun z : Euclid 6 => I (q₆ z)) =ᵐ[μ] f₆ :=
    hJ.quasiMeasurePreserving.ae_eq_comp (g₁ := fun p : Phys × Phys => I (q p)) (g₂ := f) hread
  have hu : ⇑(I.compLpL 2 μ u) =ᵐ[μ] f₆ := hu₀.trans (hu₁.trans hu₂)
  have hdu (j : Fin 6) : ⇑(du j) =ᵐ[μ] df j := (md j).coeFn_toLp
  have weak : HasHilbertWeakGradientN f₆ df :=
    jointTag_weakGradient_of_slices (mf.locallyIntegrable (by norm_num))
      (fun j => (mx j).locallyIntegrable (by norm_num))
      (fun j => (my j).locallyIntegrable (by norm_num)) wx wy
  have W : HasHilbertWeakGradientN (⇑(I.compLpL 2 μ u)) (fun j => ⇑(du j)) :=
    weakGradient_congr_ae weak hu.symm (fun j => (hdu j).symm)
  exact ⟨energyOf I u du W, hu⟩

end ThermalCrystals.Ground.LiftRegularity

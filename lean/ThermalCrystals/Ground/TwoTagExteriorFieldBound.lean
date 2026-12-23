module

public import ThermalCrystals.Ground.TwoTagExteriorTraceEnergy
public import ThermalCrystals.Ground.MultiplierGroundSlices

/-! # The shifted energy of two tags in terms of the field on the next mask -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open Interacting ColumnRegularity SmoothMultiplier
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "X" => Euclid 6
local notation "P" => TwoColumnIndex (N-2)
local notation "μ" => (volume : Measure X)
local notation "ν" => twoTagColumnMeasure S (N-2)

/-- Mass measure of the original column on the Cartesian tag chart, localized by
the two tag cutoffs and the exterior cutoff of the next field moment. -/
def twoColumnFieldMeasure (Γ : GroundCell M l hl) (hn : 2 ≤ N) (cut : FieldTagCutoffs S)
    (x y : Cell) (δ : ℝ) : Measure (X × P) :=
  maskedColumnMeasure ((μ).prod ν) (fun w => jointTagCutoff cut.χ cut.η w.1*
    twoHoleSmoothRep (N-2) x y δ w.2.2.2.2) (Γ.twoColumnChartEntry hn)

/-- The shifted energy is bounded by the field terms on the larger mask. The hypotheses are
coordinate estimates for the unweighted tag cutoffs, exterior cutoff, field and
count.  -/
theorem twoColumn_shifted_field_bound (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Phys) (Z ζ σ : ℝ)
    (hZ : 0 ≤ Z) (hζ : 0 ≤ ζ) (cut wide : FieldTagCutoffs S)
    (gx : ∀ x ∈ tsupport cut.χ, x-c ∈ ball 0 (greenInjectivityRadius S))
    (gy : ∀ y ∈ tsupport cut.η, y-R ∈ ball 0 (greenInjectivityRadius S))
    (δ : ℝ) (m s : Rep (N-2)) (dm : FirstDerivatives S m) (ds : FirstDerivatives S s)
    (hs : ∀ q, 1 ≤ s q)
    (pm : ∀ (π : Equiv.Perm (Fin (N-2))) q, m (q ∘ π) = m q)
    (ps : ∀ (π : Equiv.Perm (Fin (N-2))) q, s (q ∘ π) = s q)
    {A B D : ℝ} (hA : 0 ≤ A+B) (hD : 0 ≤ D)
    (ht : ∀ z, (jointTagCutoff cut.χ cut.η z)^2 ≤ (jointTagCutoff wide.χ wide.η z)^2)
    (hd : ∀ z, (∑ j, (cut.delta j z)^2) ≤ A*(jointTagCutoff wide.χ wide.η z)^2)
    (he : ∀ q : SectorConfig (N-2), let x := greenProjection S c; let y := greenProjection S R
      let J := twoHoleSmoothRep (N-2) x y (2*δ); let W := twoHoleSmoothRep (N-2) x y δ
      (J q)^2 ≤ (W q)^2 ∧
      (∑ i, ∑ j, ((twoHoleSmoothFirstDerivatives S (N-2) x y (2*δ)).d i j q)^2) ≤ B*(W q)^2)
    (hf : ∀ q, (∑ i, ∑ j, (dm.d i j q)^2) ≤ D*s q)
    (hc : ∀ q, (∑ i, ∑ j, (ds.d i j q)^2) ≤ D*s q)
    (t : FieldTest) (b : Bool) :
    let x := greenProjection S c
    let y := greenProjection S R
    let g := t.spectatorCutoff b x y δ m s hs
    ENNReal.ofReal (Γ.fieldChartShiftedEnergy hn green c R Z ζ σ cut g) ≤
      ENNReal.ofReal (max (1/2:ℝ) ((2*(Z+ζ))^2+σ))*
      (ENNReal.ofReal (1+2*(A+B)+8*D)*
      t.totalBound (fun w : X × P => m w.2.2.2.2) (fun w => s w.2.2.2.2)
        (Γ.twoColumnFieldMeasure hn wide x y δ)) := by
  intro x y g
  let G := t.spectatorCutoffFirst b x y δ m s dm ds hs
  let J := twoHoleSmoothRep (N-2) x y (2*δ)
  let W := twoHoleSmoothRep (N-2) x y δ
  let dj := twoHoleSmoothFirstDerivatives S (N-2) x y (2*δ)
  let mask := jointTagCutoff cut.χ cut.η
  let next := jointTagCutoff wide.χ wide.η
  let slices (w : X × P) := cut.fieldSlices w.1 w.2.2.2.2 m s J dm ds dj
    (W w.2.2.2.2) (next w.1) A B D (hs _) (he _).1 (he _).2 (ht _) (hd _) (hf _) (hc _)
  have eq (w : X × P) : twoColumnCutoffCost cut g G w.1 w.2 = (slices w).cost t b :=
    (cut.fieldSlices_cost w.1 w.2.2.2.2 x y δ m s dm ds hs (W w.2.2.2.2) (next w.1)
      A B D (he _).1 (he _).2 (ht _) (hd _) (hf _) (hc _) t b).symm
  have qmeas : Measurable (fun w : X × P => w.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hMomentBound := t.masked_padded_envelope_bound b ((μ).prod ν) (fun w : X × P => m w.2.2.2.2)
    (fun w => s w.2.2.2.2) (fun w => mask w.1*J w.2.2.2.2) (fun w => next w.1*W w.2.2.2.2)
    (Γ.twoColumnChartEntry hn) (m.continuous.measurable.comp qmeas) (s.continuous.measurable.comp qmeas)
    (Γ.memLp_twoColumnChartEntry_mask hn wide W) hA hD slices
  let C := max (1/2:ℝ) ((2*(Z+ζ))^2+σ)
  have pos : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left ..)
  calc
    _ ≤ ENNReal.ofReal (C*Γ.fieldChartIMSCost hn cut g G) :=
      ENNReal.ofReal_le_ofReal (Γ.twoColumn_shifted_energy_le_cost hn green c R Z ζ hZ hζ g G
        (t.spectatorCutoff_perm b x y δ m s hs pm ps) cut gx gy σ)
    _ = ENNReal.ofReal C*(∫⁻ w : X × P, ENNReal.ofReal ((slices w).cost t b*
        ‖Γ.twoColumnChartEntry hn w‖^2) ∂(μ).prod ν) := by
      rw [ENNReal.ofReal_mul pos,Γ.twoColumn_cutoff_cost_trace]
      simp_rw [eq]
    _ ≤ _ := mul_le_mul_of_nonneg_left hMomentBound bot_le

end GroundCell
end ThermalCrystals.Ground

import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWindowFlip
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterFormJoin
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftColumnTransport

/-! # The exact padded receiver predecessor, including the cutoff derivative -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ContDiff
universe u

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {Q H E : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space n × Phys
attribute [local instance] GraphTransport.graphInner

set_option maxHeartbeats 850000 in
private theorem window_root (χ : Cutoff n) (η : Cutoff 3)
    {f g : Z → H} (mf : MemLp f 2 volume) (mg : MemLp (m1LetterCut χ η g) 2 volume)
    (root : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → f (x,y) = g (x,y)) :
    topZeroOuter (m1LetterCut χ η g) =
      (tagCutMap χ).compLpL 2 volume (cutColumn η (topZeroOuter f)) := by
  apply topZero_probe_ext
  intro φ hs hc b
  have c : MemLp (φ * ⇑η) 2 volume :=
    (hs.continuous.mul η.continuous).memLp_of_hasCompactSupport hc.mul_right
  rw [ColumnTransport.probe_map, ColumnTransport.probe_cut η b c, tagCutMap_apply,
    topZero_outer_probe mg hs.continuous hc,
    topZero_outer_probe mf (hs.continuous.mul η.continuous) hc.mul_right]
  apply Lp.ext
  filter_upwards [(probe b).coeFn_compLpL (topZeroSlices (m1LetterCut χ η g)),
    cutColumn_ae χ ((probe c).compLpL 2 volume (topZeroSlices f)),
    (probe c).coeFn_compLpL (topZeroSlices f),topZeroSlices_ae mf,topZeroSlices_ae mg,root]
    with x h t a u v e
  rw [h,t,a,probe_apply,probe_apply,← integral_smul]
  apply integral_congr_ae
  filter_upwards [u,v,e] with y uy vy ey
  change topZeroSlices f x y = f (x,y) at uy
  change topZeroSlices (m1LetterCut χ η g) x y = η y • χ x • g (x,y) at vy
  rw [uy,vy,Pi.mul_apply,← smul_smul,smul_comm (χ x) (φ y),smul_comm (χ x) (η y)]
  by_cases ax : x ∈ tsupport (⇑χ)
  · by_cases ay : y ∈ tsupport (⇑η)
    · rw [ey ax ay]
    · simp only [image_eq_zero_of_notMem_tsupport ay,zero_smul]
  · simp only [image_eq_zero_of_notMem_tsupport ax,zero_smul]

/-- Supply the graphs before m1_window_graph from the X-first sharp
empty graph and the localized first-letter graphs. The receiver
derivative is the sum of the transposed first letter and the derivative
of the original padded cutoff times the same empty graph. -/
theorem m1_window_padded (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (R : E ≃L[ℝ] energyGraph 3 I)
    (χ : Cutoff n) (η : Cutoff 3) {X : Set (Space n)} {Y : Set Phys}
    (hx : MeasurableSet X) (sx : tsupport (⇑χ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (U : List (Fin 3) → Z → H) (order : ∀ k, M1ModeLetter X Y U [] k)
    (mass : MemLp (m1LetterCut χ η (U [])) 2 volume) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let V := energyValue (n := n) I
    ∀ v : energyGraph n J,
    (∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → energyValue J v x y = U [] (x,y)) →
    (∀ k : Fin 3, ∃ z : energyGraph n J,
      ∀ᵐ x ∂volume, ⇑(energyValue J z x) =ᵐ[volume] fun y => η y • χ x • U [k] (x,y)) →
    ∃ (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V),
      topZeroOuter (m1LetterCut χ η (U [])) = energyValue V w ∧
      ∀ k, energyValue V (dw k) = energyGradient V k w := by
  intro J V v root first
  refine (m1_window_flip I R v).elim fun u hu => hu.elim fun f hf => ?_
  have mf := hf.1
  have val := hf.2.1
  have hit : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → f (x,y) = U [] (x,y) := by
    filter_upwards [topZeroSlices_ae mf,root] with x ex rx
    filter_upwards [ex,rx] with y ey ry ax ay
    exact ey.symm.trans ((congrArg (fun c : Column n (Column 3 H) => c x y) hf.2.2).trans (ry ax ay))
  let C := tagCutEnergyMap I inj χ
  let L := tagCutMap (H := H) χ
  have cmp : V.comp C = L.comp V := ContinuousLinearMap.ext fun z => cutEnergy_value I χ z
  let pad := fun β : Cutoff 3 => transverseMask V C L cmp (cutEnergy V β u)
  have saved (β : Cutoff 3) :
      energyValue V (pad β) = L.compLpL 2 volume (cutColumn β (energyValue V u)) :=
    (transverseMask_value V C L cmp (cutEnergy V β u)).trans
      (congrArg (fun c => L.compLpL 2 volume c) (cutEnergy_value V β u))
  have pre (k : Fin 3) : ∃ t : energyGraph 3 V,
      energyValue V t = L.compLpL 2 volume (cutColumn η (energyGradient V k u)) :=
    (first k).elim fun z rep => (m1_window_flip I R z).elim fun t ht => ht.elim fun g hg =>
      ⟨t,hg.2.1.symm.trans (m1_window_letter V u χ η hx sx sy U k (order k) mf hg.1 val hit (by
        filter_upwards [topZeroSlices_ae hg.1,rep] with x e h
        exact ((congrArg (fun c : Column n (Column 3 H) => ⇑(c x) =ᵐ[volume] fun y => g (x,y))
          hg.2.2).mp e).symm.trans h)).symm⟩
  choose t dt using pre
  refine ⟨pad η,fun k => pad (cutDeriv k η) + t k,?_,fun k => ?_⟩
  · exact (window_root χ η mf mass hit).trans
      ((congrArg (fun c => L.compLpL 2 volume (cutColumn η c)) val).trans (saved η).symm)
  · exact ((energyValue V).map_add _ _).trans
      ((congrArg₂ (· + ·) (saved (cutDeriv k η)) (dt k)).trans
        ((map_add (L.compLpL 2 volume) _ _).symm.trans
          ((congrArg (fun c => L.compLpL 2 volume c) (cutEnergy_gradient V η u k).symm).trans
            (transverseMask_gradient V C L cmp (cutEnergy V η u) k).symm)))

end ThermalCrystals.Ground.LiftRegularity

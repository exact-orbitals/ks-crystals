module

public import ThermalCrystals.Ground.TwoTagExteriorCutoffTest
public import ThermalCrystals.Ground.TwoTagExteriorEnergy
public import ThermalCrystals.Ground.MultiplierGradients

/-! # The signed and unsigned field moment spectator cutoffs and their periodic derivatives -/

@[expose] public noncomputable section
open Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier ColumnRegularity

namespace ColumnRegularity.FieldTest
/-- The signed or unsigned field test as a function of the two scalar observations. -/
def valueOnPair (t : FieldTest) (signed : Bool) (x : ℝ × ℝ) := t.value signed x.1 x.2
/-- The set where the count argument is positive. -/
private def positive : Set (ℝ × ℝ) := {x | 0<x.2}

private theorem smooth (t : FieldTest) (signed : Bool) : ContDiffOn ℝ ∞ (valueOnPair t signed) positive := by
  have B : ContDiff ℝ ∞ (fun x : ℝ × ℝ => fieldBracket x.1) :=
    (contDiff_const.add (contDiff_fst.pow 2)).sqrt (fun x => by positivity)
  have pos (x : ℝ × ℝ) : 0 < fieldBracket x.1 := Real.sqrt_pos.mpr (by positivity)
  have p := t.p_smooth.comp (B.log (fun x => (pos x).ne'))
  have q : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => t.q (Real.log x.2)) positive :=
    t.q_smooth.comp_contDiffOn (contDiff_snd.contDiffOn.log (fun x hx => ne_of_gt hx))
  cases signed
  · exact (contDiff_const.contDiffOn.mul p.contDiffOn).mul q
  · exact (((contDiff_fst.div B (fun x => (pos x).ne')).contDiffOn).mul p.contDiffOn).mul q

private theorem positive_open : IsOpen positive := isOpen_lt continuous_const continuous_snd

/-- The field-test value as a continuous function of the spectator configuration,
including the sign-recovering factor on the signed branch. -/
def spectatorWeight {n : ℕ} (t : FieldTest) (signed : Bool) (m s : Rep n) (hs : ∀ q, 1 ≤ s q) : Rep n :=
  ⟨(valueOnPair t signed) ∘ (fun q : SectorConfig n => (m q,s q)), by
    apply (smooth t signed).continuousOn.comp_continuous (m.continuous.prodMk s.continuous)
    exact fun q => (zero_lt_one.trans_le (hs q) : 0<s q)⟩

/-- The derivative of the field weight follows by differentiating the two original
periodic physical coordinate curves. Only positive values of the count are needed. -/
def spectatorWeightFirst {S : Lattice} {n : ℕ} (t : FieldTest) (signed : Bool) (m s : Rep n)
    (hm : FirstDerivatives S m) (hd : FirstDerivatives S s) (hs : ∀ q, 1 ≤ s q) :
    FirstDerivatives S (t.spectatorWeight signed m s hs) where
  d i j := ⟨fun q => fderiv ℝ (valueOnPair t signed) (m q,s q) (hm.d i j q,hd.d i j q),
    by
      let z := fun q : SectorConfig n => (m q,s q)
      have cm : Continuous (fderiv ℝ (valueOnPair t signed) ∘ z) :=
        ((smooth t signed).continuousOn_fderiv_of_isOpen positive_open (by simp)).comp_continuous
          (m.continuous.prodMk s.continuous) (fun q => (zero_lt_one.trans_le (hs q) : 0<s q))
      exact cm.clm_apply ((hm.d i j).continuous.prodMk (hd.d i j).continuous)⟩
  first i j q t₀ := by
    let step (x : ℝ) := sectorDisplace S (sectorAxis i j x) q
    let z := step t₀
    have within : (m z,s z) ∈ positive := zero_lt_one.trans_le (hs z)
    have diff := ((smooth t signed).contDiffAt (positive_open.mem_nhds within)).differentiableAt (by simp)
    have along := (hm.first i j q t₀).prodMk (hd.first i j q t₀)
    exact diff.hasFDerivAt.comp_hasDerivAt t₀ along

/-- The fully localized field cutoff on the fixed exterior chart. -/
def spectatorCutoff {n : ℕ} (t : FieldTest) (signed : Bool) (c R : Cell) (δ : ℝ) (m s : Rep n)
    (hs : ∀ q, 1 ≤ s q) : Rep n :=
  twoHoleSmoothRep n c R (2*δ) * t.spectatorWeight signed m s hs

/-- Both signs of the chart cutoff have continuous physical first derivatives,
with one product-rule term from the hole cutoff and another from the field/count test. -/
def spectatorCutoffFirst {S : Lattice} {n : ℕ} (t : FieldTest) (signed : Bool) (c R : Cell) (δ : ℝ)
    (m s : Rep n) (hm : FirstDerivatives S m) (hd : FirstDerivatives S s) (hs : ∀ q, 1 ≤ s q) :
    FirstDerivatives S (t.spectatorCutoff signed c R δ m s hs) where
  d i j := (twoHoleSmoothFirstDerivatives S n c R (2*δ)).d i j * t.spectatorWeight signed m s hs +
    twoHoleSmoothRep n c R (2*δ) * (t.spectatorWeightFirst signed m s hm hd hs).d i j
  first i j q x := ((twoHoleSmoothFirstDerivatives S n c R (2*δ)).first i j q x).mul
    ((t.spectatorWeightFirst signed m s hm hd hs).first i j q x)

theorem spectatorCutoff_perm {n : ℕ} (t : FieldTest) (signed : Bool) (c R : Cell) (δ : ℝ) (m s : Rep n)
    (hs : ∀ q, 1 ≤ s q) (pm : ∀ (π : Equiv.Perm (Fin n)) q, m (q ∘ π) = m q)
    (ps : ∀ (π : Equiv.Perm (Fin n)) q, s (q ∘ π) = s q) (π : Equiv.Perm (Fin n)) (q : SectorConfig n) :
    t.spectatorCutoff signed c R δ m s hs (q ∘ π) = t.spectatorCutoff signed c R δ m s hs q := by
  change twoHoleSmoothRep n c R (2*δ) (q ∘ π) * t.value signed (m (q ∘ π)) (s (q ∘ π)) = _
  rw [twoHoleSmoothRep_perm,pm,ps]
  rfl

@[simp] theorem spectatorCutoff_apply {n : ℕ} (t : FieldTest) (signed : Bool) (c R : Cell) (δ : ℝ)
    (m s : Rep n) (hs : ∀ q, 1 ≤ s q) (q : SectorConfig n) :
    t.spectatorCutoff signed c R δ m s hs q =
      twoHoleSmoothRep n c R (2*δ) q * t.value signed (m q) (s q) := rfl

/-- The field test multiplier is supported where the wider two-hole cutoff equals one. -/
theorem spectatorCutoff_padded {n : ℕ} (t : FieldTest) (signed : Bool) (c R : Cell) {δ : ℝ} (hδ : 0<δ)
    (m s : Rep n) (hs : ∀ q, 1 ≤ s q) (p : TwoColumnIndex n) :
    t.spectatorCutoff signed c R δ m s hs p.2.2.2 * twoHoleSmooth c R δ n p =
      t.spectatorCutoff signed c R δ m s hs p.2.2.2 :=
  weighted_twoHoleSmooth_padded c R hδ n _ (fun q => t.value signed (m q) (s q)) (fun _ => rfl) p

end ColumnRegularity.FieldTest
end ThermalCrystals.Ground

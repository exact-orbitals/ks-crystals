module

public import Mathlib.Analysis.Normed.Module.Normalize
public import ThermalCrystals.Ground.HilbertHardyFirst
public import ThermalCrystals.Ground.HilbertSobolevCutoff
public import ThermalCrystals.Ground.PartialWavePuncture
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Translations and the signed backward test on the lifted Euclidean variable -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

/-- The square-integrable Hilbert-valued columns on the lifted Euclidean space. -/
abbrev Column (n : ℕ) (H : Type*) [NormedAddCommGroup H] := Lp H 2 (volume : Measure (Euclid n))
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Translation by a vector in the lifted tag variable, acting only on that variable. -/
def translate (a : Euclid n) : Column n H →ₗᵢ[ℝ] Column n H :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x+a) (measurePreserving_add_right volume a)

theorem translate_ae (a : Euclid n) (u : Column n H) :
    ⇑(translate a u) =ᵐ[volume] fun x => u (x+a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

theorem translate_add (a b : Euclid n) (u : Column n H) :
    translate a (translate b u) = translate (a+b) u := by
  apply Lp.ext
  have shift := (measurePreserving_add_right (volume : Measure (Euclid n)) a).quasiMeasurePreserving.ae_eq_comp
    (translate_ae b u)
  filter_upwards [translate_ae a (translate b u),translate_ae (a+b) u,shift] with x hx hx' hs
  change (translate b u) (x+a) = u ((x+a)+b) at hs
  simp only [hx,hs,hx',add_assoc]

@[simp] theorem translate_zero (u : Column n H) : translate 0 u = u := by
  apply Lp.ext
  simpa using translate_ae (0:Euclid n) u

theorem translate_continuous (u : Column n H) : Continuous (fun a : Euclid n => translate a u) := by
  let t (a : Euclid n) : C(Euclid n,Euclid n) := ⟨fun x => x+a,continuous_id.add continuous_const⟩
  have ct : Continuous t := ContinuousMap.continuous_of_continuous_uncurry t (by
    change Continuous (fun z : Euclid n × Euclid n => z.2 + z.1)
    exact continuous_snd.add continuous_fst)
  exact (continuous_const (y := u)).compMeasurePreservingLp ct
    (fun a => measurePreserving_add_right volume a) (by norm_num)

theorem translate_inner (a : Euclid n) (u v : Column n H) :
    inner ℝ (translate a u) v = inner ℝ u (translate (-a) v) := by
  have h := (translate a).inner_map_map u (translate (-a) v)
  simpa only [translate_add,add_neg_cancel,translate_zero] using h

/-- The forward quotient in L², including the zero-step convention. -/
def difference (v : Euclid n) (h : ℝ) (u : Column n H) : Column n H :=
  h⁻¹ • (translate (h • v) u - u)

/-- The adjoint of a finite difference in one direction is the negative finite difference with
opposite step. -/
theorem difference_adjoint (v : Euclid n) (h : ℝ) (u z : Column n H) :
    inner ℝ (difference v h u) z = -inner ℝ u (difference v (-h) z) := by
  simp only [difference,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
    translate_inner,neg_smul,inv_neg,inner_neg_right,neg_neg]

end ThermalCrystals.Ground.LiftRegularity

module

public import ThermalCrystals.Ground.ProductEnergyTest
public import ThermalCrystals.Ground.NormingExteriorForm
public import ThermalCrystals.Ground.TwoHoleFormChart
public import ThermalCrystals.Ground.TwoHoleMultiplierJets
public import ThermalCrystals.Ground.LiftSecondTagForm
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.UniformSpace.Equiv

/-! # The original two-tag potential jets on the chart of the held form -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting LiftRegularity

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ}

/-- The matrix element of the shifted form at the pair of positions `z`. -/
def referenceChartPair (Q : Γ.NormingExteriorForm hN gr X Y δ C)
    (u v : Q.Carrier) (z : Phys × Phys) : ℂ :=
  Γ.twoHoleShiftedFormPair hN gr X Y C z.1 z.2 (Q.evaluation u) (Q.evaluation v)

/-- The original position-dependent potential, with the same shift
and Hilbert carrier used by the held form. -/
structure JointPotentialMatrix (Q : Γ.NormingExteriorForm hN gr X Y δ C) (b : ℝ) : Prop where
  jets : ∀ d (t : Fin d → Phys × Phys) z, ‖z‖≤b → ∀ u v : Q.Carrier,
    let V := Γ.twoHolePotentialIncrement hN gr X Y
    let f := fun p : TwoColumnIndex n => ((iteratedFDeriv ℝ d (fun w => V w p.2.2.2) z t:ℝ):ℂ)*
      (conj (Q.evaluation u p)*Q.evaluation v p)
    Integrable f (twoTagColumnMeasure (Λ.supercell l hl) n) ∧
    (d=0 → referenceChartPair Q u v z-inner ℂ u v=∫ p, f p ∂twoTagColumnMeasure (Λ.supercell l hl) n) ∧
    (0<d → iteratedFDeriv ℝ d (referenceChartPair Q u v) z t=∫ p, f p ∂twoTagColumnMeasure (Λ.supercell l hl) n)

end GroundCell
open GroundCell

/-- Around two distinct points the spectator form has one Hilbert space, one shift and one chart in
which every derivative of its matrix elements is the integral of the derivative of the potential. -/
theorem exists_jointPotentialMatrix {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (ne : c≠R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ b > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ l₀ : ℕ,
    ∀ l (hl : 1≤l), l₀≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    ∃ Q : Γ.NormingExteriorForm hN gr X Y (δ/(l:ℝ)) C, JointPotentialMatrix Q b := by
  obtain ⟨δf,hδf,pick⟩ := GroundCell.exists_twoHole_common_form_bounds M ne
  obtain ⟨δj,hδj,chooseJets⟩ := GroundCell.exists_twoHole_multiplier_jets M ne
  refine ⟨min δf δj,lt_min hδf hδj,?_⟩
  intro δ hδ small
  obtain ⟨a,ha,C,hC,_,_,L,controls⟩ := pick δ hδ (small.trans (min_le_left ..))
  obtain ⟨b,hb,Cj,hCj,Lj,physics⟩ := chooseJets δ hδ (small.trans (min_le_right ..))
  refine ⟨min a b,lt_min ha hb,C,hC,max L Lj,?_⟩
  intro l hl large Γ n hN gr S X Y
  have bounds := (controls 0).choose_spec.2 l hl ((le_max_left ..).trans large) Γ hN gr
  have lp : 0<(l:ℝ) := by exact_mod_cast (show 0<l by omega)
  obtain ⟨Q⟩ := Γ.exists_normingExteriorForm hN gr X Y (div_pos hδ lp) C
    (fun u hu => (bounds.1 u hu 0 0 (by simpa using ha.le) (by simpa using ha.le)).1)
  have regular (u v : Q.Carrier) (z : Phys × Phys) (hz : ‖z‖≤a) :
      ContDiffAt ℝ ∞ (referenceChartPair Q u v) z :=
    (bounds.2 _ _ ((Q.mem_domain_iff _).2 ⟨u,rfl⟩) ((Q.mem_domain_iff _).2 ⟨v,rfl⟩) z hz).1
  refine ⟨Q,⟨?_⟩⟩
  intro d t z hz u v V f
  let qj := fun w : Phys × Phys => Γ.twoHoleShiftedFormPair hN gr X Y Cj w.1 w.2 (Q.evaluation u) (Q.evaluation v)
  let offset := ((Cj-C:ℝ):ℂ)*inner ℂ (Q.evaluation u) (Q.evaluation v)
  have shift (w) : qj w=referenceChartPair Q u v w+offset := by
    dsimp only [qj,offset,referenceChartPair,twoHoleShiftedFormPair]
    push_cast
    ring
  have eu := physics l hl ((le_max_right ..).trans large) Γ hN gr (Q.evaluation u) (Q.evaluation v)
    ((Q.mem_domain_iff _).2 ⟨u,rfl⟩) ((Q.mem_domain_iff _).2 ⟨v,rfl⟩) z
    ((norm_fst_le z).trans (hz.trans (min_le_right ..))) ((norm_snd_le z).trans (hz.trans (min_le_right ..)))
  refine ⟨(eu.2 d t).1,?_,?_⟩
  · rintro rfl
    have e := eu.1
    change qj z-qj 0=_ at e
    rw [shift,shift,add_sub_add_right_eq_sub,show referenceChartPair Q u v 0=inner ℂ u v from (Q.represents u v).symm] at e
    exact e
  · intro pos
    have e := (eu.2 d t).2 pos
    change iteratedFDeriv ℝ d qj z t=_ at e
    rw [show qj=referenceChartPair Q u v+(fun _ => offset) from funext shift,
      iteratedFDeriv_add_apply ((regular u v z (hz.trans (min_le_left ..))).of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_of_ne pos.ne',Pi.zero_apply,add_zero] at e
    exact e

end ThermalCrystals.Ground

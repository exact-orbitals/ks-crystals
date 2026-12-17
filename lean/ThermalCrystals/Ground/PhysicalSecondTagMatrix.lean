import ThermalCrystals.Ground.PhysicalSecondTagChart
import ThermalCrystals.Ground.TwoHolePhysicalMultiplierJets
import ThermalCrystals.Ground.LiftRealMultiplierPair

/-! # Potential-integral representation on the common physical form carrier -/

noncomputable section
open Set MeasureTheory Metric
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary LiftRegularity
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ}
local notation "S" => Λ.supercell l hl

/-- The zeroth coefficient is the potential increment, so its form represents
the difference from the reference. Higher coefficients are actual derivatives
of the single physical multiplication potential. -/
def secondTagPotentialJet (Γ : GroundCell M l hl) (hN : M.q*l^3=n+2)
    (gr : GreenLocalRepresentative S Γ.cell.green) (X Y : Cell) (d : ℕ) (dir : Fin d → Phys)
    (y : Phys) (p : ColumnIndex' n) : ℝ :=
  iteratedFDeriv ℝ d (fun z => Γ.twoHolePotentialIncrement hN gr X Y z p.2.2.2) (0,y) (fun i => (0,dir i))

def secondTagMatrixJet (Q : Γ.NormingExteriorForm hN gr X Y δ C) (d : ℕ) (dir : Fin d → Phys)
    (y : Phys) (u v : Q.Carrier) : ℝ := (iteratedFDeriv ℝ d (referenceChartPair Q u v) (0,y) (fun i => (0,dir i))).re

structure PhysicalSecondTagMatrix (Q : Γ.NormingExteriorForm hN gr X Y δ C) (a : ℝ) : Prop where
  integrable : ∀ d dir y, ‖y‖≤a → ∀ u v : Q.Carrier,
    Integrable (fun p : ColumnIndex' n => (Γ.secondTagPotentialJet hN gr X Y d dir y p:ℂ)*
      (conj (Q.evaluation u p)*Q.evaluation v p)) (columnMeasure' S n)
  value : ∀ y, ‖y‖≤a → ∀ u v : Q.Carrier, secondTagFormPair Q u v y =
    (inner ℂ u v).re + realMultiplierPair (Q.evaluation.restrictScalars ℝ)
      (Γ.secondTagPotentialJet hN gr X Y 0 Fin.elim0 y) u v
  derivative : ∀ d, 0<d → ∀ dir y, ‖y‖≤a → ∀ u v : Q.Carrier,
    secondTagMatrixJet Q d dir y u v=realMultiplierPair (Q.evaluation.restrictScalars ℝ)
      (Γ.secondTagPotentialJet hN gr X Y d dir y) u v
end GroundCell

/-- The shift controlling the Hilbert norm and the TI matrix coefficients are
simultaneously valid. The positive-order derivatives are invariant under a
constant change of shift. -/
theorem exists_physical_secondTagMatrix {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (ne : c≠R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ D ≥ (1:ℝ),
    ∃ K : ℕ → ℝ, (∀ d, 0≤K d) ∧ ∃ l₀ : ℕ,
    ∀ l (hl : 1≤l), l₀≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    ∃ Q : Γ.NormingExteriorForm hN gr X Y (δ/(l:ℝ)) C,
      GroundCell.PhysicalSecondTagChart Q a D K ∧ GroundCell.PhysicalSecondTagMatrix Q a := by
  obtain ⟨δc,hc,chart⟩ := exists_physical_secondTagChart M ne
  obtain ⟨δj,hj,jets⟩ := GroundCell.exists_twoHole_physical_multiplier_jets M ne
  refine ⟨min δc δj,lt_min hc hj,?_⟩
  intro δ hδ small
  obtain ⟨ac,hac,C,hC,D,hD,K,hK,Lc,base⟩ := chart δ hδ (small.trans (min_le_left ..))
  obtain ⟨aj,haj,Cj,_hCj,Lj,physics⟩ := jets δ hδ (small.trans (min_le_right ..))
  let a := min ac aj
  have ac' : a≤ac := min_le_left ..
  have aj' : a≤aj := min_le_right ..
  refine ⟨a,lt_min hac haj,C,hC,D,hD,K,hK,max Lc Lj,?_⟩
  intro l hl large Γ n hN gr S X Y
  obtain ⟨Q,cert⟩ := base l hl ((le_max_left ..).trans large) Γ hN gr
  refine ⟨Q,⟨fun y hy => cert.comparison y (closedBall_subset_closedBall ac' hy),
    fun u v z hz => cert.regular u v z (hz.trans ac'),fun d u v z hz => cert.jets d u v z (hz.trans ac')⟩,?_⟩
  let V := Γ.twoHolePotentialIncrement hN gr X Y
  let qj := fun (u v : Q.Carrier) (z : Phys × Phys) =>
    Γ.twoHoleShiftedFormPair hN gr X Y Cj z.1 z.2 (Q.evaluation u) (Q.evaluation v)
  let off := fun (u v : Q.Carrier) => ((Cj-C:ℝ):ℂ)*inner ℂ (Q.evaluation u) (Q.evaluation v)
  have shift (u v : Q.Carrier) (z : Phys × Phys) : qj u v z=GroundCell.referenceChartPair Q u v z+off u v := by
    dsimp only [qj,GroundCell.referenceChartPair,GroundCell.twoHoleShiftedFormPair,off]
    push_cast
    ring
  have geom (y : Phys) (hy : ‖y‖≤a) : ‖((0:Phys),y)‖≤ac := by simpa [Prod.norm_def] using hy.trans ac'
  have data (d : ℕ) (u v : Q.Carrier) (y : Phys) (hy : ‖y‖≤a) := (physics d).choose_spec.2
    l hl ((le_max_right ..).trans large) Γ hN gr (Q.evaluation u) (Q.evaluation v)
      ((Q.mem_domain_iff _).2 ⟨u,rfl⟩) ((Q.mem_domain_iff _).2 ⟨v,rfl⟩) (0,y)
      (by simpa using haj.le) (hy.trans aj')
  constructor
  · intro d dir y hy u v
    exact ((data d u v y hy).2 (fun i => (0,dir i))).1
  · intro y hy u v
    have e := (data 0 u v y hy).1
    change qj u v (0,y)-qj u v 0=_ at e
    rw [shift,shift] at e
    have e' := congrArg Complex.re e
    simp only [Complex.sub_re,Complex.add_re] at e'
    have zero : GroundCell.referenceChartPair Q u v 0=inner ℂ u v := (Q.represents u v).symm
    rw [zero] at e'
    change (GroundCell.referenceChartPair Q u v (0,y)).re=_+_
    change (GroundCell.referenceChartPair Q u v (0,y)).re=(inner ℂ u v).re+
      (∫ p : ColumnIndex' n, (V (0,y) p.2.2.2 : ℂ)*(conj (Q.evaluation u p)*Q.evaluation v p) ∂columnMeasure' S n).re
    linarith only [e']
  · intro d hd dir y hy u v
    have e := ((data d u v y hy).2 (fun i => (0,dir i))).2.1 hd
    change iteratedFDeriv ℝ d (qj u v) (0,y) _=_ at e
    rw [show qj u v=GroundCell.referenceChartPair Q u v+(fun _ => off u v) from funext (shift u v),
      iteratedFDeriv_add_apply ((cert.regular u v _ (geom y hy)).of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_of_ne hd.ne',Pi.zero_apply,add_zero] at e
    exact congrArg Complex.re e
end ThermalCrystals.Ground

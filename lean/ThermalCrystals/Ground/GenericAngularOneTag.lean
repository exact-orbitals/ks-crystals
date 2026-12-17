import ThermalCrystals.Ground.GenericAngularPhysicalDrift

/-! # One-tag chart for the angular energy engine

There is no transverse Sobolev graph in a one-tag chart. The full form carrier and the
spectator form carrier are the same Hilbert space. The spectator IMS term is still part
of the chart form and is not set to zero by this specialization.
-/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.ColumnEngine

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace AngularChartDomain

/-- Use the spectator form carrier itself as the energy domain of a one-tag chart. -/
def oneTag (embed : Q →L[ℂ] H) (inj : Function.Injective embed) :
    AngularChartDomain Q Q H 0 where
  spectator := ContinuousLinearMap.id ℂ Q
  embed := embed
  spec_inj := fun _ _ e => e
  embed_inj := inj
  dy := Fin.elim0

omit [CompleteSpace Q] [CompleteSpace H] in
@[simp] theorem oneTag_kinetic (embed : Q →L[ℂ] H) (inj : Function.Injective embed) :
    (oneTag embed inj).kinetic = embed :=
  ContinuousLinearMap.ext fun _ => rfl

/-- Lift a real spectator multiplier that is bounded on the form carrier. -/
def oneTagMask {embed : Q →L[ℂ] H} {inj : Function.Injective embed}
    (form : Q →L[ℂ] Q) (value : H →L[ℂ] H)
    (same : ∀ q, embed (form q) = value (embed q)) (selfAdjoint : value.adjoint = value) :
    (oneTag embed inj).Mask where
  full := form
  form := form
  value := value
  derivative := Fin.elim0
  spec := fun _ => rfl
  same := same
  selfAdjoint := selfAdjoint
  leibniz := fun i => Fin.elim0 i
  commute := fun i => Fin.elim0 i

variable {G : AngularChartDomain Q Q H 0}

/-- The transverse velocity is zero in a one-tag chart. -/
def Mask.oneTagVelocity (J : G.Mask) : J.Velocity where
  row := 0
  contract d := by simp
  commute d := by simp

end AngularChartDomain

omit [CompleteSpace Q] in
@[simp] theorem AngularEnergySection.oneTag_yEnergy {A : AngularEnergyFibre H Q 0}
    {k : ℕ} {a δ : ℝ} (D : AngularEnergySection A k a δ) : D.yEnergy = 0 := by
  simp [AngularEnergySection.yEnergy]

omit [CompleteSpace H] in
@[simp] theorem angularTransverseCost_oneTag (v : Phys → H) (g : ℝ → ℝ)
    (der : Fin 0 → H →L[ℂ] H) : angularTransverseCost v g der = 0 := by
  simp [angularTransverseCost]

end ThermalCrystals.Ground.ColumnEngine

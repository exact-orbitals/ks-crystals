import ThermalCrystals.Ground.LiftColumnTransport

/-! # Recover form columns by injective evaluation -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.LiftRegularity.ColumnTransport

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

theorem injective (I : Q →L[ℝ] H) (inj : Function.Injective I) :
    Function.Injective (I.compLpL 2 (volume : Measure Phys)) := by
  intro u v e
  apply Lp.ext
  filter_upwards [I.coeFn_compLpL u, I.coeFn_compLpL v] with x a b
  exact inj (a.symm.trans ((congrArg (fun z : Column 3 H => z x) e).trans b))

/-- A lower form chosen by the uniform estimate already gives the
required test value. It suffices to compare its evaluated column. -/
theorem probe_lift {m : ℕ} (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (C : Q →L[ℝ] Q) (P : H →L[ℝ] H)
    (lift : (obs I).comp (obs C) = (obs P).comp (obs I))
    {φ : Space m → ℝ} (a : MemLp φ 2 volume)
    {u : Column 3 Q} {z : Column m (Column 3 H)} {r : Column m (Column 3 Q)}
    (read : probe a z = (obs I) u)
    (hit : (obs I).compLpL 2 volume r = (obs P).compLpL 2 volume z) :
    probe a r = (obs C) u := by
  apply injective I inj
  rw [← probe_map (obs I) a r, hit, probe_map, read]
  exact (DFunLike.congr_fun lift u).symm

end ThermalCrystals.Ground.LiftRegularity.ColumnTransport

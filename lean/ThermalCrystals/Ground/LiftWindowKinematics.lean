import ThermalCrystals.Ground.LiftColumnTransport
import ThermalCrystals.Ground.LiftGraphTransport
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraph
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

/-! # Identify kinetic rows from a common observation

The fibre can be any Hilbert space. Only the observation and its
Cartesian derivatives enter the compact probes. Equality of the
observations is global, even when the eventual test is local.
-/

noncomputable section
open MeasureTheory Filter
universe u

namespace ThermalCrystals.Ground.LiftRegularity.WindowKinematics

variable {m : ℕ} {Q H F : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "Z" => Space m × Phys

/-- Read an observed column with the same order of null sets as the input. -/
theorem read_column (A : F →L[ℝ] Column m H) (s : Column 3 F)
    {f : Z → H} (mf : MemLp f 2 volume) (val : topZeroOuter f = A.compLpL 2 volume s) :
    ∀ᵐ y ∂(volume : Measure Phys), ⇑(A (s y)) =ᵐ[volume] fun x => f (x,y) := by
  have e := topZeroOuter_ae mf
  rw [val] at e
  filter_upwards [e,A.coeFn_compLpL s] with y eq he
  rwa [← he]

/-- Compact probes in Y identify each X derivative as an entire column. -/
theorem x_row (V : F →L[ℝ] Column m H) (D : Fin m → F →L[ℝ] Column m H)
    (grad : ∀ a, HasHilbertWeakGradientN (V a) (fun i => D i a)) (s : Column 3 F)
    {f : Z → H} {dx : Fin m → Z → H} (mf : MemLp f 2 volume)
    (mx : ∀ i, MemLp (dx i) 2 volume) (wx : HasMixedWeakGradientX f dx)
    (val : topZeroOuter f = V.compLpL 2 volume s) (i : Fin m) :
    topZeroOuter (dx i) = (D i).compLpL 2 volume s := by
  apply topZero_probe_ext
  intro φ hs hc b
  have base : probe b (topZeroOuter f) = V (probe b s) := by
    rw [val]
    exact ColumnTransport.probe_map V b s
  have deriv := GraphTransport.gradient_eq (n := m) (H := H)
    (df := fun k => probe b (topZeroOuter (dx k))) (dg := fun k => D k (probe b s))
    (topZero_outer_weakX mf mx wx hs.continuous hc) (grad (probe b s)) base i
  exact deriv.trans (ColumnTransport.probe_map (D i) b s).symm

/-- Identify the preimage and both derivative families on one set of full
measure. Injectivity is used only in recovering the preimage. -/
theorem identify (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (P : F →L[ℝ] Column m Q) (V : F →L[ℝ] Column m H) (D : Fin m → F →L[ℝ] Column m H)
    (value_eq : ∀ a, V a = I.compLpL 2 volume (P a))
    (grad : ∀ a, HasHilbertWeakGradientN (V a) (fun i => D i a))
    (s : Column 3 F) (Y : Fin 3 → Column 3 (Column m H))
    (weak : HasHilbertWeakGradientN (V.compLpL 2 volume s) (fun j => Y j))
    {q : Z → Q} {dx : Fin m → Z → H} {dy : Fin 3 → Z → H}
    (mq : MemLp q 2 volume) (mx : ∀ i, MemLp (dx i) 2 volume) (my : ∀ j, MemLp (dy j) 2 volume)
    (wx : HasMixedWeakGradientX (fun z => I (q z)) dx)
    (wy : HasMixedWeakGradientY (fun z => I (q z)) dy)
    (val : topZeroOuter (fun z => I (q z)) = V.compLpL 2 volume s) :
    ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (Space m)),
      P (s y) x = q (x,y) ∧ (∀ i, D i (s y) x = dx i (x,y)) ∧
      (∀ j, Y j y x = dy j (x,y)) := by
  have mf := I.comp_memLp' mq
  have rx (i : Fin m) := read_column (D i) s (mx i) (x_row V D grad s mf mx wx val i)
  have ry (j : Fin 3) : ∀ᵐ y ∂(volume : Measure Phys),
      ⇑(Y j y) =ᵐ[volume] fun x => dy j (x,y) := by
    have yd : topZeroOuter (dy j) = Y j :=
      GraphTransport.gradient_eq (n := 3) (H := Column m H)
        (df := fun k => topZeroOuter (dy k)) (dg := Y)
        (topZero_outer_weakY mf my wy) weak val j
    rw [← yd]
    exact topZeroOuter_ae (my j)
  filter_upwards [read_column V s mf val,ae_all_iff.mpr rx,ae_all_iff.mpr ry] with y eq ex ey
  rw [value_eq] at eq
  filter_upwards [eq,I.coeFn_compLpL (P (s y)),ae_all_iff.mpr ex,ae_all_iff.mpr ey] with x h a b c
  exact ⟨inj (a.symm.trans h),b,c⟩

end ThermalCrystals.Ground.LiftRegularity.WindowKinematics

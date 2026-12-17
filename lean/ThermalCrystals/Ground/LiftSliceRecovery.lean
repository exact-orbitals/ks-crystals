import ThermalCrystals.Ground.TwoHoleJointRepresentative
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.MixedJetSlice
import ThermalCrystals.Ground.LiftChartCutoff

/-! # Joint representatives from an observed column

Recover the transverse value before applying the observation. Derivatives
in the second variable are read on those same slices. All maps act on the
original fibre, which need not itself be a graph.
-/

noncomputable section
open MeasureTheory Filter
universe u v w

namespace ThermalCrystals.Ground.LiftRegularity.SliceRecovery

variable {m n : ℕ} {H : Type u} {E : Type v} {Q : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
local notation "Z" => Space m × Space n

/-- A square integrable joint function with the prescribed X-outer column. -/
theorem realize (c : Column m (Column n H)) :
    ∃ f : Z → H, MemLp f 2 volume ∧ topZeroSlices f = c := by
  obtain ⟨f, mf, eq, _⟩ := realizeWithNorm c
  exact ⟨f, mf, eq⟩

/-- Pass from an equality of columns to a fibrewise reading in X order. -/
theorem read_map (A : E →L[ℝ] Column n H) (s : Column m E)
    {f : Z → H} (mf : MemLp f 2 volume) (val : topZeroSlices f = A.compLpL 2 volume s) :
    ∀ᵐ x ∂(volume : Measure (Space m)), ⇑(A (s x)) =ᵐ[volume] fun y => f (x,y) := by
  have e := topZeroSlices_ae mf
  rw [val] at e
  filter_upwards [e,A.coeFn_compLpL s] with x eq he
  rwa [← he]

/-- A fibrewise factorization gives equality of the observed columns.
Read the preimage on each slice before applying the observation. -/
theorem observed_slices (I : Q →L[ℝ] H) (P : E →L[ℝ] Column n Q) (V : E →L[ℝ] Column n H)
    (align : ∀ a, V a = I.compLpL 2 volume (P a)) (s : Column m E)
    {q : Z → Q} (mq : MemLp q 2 volume) (pre : topZeroSlices q = P.compLpL 2 volume s) :
    topZeroSlices (fun z => I (q z)) = V.compLpL 2 volume s := by
  have mf := I.comp_memLp' mq
  apply Lp.ext
  filter_upwards [topZeroSlices_ae mf,read_map P s mq pre,V.coeFn_compLpL s] with x h e v
  have image : ⇑(I.compLpL 2 volume (P (s x))) =ᵐ[volume] fun y => I (q (x,y)) :=
    (I.coeFn_compLpL (P (s x))).trans (e.mono fun y hy => congrArg I hy)
  have row : topZeroSlices (fun z => I (q z)) x = I.compLpL 2 volume (P (s x)) :=
    Lp.ext (h.trans image.symm)
  exact row.trans ((align (s x)).symm.trans v.symm)

/-- Recover the joint Y derivatives of any representative of this column.
The observation and the choice of preimage play no role here. -/
theorem gradient_y (V : E →L[ℝ] Column n H) (D : Fin n → E →L[ℝ] Column n H)
    (grad : ∀ a, HasHilbertWeakGradientN (V a) (fun j => D j a)) (s : Column m E)
    {f : Z → H} (mf : MemLp f 2 volume) (val : topZeroSlices f = V.compLpL 2 volume s) :
    ∃ dy : Fin n → Z → H, (∀ j, MemLp (dy j) 2 volume) ∧ HasMixedWeakGradientY f dy := by
  choose dy my ey using fun j => realize ((D j).compLpL 2 volume s)
  refine ⟨dy,my,?_⟩
  refine @mixedWeakGradientY_of_slices_holds.{u} m n H _ _ f dy
    (mf.locallyIntegrable (by norm_num)) (fun j => (my j).locallyIntegrable (by norm_num)) ?_
  have d (j : Fin n) := read_map (D j) s (my j) (ey j)
  filter_upwards [read_map V s mf val,ae_all_iff.mpr d] with x ev ed
  exact weakGradient_congr_ae (grad (s x)) ev ed

/-- Read a preimage and the joint Y derivatives of its observation.
The pointwise factorization is enough even for a noninjective observation. -/
theorem recover_y (I : Q →L[ℝ] H) (P : E →L[ℝ] Column n Q) (V : E →L[ℝ] Column n H)
    (D : Fin n → E →L[ℝ] Column n H)
    (align : ∀ a, V a = I.compLpL 2 volume (P a))
    (grad : ∀ a, HasHilbertWeakGradientN (V a) (fun j => D j a)) (s : Column m E) :
    ∃ (q : Z → Q) (dy : Fin n → Z → H),
      MemLp q 2 volume ∧ (∀ j, MemLp (dy j) 2 volume) ∧
      HasMixedWeakGradientY (fun z => I (q z)) dy ∧
      topZeroSlices (fun z => I (q z)) = V.compLpL 2 volume s := by
  obtain ⟨q,mq,pre⟩ := realize (P.compLpL 2 volume s)
  have val := observed_slices I P V align s mq pre
  obtain ⟨dy,my,wy⟩ := gradient_y V D grad s (I.comp_memLp' mq) val
  exact ⟨q,dy,mq,my,wy,val⟩

end ThermalCrystals.Ground.LiftRegularity.SliceRecovery

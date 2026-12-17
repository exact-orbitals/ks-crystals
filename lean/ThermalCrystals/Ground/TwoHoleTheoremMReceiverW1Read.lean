import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphVarying
import ThermalCrystals.Ground.MixedJetSlice

/-! # Simultaneous form and receiver-derivative readout of a single graph -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

universe u v w

namespace ThermalCrystals.Ground.LiftRegularity
variable {m : ℕ} {Q : Type u} {H : Type v}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local instance m1ReadGraphInner (I : Q →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

local instance m1ReadRowsSpace (I : Q →L[ℝ] H) :
    NormedSpace ℝ (EnergyRows m (energyGraph 3 I) (Column 3 H)) :=
  WithLp.instProdNormedSpace 2 ℝ (Column m (energyGraph 3 I))
    (PiLp 2 (fun _ : Fin m => Column m (Column 3 H)))

local instance m1ReadRowsModule (I : Q →L[ℝ] H) :
    Module ℝ (EnergyRows m (energyGraph 3 I) (Column 3 H)) :=
  (m1ReadRowsSpace (m := m) I).toModule

local instance m1ReadOuterNorm (I : Q →L[ℝ] H) :
    Norm (energyGraph m (energyValue (n := 3) I)) :=
  let nr := WithLp.instProdNorm 2 (Column m (energyGraph 3 I))
    (PiLp 2 (fun _ : Fin m => Column m (Column 3 H)))
  ⟨fun u => nr.norm u.val⟩

theorem m1_uncurry {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (v : Column m (Column 3 K)) :
    ∃ f : Space m × Phys → K, MemLp f 2 volume ∧
      (eLpNorm f 2 volume).toReal = ‖v‖ ∧
      ∀ᵐ x ∂(volume : Measure (Space m)), ⇑(v x) =ᵐ[volume] fun y => f (x,y) := by
  let μ : Measure (Space m) := volume
  let ν : Measure Phys := volume
  obtain ⟨f,sm,hf,rep⟩ := JointRepresentative.uncurry_exists (μ := μ) (ν := ν) v
  have val : eLpNorm f 2 (μ.prod ν) = ‖v‖ₑ := JointRepresentative.Wit.eLpNorm_eq ⟨sm,rep⟩
  refine ⟨f,hf,?_,rep⟩
  change (eLpNorm f 2 (μ.prod ν)).toReal = _
  rw [val, toReal_eNorm]

theorem m1_read_columns {G : Type w}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (I : Q →L[ℝ] H) (J : G →L[ℝ] Column 3 H) (R : G →L[ℝ] Column 3 Q)
    (L : Fin 3 → G →L[ℝ] Column 3 H)
    (align : ∀ g, J g = I.compLpL 2 volume (R g))
    (grad : ∀ g, HasHilbertWeakGradientN (J g) (fun i => L i g))
    (hR : ‖R‖ ≤ 1) (hL : ∀ i, ‖L i‖ ≤ Real.sqrt 2)
    (t : Column m G) {B : ℝ} (ht : ‖t‖ ≤ B) :
    ∃ (q : Space m × Phys → Q) (D : Fin 3 → Space m × Phys → H),
      MemLp q 2 volume ∧ (eLpNorm q 2 volume).toReal ≤ B ∧
      (∀ i, MemLp (D i) 2 volume ∧ (eLpNorm (D i) 2 volume).toReal ≤ Real.sqrt 2 * B) ∧
      HasMixedWeakGradientY (fun z => I (q z)) D ∧
      ∀ᵐ x ∂(volume : Measure (Space m)), ∀ᵐ y ∂(volume : Measure Phys),
        (J.compLpL 2 volume t) x y = I (q (x,y)) := by
  obtain ⟨q,hq,nq,rq⟩ := m1_uncurry (m := m) (K := Q) (R.compLpL 2 volume t)
  choose D hd nd rd using fun i => m1_uncurry (m := m) (K := H) ((L i).compLpL 2 volume t)
  have v : ∀ᵐ x ∂(volume : Measure (Space m)),
      ⇑(J (t x)) =ᵐ[volume] fun y => I (q (x,y)) := by
    filter_upwards [rq, R.coeFn_compLpL t] with x eq hx
    change R.compLpL 2 volume t x = R (t x) at hx
    rw [hx] at eq
    filter_upwards [eq, I.coeFn_compLpL (R (t x))] with y he hy
    change R (t x) y = q (x,y) at he
    exact (congrArg (fun a : Column 3 H => a y) (align (t x))).trans
      (hy.trans (congrArg I he))
  refine ⟨q,D,hq,?_,?_,?_,?_⟩
  · rw [nq]
    refine (R.norm_compLp_le t).trans ((mul_le_of_le_one_left (norm_nonneg t) ?_).trans ht)
    exact hR
  · intro i
    refine ⟨hd i, (nd i).trans_le (((L i).norm_compLp_le t).trans ?_)⟩
    exact mul_le_mul (hL i) ht (norm_nonneg _) (Real.sqrt_nonneg _)
  · refine @mixedWeakGradientY_of_slices_holds.{v} m 3 H _ _
      (fun z => I (q z)) D ((I.comp_memLp' hq).locallyIntegrable (by norm_num))
      (fun i => (hd i).locallyIntegrable (by norm_num)) ?_
    have de (i : Fin 3) : ∀ᵐ x ∂(volume : Measure (Space m)),
        ⇑(L i (t x)) =ᵐ[volume] fun y => D i (x,y) := by
      filter_upwards [rd i, (L i).coeFn_compLpL t] with x e hx
      change (L i).compLpL 2 volume t x = L i (t x) at hx
      rwa [← hx]
    filter_upwards [v, ae_all_iff.mpr de] with x h hx
    exact weakGradient_congr_ae (grad (t x)) h hx
  · filter_upwards [v, J.coeFn_compLpL t] with x h hx
    filter_upwards [h] with y hy
    exact (congrArg (fun a : Column 3 H => a y) hx).trans hy

/-- At receiver order two the form and all three kinetic successors
come from the same energy vector. Only integrated receiver derivatives
are required, with their weak identities on the full product space. -/
theorem m1_receiver_graph_read_of_types (I : Q →L[ℝ] H)
    (u : energyGraph m (energyValue (n := 3) I)) :
    ∃ (q : Space m × Phys → Q) (D : Fin 3 → Space m × Phys → H),
      MemLp q 2 volume ∧ (eLpNorm q 2 volume).toReal ≤ ‖u‖ ∧
      (∀ i, MemLp (D i) 2 volume ∧ (eLpNorm (D i) 2 volume).toReal ≤ Real.sqrt 2 * ‖u‖) ∧
      HasMixedWeakGradientY (fun z => I (q z)) D ∧
      ∀ᵐ x ∂(volume : Measure (Space m)), ∀ᵐ y ∂(volume : Measure Phys),
        energyValue (n := m) (energyValue (n := 3) I) u x y = I (q (x,y)) := by
  let J := energyValue (n := 3) I
  let t := energyTransverse (n := m) J u
  let R := energyTransverse (n := 3) I
  let L := fun i : Fin 3 => energyGradient (n := 3) I i
  have nt : ‖t‖ ≤ ‖u‖ := by
    change ‖u.val.fst‖ ≤ ‖u.val‖
    exact WithLp.norm_fst_le _ u.val
  exact m1_read_columns I J R L (fun _ => rfl) (energyValue_gradient (n := 3) I)
    (energyTransverse_norm_le (n := 3) I) (energyGradient_norm_le (n := 3) I) t nt

end ThermalCrystals.Ground.LiftRegularity

import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerLetterRead
import ThermalCrystals.Ground.LiftInteriorSquaredMask
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterProjection
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterSameRadius
import ThermalCrystals.Ground.FirstLiftSeedColumn
import ThermalCrystals.Ground.FirstLiftSeedLetter

/-! # Two cutoffs on the same fine first-letter family -/

/-! # The empty and one-letter preimages for the sharp form estimate -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology

namespace ThermalCrystals.Ground.LiftRegularity
open private radius_cut from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterSameRadius

variable {n : ℕ} {F H Q Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
local notation "Z" => Space n × Phys

/-- Convert the equality supplied by FirstLiftOrdered.seed_first to the read
used by the compact product and both IMS observations, on the very same graph. -/
theorem m1_letter_seed_eval (I : Q →L[ℝ] H) (ξ : Cutoff n) (ω : Cutoff 3)
    {s : ℝ} (sx : tsupport (⇑ξ) ⊆ ball 0 s) (sw : tsupport (⇑ω) ⊆ ball 0 s)
    (df : Z → Q) (V : Z → H) (md : MemLp df 2 (volume.restrict (ball 0 s)))
    (read : (fun z => I (df z)) =ᵐ[volume.restrict (ball 0 s)] V)
    (w : Column n (Column 3 H)) (seed : w = topZeroSlices (m1LetterCut ξ ω V)) :
    ∀ᵐ x ∂volume, I.compLpL 2 volume (topZeroSlices (m1LetterCut ξ ω df) x) = w x := by
  have mv := MemLp.ae_eq read (I.comp_memLp' md)
  rw [EventuallyEq,ae_restrict_iff' measurableSet_ball,Measure.volume_eq_prod] at read
  rw [seed]
  filter_upwards [topZeroSlices_ae (radius_cut ξ ω sx sw md),
    topZeroSlices_ae (radius_cut ξ ω sx sw mv),Measure.ae_ae_of_ae_prod read] with x a b hx
  apply Lp.ext
  filter_upwards [I.coeFn_compLpL (topZeroSlices (m1LetterCut ξ ω df) x),a,b,hx] with y h e f hy
  change topZeroSlices (m1LetterCut ξ ω df) x y = ω y • ξ x • df (x,y) at e
  change topZeroSlices (m1LetterCut ξ ω V) x y = ω y • ξ x • V (x,y) at f
  change I.compLpL 2 volume (topZeroSlices (m1LetterCut ξ ω df) x) y =
    I (topZeroSlices (m1LetterCut ξ ω df) x y) at h
  rw [h,e,f,map_smul,map_smul]
  by_cases ix : x ∈ tsupport (⇑ξ)
  · by_cases iy : y ∈ tsupport (⇑ω)
    · have inside : (x,y) ∈ ball (0 : Z) s := by
        rw [mem_ball_zero_iff,Prod.norm_def]
        exact max_lt (mem_ball_zero_iff.mp (sx ix)) (mem_ball_zero_iff.mp (sw iy))
      have q : I (df (x,y)) = V (x,y) := hy inside
      rw [q]
    · simp only [image_eq_zero_of_notMem_tsupport iy,zero_smul]
  · simp only [image_eq_zero_of_notMem_tsupport ix,zero_smul]

/-- The arguments available at the inner squared test before the first-lift
successor hides the primitive. Its six scalar bounds are external parameters.
Neither derivative lift is a field of this record. -/
structure M1LetterPrimitiveTest (J : F →L[ℝ] H) (T : H →L[ℝ] H)
    (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (χ : Cutoff n) (v : energyGraph n J) (a b p g m k : ℝ) where
  A : F →L[ℝ] F
  W : H →L[ℝ] H
  L : H →L[ℝ] H
  E : H →L[ℝ] Y
  cmp : J.comp A = T.comp J
  sym : T.toLinearMap.IsSymmetric
  ims : ∀ z, ‖A z‖^2 ≤ inner ℝ z (A (A z)) + ‖E (J z)‖^2
  P : Column n H
  G : Column n H
  U : Set (Space n)
  law : ∀ z, InteriorEnergyTest J U z →
    let M := transverseMask (n := n) J A T cmp
    inner ℝ v (M (M z)) = inner ℝ (P+G) (energyValue J (M (M z)))
  θ : Cutoff n
  sub : tsupport (⇑χ) ⊆ U
  sd : ∀ i, tsupport (⇑(cutDeriv i χ)) ⊆ U
  ha : 0 ≤ a
  hb : 0 ≤ b
  val : ∀ x, |χ x| ≤ a * |θ x|
  der : ∀ i x, |cutDeriv i χ x| ≤ a * |θ x|
  hess : ∀ i j x, |cutDeriv j (cutDeriv i χ) x| ≤ a * |θ x|
  dw : ∀ z, ‖T z‖ ≤ ‖W z‖
  dl : ∀ z, ‖T z‖ ≤ ‖L z‖
  pay : ∀ z, ‖E z‖^2 ≤ b*‖W z‖^2
  hp : ‖tagMaskedColumn θ W P‖ ≤ p
  hg : ‖tagMaskedColumn θ L G‖ ≤ g
  mass : ‖tagMaskedColumn θ W (energyValue J v)‖ ≤ m
  grad : ∀ j, ‖tagMaskedColumn θ W (energyGradient J j v)‖ ≤ k

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity AxisBootstrap
attribute [local instance] InnerProductSpace.complexToReal
attribute [local instance] GraphTransport.graphInner

variable {H Q E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {d : ℕ} {b ε κ A L : ℝ} {V : List (Fin 3) → Chart d → H}
local notation "N" => (2*d+3)
local notation "IdH" => ContinuousLinearMap.id ℝ H
open private firstLift_seed_cut_mem from ThermalCrystals.Ground.FirstLiftSeedColumn

/-- A single selection of the depth-four Q preimages supplies both
cutoffs, the differentiated edge, the graph and both observations.
The projected kinetic row uses the outer receiver cutoff η. -/
theorem FirstLiftOrdered.m1_window_letter_graph (src : FirstLiftOrdered d b b ε κ A V)
    (I : Q →L[ℝ] H) (inj : Function.Injective I) (R : E ≃L[ℝ] energyGraph 3 I)
    (forms : ∀ w : List (Fin 3), w.length ≤ 2 →
      ∃ f : Chart d → Q, MemLp f 2 (volume.restrict (ball 0 (b/2))) ∧
        (fun z => I (f z)) =ᵐ[volume.restrict (ball 0 (b/2))] V w)
    (hb : 0 < b) (lb : L ≤ b/2) (k : Fin 3) (ξ : Cutoff N) (η «ω» : Cutoff 3)
    (sx : tsupport (⇑ξ) ⊆ ball 0 (b/2)) (sy : tsupport (⇑η) ⊆ ball 0 (b/2))
    (sw : tsupport (⇑«ω») ⊆ tsupport (⇑η))
    (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑η) ⊆ ball (0 : Chart d) L)
    (P W₀ W₁ : H →L[ℝ] H) (Lq : Q →L[ℝ] Q) (act : I.comp Lq = P.comp I)
    {U R₁ X : List (Fin N) → List (Fin 3) → Chart d → H}
    (field : IsMixedSobolevJet (d+2) 2 U) (count : IsMixedSobolevJet (d+2) 2 R₁)
    (tight : IsMixedSobolevJet (d+1) 2 X) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let O := ball (0 : Chart d) L
    let Bv := fun e z => P (V e z)
    ((fun z => W₀ (V [] z)) =ᵐ[volume.restrict O] U [] []) →
    ((fun z => W₁ (V [] z)) =ᵐ[volume.restrict O] R₁ [] []) →
    Bv [] =ᵐ[volume.restrict O] X [] [] →
    (∀ j, M1ModeLetter (ball 0 (b/2)) (ball 0 (b/2)) Bv [] j) ∧
    ∃ W : Fin 3 → Column N (energyGraph 3 IdH), ∃ DX : Fin N → Column N (Column 3 H),
      let val := fun j => (energyValue (n := 3) IdH).compLpL 2 volume (W j)
      (∀ j, val j = m1_box ξ η (X [] [j])) ∧
      (∀ j, ∀ᵐ x ∂volume, ⇑(val j x) =ᵐ[volume] fun y => η y • ξ x • Bv [j] (x,y)) ∧
      HasHilbertWeakGradientN (val k) (fun i => DX i) ∧
    ∃ (f : Chart d → Q) (df : Fin 3 → Chart d → Q),
      let g := fun z => Lq (f z)
      MemLp f 2 (volume.restrict O) ∧ (fun z => I (f z)) =ᵐ[volume.restrict O] V [] ∧
      (fun z => I (g z)) =ᵐ[volume.restrict O] Bv [] ∧
      MemLp (m1LetterCut ξ η f) 2 volume ∧
      (∀ j, MemLp (m1LetterCut ξ η (df j)) 2 volume) ∧
      MemLp (m1LetterCut ξ «ω» g) 2 volume ∧
      (∀ j, MemLp (m1LetterEdge ξ η f df j) 2 volume) ∧
      HasHilbertWeakGradientN (topZeroOuter (m1LetterCut ξ η f))
        (fun j => topZeroOuter (m1LetterEdge ξ η f df j)) ∧
    ∃ w : energyGraph N J,
      (∀ᵐ x ∂volume, I.compLpL 2 volume (topZeroSlices (m1LetterCut ξ «ω» (df k)) x) =
        energyValue J w x) ∧
      (W₀.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (energyValue J w) =
        m1_box ξ «ω» (U [] [k]) ∧
      (W₁.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (energyValue J w) =
        m1_box ξ «ω» (R₁ [] [k]) := by
  intro J O Bv left right base
  refine (forms [] (by simp)).elim fun f hf => ?_
  have mf := hf.1
  have root := hf.2
  choose df md eq using fun j : Fin 3 => forms [j] (by simp)
  have mv := MemLp.ae_eq root (I.comp_memLp' mf)
  have mt (j) := MemLp.ae_eq (eq j) (I.comp_memLp' (md j))
  have edge (j) : M1ModeLetter (ball 0 (b/2)) (ball 0 b) V [] j := (src [] (by simp) j).1
  have seed (j : Fin 3) : ∃ z : energyGraph N J, ∀ᵐ x ∂volume,
      ⇑(energyValue J z x) =ᵐ[volume] fun y => η y • ξ x • V [j] (x,y) := by
    refine (src.seed_first I R ξ η sx sy j ⟨df j,md j,eq j⟩).elim fun z read => ⟨z,?_⟩
    rw [read]
    exact topZeroSlices_ae (firstLift_seed_cut_mem ξ η sx sy (mt j))
  have kin := m1_window_letter_kinetic I R P hb ξ η sx sy sub V k edge mv mt tight base seed
  have order := kin.1
  refine kin.2.elim fun W hW => hW.elim fun DX hD => ?_
  have seen := hD.1
  have rep := hD.2.1
  have weak := hD.2.2
  have sw' := sw.trans sy
  have inside : tsupport (⇑ξ) ×ˢ tsupport (⇑«ω») ⊆ O := fun _ h => sub ⟨h.1,sw h.2⟩
  have le : volume.restrict O ≤ volume.restrict (ball (0 : Chart d) (b/2)) :=
    Measure.restrict_mono_set volume (ball_subset_ball lb)
  have raw : (fun z => I (f z)) =ᵐ[volume.restrict O] V [] := ae_mono le root
  have dif := src.seed_form_difference I inj [] (by simp) f df mf md root eq ξ η sx sy
  have mu := dif.1
  have me := dif.2.1
  have dy := dif.2.2.1
  refine (src.seed_first I R ξ «ω» sx sw' k ⟨df k,md k,eq k⟩).elim fun w read => ?_
  have ev := m1_letter_seed_eval I ξ «ω» sx sw' (df k) (V [k]) (md k) (eq k) (energyValue J w) read
  have val : ∀ᵐ x ∂volume, ⇑(energyValue J w x) =ᵐ[volume] fun y => «ω» y • ξ x • V [k] (x,y) := by
    rw [read]
    exact topZeroSlices_ae (firstLift_seed_cut_mem ξ «ω» sx sw' (mt k))
  refine ⟨order,W,DX,seen,rep,weak,f,df,mf.mono_measure le,raw,?_,mu,
    fun j => firstLift_seed_cut_mem ξ η sx sy (md j),firstLift_seed_cut_mem ξ «ω» sx sw' (Lq.comp_memLp' mf),
    me,dy,w,ev,?_,?_⟩
  · filter_upwards [raw] with z e
    exact (DFunLike.congr_fun act (f z)).trans (congrArg P e)
  · exact (m1_window_letter_read W₀ hb ξ «ω» sx sw' inside V k (edge k) mv (mt k)
      field left (energyValue J w) val).1
  · exact (m1_window_letter_read W₁ hb ξ «ω» sx sw' inside V k (edge k) mv (mt k)
      count right (energyValue J w) val).1

end ThermalCrystals.Ground

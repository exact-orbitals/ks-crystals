import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Read
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerTerminal
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRectangle
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

/-! # Join the X towers on one window using the two original y edges -/

/-! # Read both last derivatives against one local mixed jet -/

noncomputable section
open MeasureTheory Set Filter Metric
namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity
open private alongX alongY transfer from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightForm

variable {n p : ℕ} {Q H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "Sheet" K:max => List (Fin n) → List (Fin 3) → Z → K

private theorem replace_edge {O : Set Z} (ho : MeasurableSet O)
    {f g u v : Z → H} {a : Z} (ef : f =ᵐ[volume.restrict O] u)
    (eg : g =ᵐ[volume.restrict O] v) (raw : edge O u v a) : edge O f g a := by
  intro φ hs hc sub
  exact (transfer ho ef ((tsupport_fderiv_apply_subset (f := φ) ℝ a).trans sub)).trans
    ((raw φ hs hc sub).trans (congrArg Neg.neg (transfer ho eg sub).symm))

end ThermalCrystals.Ground.M1Tight
end

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity

variable {n p : ℕ} {Q H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "Sheet" K:max => List (Fin n) → List (Fin 3) → Z → K

open private alongX alongY reflect_edge from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightForm
open private commute_local from ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Read

set_option maxHeartbeats 1450000 in
/-- Commute each local y edge through the X tower. The original jet
only supplies y edges at X word []. The top y row comes from the
evaluated form graph, including at the last form order. -/
theorem m2_receiver_joint (I : Q →L[ℝ] H) (inj : Function.Injective I)
    {O : Set Z} (ho : MeasurableSet O) (χ : Test n) (sub : tsupport (⇑χ) ⊆ O)
    {C : ℝ} {U : Sheet H} (kin : IsMixedSobolevJet p 2 U)
    (X : Sheet H) (V : Sheet Q) (D : List (Fin n) → List (Fin 3) → Fin 3 → Z → H)
    (root : ∀ v : List (Fin 3), v.length ≤ 2 → X [] v =ᵐ[volume.restrict O] U [] v)
    (x : ∀ w v, w.length ≤ p+1 → v.length ≤ 2 →
      MemLp (X w v) 2 volume ∧ (eLpNorm (X w v) 2 volume).toReal ≤ C)
    (grad : ∀ w v, w.length < p+1 → v.length ≤ 2 →
      HasMixedWeakGradientX (X w v) (fun i => X (i::w) v))
    (q : ∀ w v, w.length ≤ p → v.length ≤ 2 →
      MemLp (V w v) 2 volume ∧ (eLpNorm (V w v) 2 volume).toReal ≤ C ∧
      (fun z => I (V w v z)) =ᵐ[volume.restrict O] X w v ∧
      HasMixedWeakGradientY (fun z => I (V w v z)) (D w v) ∧
      ∀ i, MemLp (D w v i) 2 volume ∧ (eLpNorm (D w v i) 2 volume).toReal ≤ C) :
    let F := joint C χ (X [] [])
    let B := joint C χ (V [] [])
    IsMixedSobolevJet (p+1) 2 F ∧ mixedJetNormSq F (p+1) 2 ≤ budget C χ (p+1) 2 ∧
    IsMixedSobolevJet p 3 F ∧ mixedJetNormSq F p 3 ≤ budget C χ p 3 ∧
    IsMixedSobolevJet p 2 B ∧ mixedJetNormSq B p 2 ≤ budget C χ p 2 ∧
    (fun z => I (B [] [] z)) =ᵐ[volume] F [] [] ∧
    F [] [] =ᵐ[volume] fun z => χ z • U [] [] z := by
  intro F B
  have dx (w : List (Fin n)) (hw : w.length < p+1) (i : Fin n) :
      edge O (X w []) (X (i::w) []) (ex i) := alongX (grad w [] hw (by simp)) i
  have dy (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ p+1)
      (hv : v.length < 2) (i : Fin 3) : edge O (X w v) (X w (i::v)) (ey i) := by
    have next : (i::v).length ≤ 2 := by simpa using hv
    induction w with
    | nil =>
      exact replace_edge ho (root v hv.le) (root _ next)
        (alongY (kin.weakY [] v (by simp) hv) i)
    | cons a w ih =>
      have lt : w.length < p+1 := by simpa using hw
      exact commute_local (alongX (grad w v lt hv.le) a) (alongX (grad w (i::v) lt next) a)
        (ih lt.le)
  obtain ⟨xf,xc,xe⟩ := localize (p := p+1) (q := 2) (C := C) χ sub X x dx dy
  obtain ⟨vf,vc,ve⟩ := localize (p := p) (q := 2) (C := C) χ sub V
    (fun w v hw hv => ⟨(q w v hw hv).1,(q w v hw hv).2.1⟩)
    (fun w hw i => reflect_edge I inj ho (q w [] hw.le (by simp)).1
      (q (i::w) [] (by simpa using hw) (by simp)).1 (q w [] hw.le (by simp)).2.2.1
      (q (i::w) [] (by simpa using hw) (by simp)).2.2.1 (dx w (by omega) i))
    (fun w v hw hv i => reflect_edge I inj ho (q w v hw hv.le).1
      (q w (i::v) hw (by simpa using hv)).1 (q w v hw hv.le).2.2.1
      (q w (i::v) hw (by simpa using hv)).2.2.1 (dy w v (by omega) hv i))
  have matchForm : (fun z => I (B [] [] z)) =ᵐ[volume] F [] [] := by
    filter_upwards [ve,xe,(ae_restrict_iff' ho).mp (q [] [] (by simp) (by simp)).2.2.1] with z a b h
    change I (B [] [] z) = F [] [] z
    change B [] [] z = χ z • V [] [] z at a
    change F [] [] z = χ z • X [] [] z at b
    rw [a,b,map_smul]
    by_cases hz : z ∈ tsupport (⇑χ)
    · exact congrArg (fun t => χ z • t) (h (sub hz))
    · rw [image_eq_zero_of_notMem_tsupport hz,zero_smul,zero_smul]
  have base : F [] [] =ᵐ[volume] fun z => χ z • U [] [] z := by
    filter_upwards [xe,(ae_restrict_iff' ho).mp (root [] (by simp))] with z e h
    refine e.trans ?_
    change χ z • X [] [] z = χ z • U [] [] z
    by_cases hz : z ∈ tsupport (⇑χ)
    · rw [h (sub hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz,zero_smul,zero_smul]
  let Y : Sheet H := fun w v => match v with
    | [] => X w []
    | i::t => if t.length = 2 then D w t i else X w (i::t)
  have low (w : List (Fin n)) (v : List (Fin 3)) (hv : v.length ≤ 2) : Y w v = X w v := by
    cases v with
    | nil => rfl
    | cons i t => simp only [List.length_cons] at hv; exact if_neg (by omega)
  suffices y : IsMixedSobolevJet p 3 F ∧ mixedJetNormSq F p 3 ≤ budget C χ p 3 ∧
      F [] [] =ᵐ[volume] fun z => χ z • Y [] [] z from
    ⟨xf,xc,y.1,y.2.1,vf,vc,matchForm,base⟩
  refine localize (p := p) (q := 3) (C := C) χ sub Y ?_ ?_ ?_
  · intro w v hw hv
    by_cases h : v.length ≤ 2
    · rw [low w v h]
      have u := x w v (by omega) h
      exact u
    cases v with
    | nil => simp at h
    | cons i t =>
      simp only [List.length_cons] at h hv
      have eq : t.length = 2 := by omega
      rw [show Y w (i::t) = D w t i from if_pos eq]
      exact (q w t hw eq.le).2.2.2.2 i
  · intro w hw i
    exact dx w (by omega) i
  · intro w v hw hv i
    rw [low w v (by omega)]
    by_cases eq : v.length = 2
    · rw [show Y w (i::v) = D w v i from if_pos eq]
      have a := q w v hw eq.le
      exact replace_edge ho a.2.2.1.symm
        (Filter.Eventually.of_forall fun _ => rfl) (alongY a.2.2.2.1 i)
    · rw [low w (i::v) (by simp only [List.length_cons]; omega)]
      exact dy w v (by omega) (by omega) i

end ThermalCrystals.Ground.M1Tight

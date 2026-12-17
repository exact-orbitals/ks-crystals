import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterBalance
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterRegular

/-! # Insert the actual empty and first Q columns into the regular form -/

/-! # The two actual solution columns of the varying receiver form -/

noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private map_slices from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {n : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- f is the fine empty Q row, df its fine [k] successor, and g
the field empty Q row. The first result moves one gate into the
empty column of Bₖ. The second keeps the full fine [k] column in
B₀. Only the empty-word comparison is needed across observations. -/
theorem m1_letter_form_probes (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (R : E ≃L[ℝ] energyGraph 3 I) (A : Q →L[ℝ] Q) (P : H →L[ℝ] H)
    (act : I.comp A = P.comp I)
    (ξ : Cutoff n) (η ω : Cutoff 3) (one : ∀ y ∈ tsupport (⇑ω), η y = 1)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume)
    {O : Set (Space n × Phys)} (ho : MeasurableSet O)
    (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑ω) ⊆ O)
    (f df g : Space n × Phys → Q)
    (base : (fun z => P (I (f z))) =ᵐ[volume.restrict O] fun z => I (g z))
    (v : Column n (Column 3 H)) :
    let U := fun (ρ : Cutoff 3) (a : Space n × Phys → Q) (z : Space n × Phys) =>
      ρ z.2 • ξ z.1 • a z
    let J := (energyValue I).comp R.toContinuousLinearMap
    MemLp (U η f) 2 volume → MemLp (U η df) 2 volume → MemLp (U ω g) 2 volume →
    (∀ᵐ x ∂volume, I.compLpL 2 volume (topZeroSlices (U ω df) x) = v x) →
    ∀ w : energyGraph n J, energyValue J w = v →
      A.compLpL 2 volume (cutColumn ω (probe b (topZeroSlices (U η f)))) =
        probe b (topZeroSlices (U ω g)) ∧
      energyTransverse I (R (probe b (energyTransverse J w))) =
        cutColumn ω (probe b (topZeroSlices (U η df))) := by
  intro U J mf mdf mg eval w val
  have hc := m1_seed_form_cut ξ η ω one b f mf
  have mc := hc.1
  have c := hc.2
  have d := (m1_seed_form_cut ξ η ω one b df mdf).2
  have read : (fun z => A (U ω f z)) =ᵐ[volume] U ω g := by
    filter_upwards [(ae_restrict_iff' ho).mp base] with z e
    change A (ω z.2 • ξ z.1 • f z) = ω z.2 • ξ z.1 • g z
    rw [map_smul,map_smul]
    by_cases ix : z.1 ∈ tsupport (⇑ξ)
    · by_cases iy : z.2 ∈ tsupport (⇑ω)
      · have a : A (f z) = g z :=
          inj ((DFunLike.congr_fun act (f z)).trans (e (sub ⟨ix,iy⟩)))
        rw [a]
      · rw [image_eq_zero_of_notMem_tsupport iy,zero_smul,zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport ix,zero_smul,zero_smul]
  have joint : topZeroSlices (fun z => A (U ω f z)) = topZeroSlices (U ω g) := by
    rw [EventuallyEq,Measure.volume_eq_prod] at read
    apply Lp.ext
    filter_upwards [topZeroSlices_ae (A.comp_memLp' mc),topZeroSlices_ae mg,
      Measure.ae_ae_of_ae_prod read] with x h e a
    apply Lp.ext
    filter_upwards [h,e,a] with y hy ey ay
    exact hy.trans (ay.trans ey.symm)
  constructor
  · exact (congrArg (A.compLpL 2 (volume : Measure Phys)) c).trans
      ((probe_fiber (A.compLpL 2 (volume : Measure Phys)) b _).symm.trans
        (congrArg (probe b) ((map_slices A mc).trans joint)))
  · exact (m1_seed_form_read I inj R (topZeroSlices (U ω df)) v eval b w val).trans d.symm

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

/-- The joint representative of firstLiftCutRow, prior to currying. -/
def m1LetterCut {n : ℕ} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (ξ : Cutoff n) (η : Cutoff 3) (f : Space n × Phys → Q) (z : Space n × Phys) : Q :=
  η z.2 • ξ z.1 • f z

/-- The exact seed_form_difference derivative, including the padded cutoff. -/
def m1LetterEdge {n : ℕ} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (ξ : Cutoff n) (η : Cutoff 3) (f : Space n × Phys → Q)
    (df : Fin 3 → Space n × Phys → Q) (i : Fin 3) (z : Space n × Phys) : Q :=
  m1LetterCut ξ (cutDeriv i η) f z + m1LetterCut ξ η (df i) z

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap LiftRegularity PhysicalBoundary TopZero GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {B : ℕ → ℝ} {d : ℕ}
    {Q : E.NormingExteriorForm hn green X Y σ C}
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
local notation "S" => Λ.supercell l hl
local notation "N" => (2*d+3)
local notation "K" => ColumnSpace' S n

/-- Restore C before splitting the physical form. B₀ retains both
test gates. The positive Bₖ term here will be subtracted exactly once
in m1_letter_balance. Only the empty-word weak form edge is used. -/
theorem PhysicalSecondTagFields.m1_letter_form_join
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a)
    (R : T ≃L[ℝ] energyGraph 3 (Q.evaluation.restrictScalars ℝ))
    (A : T →L[ℝ] T) {b : Rep n} (L : Q.Carrier →L[ℝ] Q.Carrier)
    (act : ∀ z, Q.evaluation (L z) = twoHoleColumnMult S b (Q.evaluation z))
    (ξ : Cutoff N) (η «ω» : Cutoff 3) (k : Fin 3)
    {O : Set (Chart d)} (ho : MeasurableSet O) (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a)
    (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑«ω») ⊆ O)
    (inside : tsupport (⇑«ω») ⊆ ball (0 : Phys) a)
    {Y₀ : Set Phys} (oy : IsOpen Y₀) (small : tsupport (⇑«ω») ⊆ Y₀)
    (one : ∀ y ∈ Y₀, η y = 1)
    {φ : PartialWaveSpace d → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (px : ∀ x ∈ tsupport φ, ξ x = 1)
    {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ) (θ : Q.Carrier)
    (J₀ : K →L[ℂ] K) (sym : J₀.toLinearMap.IsSymmetric)
    (fix : Q.evaluation (L (L θ)) = J₀ (Q.evaluation (L (L θ))))
    (fine mode : Chart d → K) (absorb : ∀ z, J₀ (fine z) = J₀ (mode z))
    (U : Chart d → ℂ) (W : Chart d → Q.Carrier) (mw : MemLp W 2 volume)
    (scalar : U =ᵐ[volume.restrict O] fun z => inner ℂ (Q.evaluation (L (L θ))) (J₀ (mode z)))
    (measured : (fun z => Q.evaluation (W z)) =ᵐ[volume.restrict O] fine)
    (f : Chart d → Q.Carrier) (df : Fin 3 → Chart d → Q.Carrier) (g : Chart d → Q.Carrier)
    (root : (fun z => Q.evaluation (f z)) =ᵐ[volume.restrict O] fine)
    (base : (fun z => twoHoleColumnMult S b (Q.evaluation (f z))) =ᵐ[volume.restrict O]
      fun z => Q.evaluation (g z))
    (mf : MemLp (m1LetterCut ξ η f) 2 volume)
    (md : ∀ j, MemLp (m1LetterCut ξ η (df j)) 2 volume)
    (mg : MemLp (m1LetterCut ξ «ω» g) 2 volume)
    (me : ∀ j, MemLp (m1LetterEdge ξ η f df j) 2 volume)
    (edge : HasHilbertWeakGradientN (topZeroOuter (m1LetterCut ξ η f))
      (fun j => topZeroOuter (m1LetterEdge ξ η f df j))) :
    let I := Q.evaluation.restrictScalars ℝ
    let P := (twoHoleColumnMult S b).restrictScalars ℝ
    let J := (energyValue I).comp R.toContinuousLinearMap
    let p : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    let z := R.symm (yGraphTest I ψ sy cy θ)
    let β := -yTestDerivative k (⇑«ω» * ψ)
    let B₀ := F.lp 0 Fin.elim0
    let Bₖ := F.lp 1 (Fin.cons (yAxis k) Fin.elim0)
    let u := topZeroSlices (m1LetterCut ξ «ω» g)
    J.comp A = (P.compLpL 2 volume).comp J →
    ∀ w : energyGraph N J,
      (∀ᵐ x ∂volume, I.compLpL 2 volume (topZeroSlices (m1LetterCut ξ «ω» (df k)) x) =
        energyValue J w x) →
      (pair φ β (fun r => m3ReceiverForm F (L (L θ)) r.2 (W r))).re + C * (pair φ β U).re =
        inner ℝ (secondTagFormAction Bₖ (probe p u)) (energyTransverse I (R (A z))) +
        inner ℝ (secondTagFormAction B₀ (energyTransverse I (R (probe p (energyTransverse J w)))))
          (energyTransverse I (R (A (A z)))) := by
  intro I P J p z β B₀ Bₖ u cmp w eval
  let V := topZeroSlices (m1LetterCut ξ η f)
  let Vf := probe p V
  let Vd := probe p (topZeroSlices (m1LetterCut ξ η (df k)))
  let dV := fun j => probe p (topZeroSlices (m1LetterEdge ξ η f df j))
  have py : ∀ y ∈ tsupport (⇑«ω»), η y = 1 := fun y h => one y (small h)
  have support : tsupport φ ×ˢ tsupport (⇑«ω») ⊆ O := by
    intro r h
    refine sub ⟨?_,h.2⟩
    by_contra hx
    exact one_ne_zero ((px _ h.1).symm.trans (image_eq_zero_of_notMem_tsupport hx))
  have rr := m1_letter_regular_read (L (L θ)) J₀ sym fix fine mode absorb ho
    scalar measured root V ξ η (topZeroSlices_ae mf) «ω» px py support
  have sc := rr.1
  have read := rr.2
  have reg := F.m1_letter_regular ha (L (L θ)) ho hy sx cx sy cy «ω» k support mw U sc V read
  have sf := m1_seed_form_column ξ η oy one sx.continuous cx f df mf me edge md
  have weak := sf.1
  have matchv := sf.2
  have dy : ∀ᵐ y ∂volume, y ∈ tsupport (⇑«ω») → dV k y = Vd y :=
    (matchv k).mono fun _ h e => h (small e)
  have edgePair := F.m1_letter_form ha k «ω» inside Vf Vd dV weak dy L act sy cy θ
  have action : I.comp L = P.comp I := ContinuousLinearMap.ext act
  have inj : Function.Injective I := physicalEvaluation_injective Q
  have fp := m1_letter_form_probes I inj R L P action ξ η «ω» py p ho sub
    f (df k) g base (energyValue J w) mf (md k) mg eval w rfl
  have empty := fp.1
  have first := fp.2
  have st := m1_seed_form_test I inj R A L P action sy cy θ cmp
  have single := st.1
  have twice := st.2
  change L.compLpL 2 volume (cutColumn «ω» Vf) = probe p u at empty
  change energyTransverse I (R (probe p (energyTransverse J w))) = cutColumn «ω» Vd at first
  let t := jetColumn (fun y => ψ y • L θ)
  change energyTransverse I (R (A z)) = t at single
  change energyTransverse I (R (A (A z))) = L.compLpL 2 volume t at twice
  exact (reg.trans edgePair).trans (congrArg₂ (· + ·)
    (congrArg₂ (fun s t => inner ℝ (secondTagFormAction Bₖ s) t) empty single.symm)
    (congrArg₂ (fun s t => inner ℝ (secondTagFormAction B₀ s) t) first.symm twice.symm))

end ThermalCrystals.Ground.GroundCell

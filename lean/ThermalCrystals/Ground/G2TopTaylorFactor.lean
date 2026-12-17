import ThermalCrystals.Ground.G2TopTaylorTensor
import ThermalCrystals.Ground.G1ReceiverProductJet

/-! # Insert a positive-order Taylor coefficient in the four-term receiver product -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology Nat

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
open private isOpen_greenOffPole from ThermalCrystals.GreenLocalRepresentative

/-- The two middle slots read the complementary one-letter words.
Unused entries have zero coefficient. -/
def g2LowerInputs (v : List (Fin 3)) : Fin 4 → List (Fin 3) :=
  ![v,v.tail,v.take 1,[]]

theorem g2_lower_inputs_length (v : List (Fin 3)) (hv : v.length ≤ 2) :
    ∀ q, (g2LowerInputs v q).length ≤ 2 := by
  intro q
  fin_cases q
  · exact hv
  · change v.tail.length ≤ 2
    rw [List.length_tail]
    omega
  · change (v.take 1).length ≤ 2
    rw [List.length_take]
    omega
  · exact Nat.zero_le _

private theorem lower_four_terms {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {s C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (O : Phys → K →L[ℝ] K) (L B : K →L[ℝ] K) (P : List (Fin 3) → Phys → ℝ)
    (hB : ‖B‖ ≤ 1)
    (hO : AEStronglyMeasurable O (volume.restrict (ball 0 s)) ∧
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), ‖O y‖ ≤ D)
    (hP : ∀ w, w.length ≤ 2 → ContDiffOn ℝ ∞ (P w) (ball 0 s))
    (cap : ∀ w, w.length ≤ 2 → ∀ y ∈ ball 0 s, |P w y| ≤ C)
    (affine : ∀ y ∈ ball 0 s, ∀ z, O y z = L z + P [] y • B z)
    (v : List (Fin 3)) (hv : v.length ≤ 2) :
    let ν := (volume : Measure Phys).restrict (ball 0 s)
    ∃ A : Fin 4 → Phys → K →L[ℝ] K,
      (∀ q, AEStronglyMeasurable (A q) ν ∧ ∀ᵐ y ∂ν, ‖A q y‖ ≤ D+C) ∧
      ∀ J, ∀ y ∈ ball 0 s, g1AffineReceiverJet2 L B P J v y =
        ∑ q, A q y (J (g2LowerInputs v q) y) := by
  intro ν
  let ok := fun T : Phys → K →L[ℝ] K =>
    AEStronglyMeasurable T ν ∧ ∀ᵐ y ∂ν, ‖T y‖ ≤ D+C
  let d := fun (w : List (Fin 3)) y => P w y • B
  have orig : ok O :=
    ⟨hO.1,hO.2.mono fun _ h => h.trans (le_add_of_nonneg_right hC)⟩
  have pad : ok 0 := by
    refine ⟨aestronglyMeasurable_const,.of_forall fun _ => ?_⟩
    simpa using add_nonneg hD hC
  have der (w : List (Fin 3)) (hw : w.length ≤ 2) : ok (d w) := by
    refine ⟨((hP w hw).continuousOn.aestronglyMeasurable measurableSet_ball).smul_const B,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have op := ContinuousLinearMap.opNorm_smul_le (P w y) B
    rw [Real.norm_eq_abs] at op
    exact op.trans (((mul_le_of_le_one_right (abs_nonneg _) hB).trans
      (cap w hw y hy)).trans (le_add_of_nonneg_left hD))
  have four (a b c f : Phys → K →L[ℝ] K) (ha : ok a) (hb : ok b) (hc : ok c) (hf : ok f) :
      ∀ q : Fin 4, ok (![a,b,c,f] q) := by
    intro q
    fin_cases q
    · exact ha
    · exact hb
    · exact hc
    · exact hf
  rcases v with _ | ⟨i, _ | ⟨j, _ | ⟨k,w⟩⟩⟩
  · refine ⟨![O,0,0,0],four _ _ _ _ orig pad pad pad,?_⟩
    intro J y hy
    simp [Fin.sum_univ_four,g2LowerInputs,g1AffineReceiverJet2,affine y hy]
  · refine ⟨![O,d [i],0,0],four _ _ _ _ orig (der [i] (by simp)) pad pad,?_⟩
    intro J y hy
    simp [Fin.sum_univ_four,g2LowerInputs,g1AffineReceiverJet2,affine y hy,d]
  · refine ⟨![O,d [i],d [j],d [i,j]],four _ _ _ _ orig (der [i] (by simp))
      (der [j] (by simp)) (der [i,j] (by simp)),?_⟩
    intro J y hy
    simp [Fin.sum_univ_four,g2LowerInputs,g1AffineReceiverJet2,affine y hy,d,add_assoc]
  · simp only [List.length_cons] at hv
    omega

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q*l^3-2
local notation "K" => ColumnSpace' S ncol

/-- Insert an arbitrary Taylor coefficient in the fixed affine product.
The sharp support and field quotient do not depend on the receiver.
The input C bounds the normalized scalar row, including its factorial. -/
theorem g2_top_taylor_factor (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (Z ζ o : ℝ)
    {δ t D s C : ℝ} (ht : 0 < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * (δ / 2))
    (sep : ChartSeparated M c D) (clear : t + ρ ≤ D)
    (inj : max t ρ < greenInjectivityRadius S)
    (hy : ∀ y ∈ ball (0 : Phys) s, R-c+y ∈ greenOffPole S)
    {n : ℕ} (hn : 0 < n) (ι : Fin n → Fin 3) {D₀ : ℝ} (hC : 0 ≤ C) (hD₀ : 0 ≤ D₀) :
    let Y := ball (0 : Phys) s
    let P := g2TaylorPairRow ((Λ.supercell l hl).lift g.value) (R-c) ι
    (∀ w : List (Fin 3), w.length ≤ 2 → ContDiffOn ℝ ∞ (P w) Y) →
    (∀ w : List (Fin 3), w.length ≤ 2 → ∀ y ∈ Y, |P w y| ≤ C) →
    (∀ w : List (Fin 3), w.length < 2 → ∀ y ∈ Y, ∀ i,
      fderiv ℝ (P w) y (EuclideanSpace.single i 1) = P (i::w) y) →
    (∀ y ∈ Y, pairCoeffs (fun z => pairTaylorFn ((Λ.supercell l hl).lift g.value)
      (R-c+z)) n ι y / n.factorial = P [] y) →
    let ν := (volume : Measure Phys).restrict Y
    let O := fun y => (E.g2TopFactor η c R Z ζ o δ
      (g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ/2) x y) n ι)).restrictScalars ℝ
    let Row := List (Fin 3) → Phys → K
    (AEStronglyMeasurable O ν ∧ ∀ᵐ y ∂ν, ‖O y‖ ≤ D₀) →
    ∃ Q : Row → Row,
      (∀ J, IsHilbertSobolevJetOn Y 2 J → IsHilbertSobolevJetOn Y 2 (Q J)) ∧
      (∀ J, ∀ y ∈ Y, Q J [] y = O y (J [] y)) ∧
      ∀ v : List (Fin 3), v.length ≤ 2 →
        ∃ A : Fin 4 → Phys → K →L[ℝ] K,
          (∀ q, AEStronglyMeasurable (A q) ν ∧ ∀ᵐ y ∂ν, ‖A q y‖ ≤ D₀+C) ∧
          ∀ J, ∀ y ∈ Y, Q J v y = ∑ q, A q y (J (g2LowerInputs v q) y) := by
  classical
  intro Y P hP cap hd base ν O Row hO
  have hV := isOpen_greenOffPole S
  let F := E.twoHoleFieldSymbol η c R Z ζ o
  let W := E.twoHoleWeightRep η hη c R Z ζ o 1 0
  have hm : Measurable F := by
    have hw : (fun p : ColumnIndex' ncol => W p.2.2.2) = F := by
      funext p
      change E.twoHoleWeightFn η c R Z ζ o 1 0 (fun i => (p.2.2.2 i).1) =
        E.twoHoleFieldFn η c R Z ζ o (fun i => (p.2.2.2 i).1)
      simp only [twoHoleWeightFn,Real.rpow_one,Real.rpow_zero,mul_one]
    rw [← hw]
    exact W.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) ncol
  let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) ((8*δ)/(l:ℝ)) ncol
  let V := A.indicator (fun p => j p / F p)
  have hVb (p : ColumnIndex' ncol) : |j p / F p| ≤ 1 := by
    have hF : 1 ≤ F p := E.one_le_twoHoleFieldFn η c R Z ζ o _
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le hF)]
    exact (div_le_self (abs_nonneg _) hF).trans (abs_twoHoleSmooth_le _ _ _ _ p)
  have hVm : BddSymbol V :=
    BddSymbol.indicator (f := fun p => j p / F p)
      ⟨(measurable_twoHoleSmooth _ _ _ _).div hm,1,hVb⟩ (measurableSet_twoHoleSupport _ _ _ _)
  let B := (spectatorMul' S ncol V).restrictScalars ℝ
  have hB : ‖B‖ ≤ 1 := by
    unfold B
    rw [ContinuousLinearMap.norm_restrictScalars]
    refine norm_spectatorMul'_le hVm.meas zero_le_one ?_
    intro p
    by_cases hp : p ∈ A
    · simpa only [V,indicator_of_mem hp] using hVb p
    · simp [V,hp]
  let U := V * E.g2LowerTagCoeff η c n ι
  have hU : BddSymbol U := hVm.mul (E.g2_top_lower_tag_bdd η hη c n ι)
  let L := (spectatorMul' S ncol U).restrictScalars ℝ
  have affine (y : Phys) (h : y ∈ Y) (z : K) : O y z = L z + P [] y • B z := by
    let q := g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ/2) x y) n ι
    have hPair : ContDiffAt ℝ n ((Λ.supercell l hl).lift g.value) (R-c+y) :=
      (g.smooth.contDiffAt (hV.mem_nhds (hy y h))).of_le (by simp)
    have hq : q = A.indicator (fun p => E.g2LowerTagCoeff η c n ι p + P [] y) := by
      rw [← base y h]
      exact E.g2_top_lower_coeff_eq hN g η hη c R y ht fit sep clear inj n hn ι hPair
    have eq : (fun p => j p * (q p / F p)) = U + (fun p => P [] y * V p) := by
      rw [hq]
      funext p
      by_cases hp : p ∈ A
      · simp only [U,V,Pi.add_apply,Pi.mul_apply,indicator_of_mem hp,div_eq_mul_inv]
        ring
      · simp [U,V,hp]
    change spectatorMul' S ncol (fun p => j p * (q p / F p)) z = _
    rw [eq,spectatorMul'_add hU (hVm.const_mul _),spectatorMul'_smul hVm]
    change L z + (P [] y : ℂ) • B z = L z + P [] y • B z
    have hs : P [] y • B z = (P [] y : ℂ) • B z :=
      RCLike.real_smul_eq_coe_smul (P [] y) (B z)
    exact congrArg (fun x : K => L z + x) hs.symm
  refine ⟨g1AffineReceiverJet2 L B P,?_,?_,?_⟩
  · exact g1_affine_receiver_jet2_holds isOpen_ball L B P hP (fun w hw => ⟨C,cap w hw⟩) hd
  · exact fun J y h => (affine y h (J [] y)).symm
  · exact lower_four_terms hC hD₀ O L B P hB hO hP cap affine

end GroundCell
end ThermalCrystals.Ground

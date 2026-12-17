import ThermalCrystals.Ground.NormingDetectionPair
import ThermalCrystals.Ground.NormingFormMultiplier
import ThermalCrystals.Ground.NormingPhysicalTest

/-! # A norming test for the geometrically and jointly field-trimmed physical trace -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol

private theorem sharp_mono {c R : Cell} {a b : ℝ} (h : a≤b) {n : ℕ} {p : ColumnIndex' n}
    (one : twoHoleSymbol c R b n p=1) : twoHoleSymbol c R a n p=1 := by
  by_cases hb : p ∈ twoHoleSupport c R b n
  · have ha : p ∈ twoHoleSupport c R a n := fun i =>
      ⟨(mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans (hb i).1,
       (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans (hb i).2⟩
    simp [twoHoleSymbol,ha]
  · simp [twoHoleSymbol,hb] at one

private theorem pad_fixes {S : Lattice} {n : ℕ} {c R : Cell} {a : ℝ} (ha : 0<a)
    (u : ColumnSpace' S n) (support : ∀ᵐ p ∂columnMeasure' S n, u p≠0 → twoHoleSymbol c R a n p=1) :
    twoHoleSmoothMask S n c R (a/2) u=u := by
  apply Lp.ext
  filter_upwards [twoHoleSmoothMask_coe S n c R (a/2) u,support] with p hp one
  rw [hp]
  by_cases z : u p=0
  · simp [z]
  · have h : twoHoleSymbol c R (2*(a/2)) n p=1 := by rw [show 2*(a/2)=a by ring]; exact one z
    rw [twoHoleSmooth_eq_one (half_pos ha) h]; simp

/-- With fixed radii, the finite-system constant in front of the form norm is
uniform in the supercell, ensemble and cap K. The two moment terms are exactly
the physical count-majorant and the integrated two-patch field acting on the
geometrically trimmed trace. The receiving trace is tested without its mask. -/
theorem exists_physical_normingWave_detection {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys}
    (hne : c≠R) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r₁ r₂ a : ℝ) (ha : 0<a) :
    ∃ D ≥ (0:ℝ), ∃ d > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ C ≥ (0:ℝ), ∃ l₀ : ℕ,
    ∀ l (hl : 1≤l), l₀≤l → ∀ (Γ : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
        (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    let b := a/(l:ℝ)
    ∃ Q : Γ.NormingExteriorForm hN gr X Y (δ/(l:ℝ)) C,
    ∀ {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V), O ⊆ closedBall c r₁ → V ⊆ closedBall R r₂ →
    ∀ {I J : Phys → Phys} (hI : ContDiffOn ℝ 1 I O) (hJ : ContDiffOn ℝ 1 J V),
    let s := rep S _ (countSmooth S l X Y n)
    let m := rep S _ (patchAmplitude_smooth Γ.cell.green_eq η hI hJ hO hV (n:=n))
    let f := normingPhysicalPair s m
    ∀ K τ : ℝ, 1≤K → 0<τ → τ≤Real.sqrt 2*d → ∀ (w : ColumnSpace' S n) (z : Q.Carrier),
    let u := twoHoleSmoothMask S n X Y (2*b) w
    let v := twoHoleColumnMult S (normingFieldGate f K) u
    let ξ := normingWavePower Q.evaluation τ 0 v
    Q.evaluation z=u →
    (‖u‖^2-(‖twoHoleColumnMult S s u‖^2+‖twoHoleColumnMult S m u‖^2)/K^2
       - τ*D*‖z‖*‖twoHoleSmoothMask S n X Y (b/2) w‖ ≤ (inner ℂ ξ w).re) ∧
    ∀ᵐ p ∂columnMeasure' S n, (twoHoleSymbol X Y b n p=0 ∨ 8*K^2≤normingJointSquare f p.2.2.2) →
      ξ p=0 ∧ normingWavePower Q.evaluation τ 1 v p=0 := by
  obtain ⟨B,hB,lB,budget⟩ := norming_physical_pair_cost Λ η hη r₁ r₂
  obtain ⟨A,hA,gateCost⟩ := normingFieldGate_cost
  obtain ⟨d,hd,δ₀,hδ₀,models⟩ := exists_physical_normingWave_support M hne η hη r₁ r₂ a ha
  let L := A*B
  have hL : 0≤L := mul_nonneg hA hB
  refine ⟨Real.sqrt (4+L),Real.sqrt_nonneg _,d,hd,δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨C,hC,lC,forms⟩ := models δ hδ small
  refine ⟨C,hC,max lC lB,?_⟩
  intro l hl large Γ n hN gr S X Y b
  obtain ⟨Q,prop⟩ := forms l hl ((le_max_left ..).trans large) Γ hN gr
  refine ⟨Q,?_⟩
  intro O V hO hV Oc VR I J hI hJ s m f K τ hK hτ reach w z u v ξ uz
  have hK' : 0<K := zero_lt_one.trans_le hK
  have lp : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  have hb : 0<b := div_pos ha lp
  let G := normingPairDerivatives (first (countSmooth S l X Y n))
    (first (patchAmplitude_smooth Γ.cell.green_eq η hI hJ hO hV (n:=n)))
  let g := normingFieldGate f K
  have sf (k : Fin 2) (π : Equiv.Perm (Fin n)) (q : SectorConfig n) : f k (q ∘ π)=f k q := by
    fin_cases k
    · exact twoHoleCountMajorant_perm l X Y (fun i => (q i).1) π
    · exact patchAmplitude_perm Γ.cell.green_eq η hI hJ hO hV π q
  have sym (π : Equiv.Perm (Fin n)) (q : SectorConfig n) : g (q ∘ π)=g q := by
    change upperCountGate _ (∑ k, (f k (q ∘ π))^2)=upperCountGate _ (∑ k, (f k q)^2)
    simp only [sf]
  have cost (q : SectorConfig n) : (∑ i, ∑ j, ((normingFieldDerivatives f G K).d i j q)^2)≤L := by
    have bgt := budget l ((le_max_right ..).trans large) hl Γ.cell.green_eq c R hO hV Oc VR hI hJ q
    have h := gateCost f G 0 hB hK' q bgt
    rw [Fintype.sum_prod_type] at h
    exact h.trans (div_le_self hL hK)
  obtain ⟨vQ,hvQ,hvEnergy⟩ := Γ.normingExteriorForm_multiplier Q (normingFieldDerivatives f G K)
    (fun q => by rw [abs_of_nonneg (normingFieldGate_range f K q).1]; exact (normingFieldGate_range f K q).2)
    sym cost z
  rw [uz] at hvQ
  change Q.evaluation vQ=v at hvQ
  have rangeNorm := (Q.evaluation.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  have hnv : ‖vQ‖≤Real.sqrt (4+L)*‖z‖ := by
    have hmass := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) rangeNorm 2) hL
    have sq : (Real.sqrt (4+L)*‖z‖)^2=(4+L)*‖z‖^2 := by rw [mul_pow,Real.sq_sqrt (by linarith)]
    nlinarith only [hvEnergy,hmass,sq,norm_nonneg vQ,mul_nonneg (Real.sqrt_nonneg (4+L)) (norm_nonneg z)]
  let P := twoHoleSmoothMask S n X Y (b/2)
  have start : ∀ᵐ p ∂columnMeasure' S n, v p≠0 →
      twoHoleSymbol X Y (2*b) n p=1 ∧ normingJointSquare f p.2.2.2≤2*K^2 := by
    filter_upwards [twoHoleColumnMult_ae g u,twoHoleSmoothMask_coe S n X Y (2*b) w] with p h1 h2
    change v p=_ at h1
    change u p=_ at h2
    intro nz
    refine ⟨(twoHoleSymbol_mem X Y (2*b) n p).resolve_left (fun hz => nz ?_),le_of_not_gt (fun h => nz ?_)⟩
    · rw [h1,h2,twoHoleSmooth_eq_zero (by positivity) hz]; simp
    · have off : g p.2.2.2=0 := upperCountGate_zero (sq_pos_of_pos hK') h.le
      rw [h1,off]; simp
  have square (p : ColumnIndex' n) : normingJointSquare f p.2.2.2=
      (twoHoleCountMajorant l X Y (fun i => (p.2.2.2 i).1))^2+
      (patchAmplitude S Γ.cell.green η I J O V (fun i => (p.2.2.2 i).1))^2 := by
    change (∑ k, (f k p.2.2.2)^2)=_
    rw [Fin.sum_univ_two]; rfl
  have propagated := prop hO hV Oc VR hI hJ K τ hK hτ reach v
    (start.mono fun p hp nz => ⟨(hp nz).1,(square p).symm.trans_le (hp nz).2⟩)
  have finish : ∀ᵐ p ∂columnMeasure' S n, (twoHoleSymbol X Y b n p=0 ∨ 8*K^2≤normingJointSquare f p.2.2.2) →
      ξ p=0 ∧ normingWavePower Q.evaluation τ 1 v p=0 :=
    propagated.mono fun p hp cond => hp (cond.imp_right fun he => he.trans_eq (square p))
  refine ⟨?_,finish⟩
  have sourceFix : P v=v := pad_fixes hb v (start.mono fun p h nz => sharp_mono (by linarith : b≤2*b) (h nz).1)
  have outputFix : P ξ=ξ := pad_fixes hb ξ (finish.mono fun p h nz =>
    (twoHoleSymbol_mem X Y b n p).resolve_left fun zero => nz (h (Or.inl zero)).1)
  have hpair := normingWave_detection_error Q.evaluation hτ vQ w P (isSelfAdjoint_twoHoleSmoothMask ..)
    (by rwa [hvQ]) (by rwa [hvQ])
  rw [hvQ] at hpair
  have det := normingFieldGate_detection f hK' (twoHoleSmoothRep n X Y (2*b))
    (fun q => ⟨twoHoleSmooth_nonneg X Y (2*b) n (0,0,0,q),twoHoleSmooth_le_one X Y (2*b) n (0,0,0,q)⟩) w
  dsimp only at det
  rw [Fin.sum_univ_two] at det
  change ‖u‖^2-(‖twoHoleColumnMult S s u‖^2+‖twoHoleColumnMult S m u‖^2)/K^2≤(inner ℂ v w).re at det
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnv hτ.le) (norm_nonneg (P w))
  change _≤(inner ℂ ξ w).re at hpair ⊢
  linarith only [det,hpair,herr,show τ*(Real.sqrt (4+L)*‖z‖)*‖P w‖=τ*Real.sqrt (4+L)*‖z‖*‖P w‖ by ring]

end ThermalCrystals.Ground

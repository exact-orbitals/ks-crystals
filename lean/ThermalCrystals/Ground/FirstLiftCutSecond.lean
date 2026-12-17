import ThermalCrystals.Ground.FirstLiftCutRow

/-! # Cartesian weak derivative of the localized second receiver row -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity
open private g1_l2_add_mass from ThermalCrystals.Ground.G1MixedShellSuccessor

private theorem firstLift_row_slice {H : Type*} [NormedAddCommGroup H] {n : ℕ}
    {F : Space n × Phys → H} {r s : ℝ}
    (hf : MemLp F 2 (volume.restrict (ball 0 r ×ˢ ball 0 s))) :
    ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
      MemLp (fun x => F (x,y)) 2 (volume.restrict (ball 0 r)) := by
  rw [Measure.volume_eq_prod (Space n) Phys,← Measure.prod_restrict] at hf
  filter_upwards [(hf.integrable_norm_pow (by norm_num)).prod_left_ae,
    hf.aestronglyMeasurable.prodMk_right] with y hy₁ hy₂
  exact (memLp_two_iff_integrable_sq_norm hy₂).2 hy₁

/-- The first and second receiver rows share this cutoff product rule.
The cost uses the length of the predecessor word. -/
theorem FirstLiftOrdered.cut_letter {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {d : ℕ} {r s ε κ A : ℝ} {V : List (Fin 3) → PartialWaveSpace d × Phys → H}
    (src : FirstLiftOrdered d r s ε κ A V)
    (φ : Cutoff (2*d+3)) («ω» : Cutoff 3)
    (hφ : tsupport φ ⊆ ball 0 (r/2)) (hω : tsupport «ω» ⊆ ball 0 s)
    (w : List (Fin 3)) (hw : w.length < 2) (i : Fin 3) (k : Fin (2*d+3)) :
    let F := V (i::w)
    let U := firstLiftCutRow φ «ω» F
    let M := firstLiftReceiverMass d r ε κ (2^w.length*A)
    let N := firstLiftCartesianMass d r ε κ (2^w.length*A)
    let C := firstLiftCutFactor φ «ω»
    let D := firstLiftCutFactor (cutDeriv k φ) «ω»
    MemLp U 2 volume ∧ (∫ z, ‖U z‖^2) ≤ C^2*M ∧
    ∃ W : PartialWaveSpace d × Phys → H,
      MemLp W 2 volume ∧ (∫ z, ‖W z‖^2) ≤ 2*(D^2*M+C^2*N) ∧
      ∀ᵐ y ∂(volume : Measure Phys),
        ∀ ψ : PartialWaveSpace d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          (∫ x, fderiv ℝ ψ x (EuclideanSpace.single k 1) • U (x,y)) =
            -∫ x, ψ x • W (x,y) := by
  intro F U M N C D
  have row := src w hw i
  obtain ⟨_,⟨mF,cF⟩,dF⟩ := row
  obtain ⟨G,mG,cG,test⟩ := dF k
  obtain ⟨mu,cu⟩ := firstLift_cut_row_mass φ «ω» hφ hω mF cF
  obtain ⟨ma,ca⟩ := firstLift_cut_row_mass (cutDeriv k φ) «ω»
    ((firstLift_cut_support φ k).trans hφ) hω mF cF
  obtain ⟨mb,cb⟩ := firstLift_cut_row_mass φ «ω» hφ hω mG cG
  let W (z : PartialWaveSpace d × Phys) :=
    firstLiftCutRow (cutDeriv k φ) «ω» F z + firstLiftCutRow φ «ω» G z
  refine ⟨mu,cu,W,ma.add mb,?_,?_⟩
  · exact (g1_l2_add_mass ma mb).trans
      (mul_le_mul_of_nonneg_left (add_le_add ca cb) (by norm_num))
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (firstLift_row_slice mF),
    (ae_restrict_iff' measurableSet_ball).mp (firstLift_row_slice mG),
    (ae_restrict_iff' measurableSet_ball).mp test] with y fy gy wy
  intro ψ hd hc
  by_cases hy : y ∈ ball (0 : Phys) s
  · have law := firstLift_cut_partial k φ hφ (fy hy) (gy hy) (wy hy) ψ hd hc
    let e := EuclideanSpace.single k (1:ℝ)
    have lhs (x : PartialWaveSpace d) : fderiv ℝ ψ x e • U (x,y) =
        «ω» y • (fderiv ℝ ψ x e • (φ x • F (x,y))) := smul_comm _ _ _
    have rhs (x : PartialWaveSpace d) : ψ x • W (x,y) =
        «ω» y • (ψ x • (cutDeriv k φ x • F (x,y) + φ x • G (x,y))) := by
      dsimp only [W,firstLiftCutRow]
      rw [← smul_add,smul_comm (ψ x)]
    change (∫ x, fderiv ℝ ψ x e • U (x,y)) = -∫ x, ψ x • W (x,y)
    simp only [lhs,rhs,integral_smul]
    exact (congrArg («ω» y • ·) law).trans (smul_neg _ _)
  · have zero : «ω» y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hω h))
    simp only [U,W,firstLiftCutRow,zero,zero_smul,smul_zero,add_zero,integral_zero,neg_zero]

end ThermalCrystals.Ground

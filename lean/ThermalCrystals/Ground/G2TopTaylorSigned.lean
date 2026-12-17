import ThermalCrystals.Ground.G2TopTaylorFactor
import ThermalCrystals.Ground.G2TopReceiverAngular
import ThermalCrystals.Ground.G2TopSourceChart

/-! # Signed convolution over Taylor words, input harmonics and receiver slots -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private G2Top.sum_receiver_jet G2Top.scale_receiver_jet
  from ThermalCrystals.Ground.G2TopReceiverAngular

/-- Retain both the Cartesian word and the input harmonic until after
multiplication. The ordered product carries four slots per pair. -/
abbrev G2TaylorIndex {k : ℕ} (e : Fin k) := (Fin (k-e.val) → Fin 3) × Fin (2*e.val+1)

private def taylorCoupling {k : ℕ} (e : Fin k) (a : Fin (2*k+1)) (p : G2TaylorIndex e) : ℝ :=
  ∫ θ : sphere (0 : Phys) 1,
    Yk ⟨k,a⟩ θ * peval (monoPoly p.1) θ * Yk ⟨e.val,p.2⟩ θ ∂sphMeasure

/-- The same finite family works for all receiver words at the chosen
observation radius. Both the Green and operator budgets precede the cell. -/
theorem g2_top_taylor_signed {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (p_R : (_ : M.Site) × (Fin 3 → ℤ)) {r₀ s₀ : ℝ}
    (data : TwoHoleCentreData M c p_R r₀ s₀) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    let R := crystalNucleus M p_R
    let Z := centreCharge M c
    let ζ : ℝ := M.charge p_R.1
    ∃ L : ℝ, 0 < L ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ (s o : ℝ), 0 < s → s ≤ s₀ → s ≤ L → 0 < o →
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
    ∃ L₀ : ℕ, ∃ B : (k : ℕ) → Fin k → ℝ, (∀ k e, 0 ≤ B k e) ∧
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (k : ℕ), k ≤ m → ∀ (a : Fin (2*k+1)) (e : Fin k),
      let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
      let Y := ball (0 : Phys) s
      let ν := (volume : Measure Phys).restrict Y
      let Row := List (Fin 3) → Phys → K
      let J₁ := E.twoHolePhysicalSmoothMask c R (2*δ)
      let W := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .field
      ∃ P : (Fin (2*e.val+1) → Row) → Row,
        (∀ J : Fin (2*e.val+1) → Row, (∀ β, IsHilbertSobolevJetOn Y 2 (J β)) →
          IsHilbertSobolevJetOn Y 2 (P J)) ∧
        (∀ J : Fin (2*e.val+1) → Row, ∀ y ∈ Y, ∀ t : ℝ,
          (∀ β, J β [] y = J₁ (W (Real.exp (twoHoleKappa Z e.val*t + ζ*‖y‖) •
            E.twoHoleHarmonicCoeff hN c R e.val β t y))) →
          P J [] y = ∑ ι : Fin (k-e.val) → Fin 3,
            E.g2TopLowerSlot hN g η c R Z ζ (o+ρ) δ k a e.val ι t y) ∧
        ∀ v : List (Fin 3), v.length ≤ 2 →
          ∃ A : G2TaylorIndex e × Fin 4 → Phys → K →L[ℝ] K,
            (∀ q, AEStronglyMeasurable (A q) ν ∧ ∀ᵐ y ∂ν, ‖A q y‖ ≤ B k e) ∧
            ∀ J, ∀ y ∈ Y, P J v y = ∑ q, A q y (J q.1.2 (g2LowerInputs v q.2) y) := by
  classical
  intro R Z ζ
  have hr := data.r₀_pos
  have hRc : R ≠ c := data.ne_centre
  have hd : 0 < 4*r₀ := by positivity
  obtain ⟨L₁,hL₁,Lg,geo⟩ := twoHole_lift_geometry Λ hRc hd (show 0 < δ/2 by positivity)
  obtain ⟨Lq,C,hC,pair⟩ := g2_top_taylor_tensor Λ (sub_ne_zero.mpr hRc) m
  obtain ⟨ρ₁,hρ₁,orig⟩ := g2_top_lower_receiver M c p_R data m hδ
  let N := ‖toCoordCLM Λ‖
  have hN₀ : 0 ≤ N := norm_nonneg _
  let L := min L₁ (min (4*r₀) (min (δ/(N+1)) (‖R-c‖/2)))
  have hdist := norm_pos_iff.mpr (sub_ne_zero.mpr hRc)
  have hL : 0 < L := lt_min hL₁ (lt_min hd (lt_min (by positivity) (by positivity)))
  have hLD : L ≤ 4*r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hLK : L * (N+1) ≤ δ := (le_div_iff₀ (by positivity : 0 < N+1)).mp
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hLR : L ≤ ‖R-c‖/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨L,hL,min ρ₁ (L/2),lt_min hρ₁ (half_pos hL),?_⟩
  intro s o hs hs₀ hsL ho η ρ hη hρ
  obtain ⟨Lo,D,hD,paid⟩ := orig s o hs hs₀ ho η hη (le_min_iff.mp hρ).1
  have hρL := (le_min_iff.mp hρ).2
  let charge := fun (k : ℕ) (e : Fin k) (p : Fin (2*k+1) × G2TaylorIndex e) =>
    |taylorCoupling e p.1 p.2| * (D (k-e.val) p.2.1 + C / (k-e.val).factorial)
  have nn (k : ℕ) (e : Fin k) (p : Fin (2*k+1) × G2TaylorIndex e) : 0 ≤ charge k e p :=
    mul_nonneg (abs_nonneg _) (add_nonneg (hD _ _) (div_nonneg hC (Nat.cast_nonneg _)))
  refine ⟨max Lo (max Lg Lq),fun k e => ∑ p, charge k e p,
    fun k e => Finset.sum_nonneg (fun p _ => nn k e p),?_⟩
  intro l hl hl₀ E hN g k hk a e K Y ν Row J₁ W
  obtain ⟨hlo,hlg,hlq⟩ := (show Lo ≤ l ∧ Lg ≤ l ∧ Lq ≤ l by
    simpa only [max_le_iff] using hl₀)
  obtain ⟨_,hgeo,_,haxis,_⟩ := geo l hl hlg L (min_le_left _ _)
  have ht := half_pos hL
  have fit : ‖toCoordCLM Λ‖ * (L/2 + ρ) < 2 * (δ/2) := by
    have hle := mul_le_mul_of_nonneg_left (show L/2 + ρ ≤ L by linarith only [hρL]) hN₀
    change N * (L/2 + ρ) < 2 * (δ/2)
    exact hle.trans_lt (by linarith only [hLK,hL])
  have clear : L/2 + ρ ≤ 4*r₀ := by linarith only [hρL,hLD]
  have inj : max (L/2) ρ < greenInjectivityRadius (Λ.supercell l hl) := by
    obtain ⟨x,hx⟩ := exists_norm_eq Phys ht.le
    have hx0 := norm_pos_iff.mp (show 0 < ‖x‖ by rw [hx]; exact ht)
    have hmem := (hgeo x 0 hx0 (by rw [hx]; linarith only [hL]) (by simpa using hL)).2.1
    rw [max_eq_left hρL,← hx]
    exact mem_ball_zero_iff.mp hmem
  have hy (y : Phys) (h : y ∈ Y) : R-c+y ∈ greenOffPole (Λ.supercell l hl) := by
    change cellPoint (Λ.supercell l hl) (R-c+y) ≠ 0
    simpa only [sub_zero] using haxis y ((mem_ball_zero_iff.mp h).trans_le hsL)
  let n := k-e.val
  have hn : 0 < n := Nat.sub_pos_of_lt e.isLt
  have hnm : n ≤ m := (Nat.sub_le k e.val).trans hk
  let O := fun (ι : Fin n → Fin 3) y =>
    (E.g2TopFactor η c R Z ζ (o+ρ) δ (g1CartesianCoeff
      (fun x => E.firstTagSymbol hN g c R (δ/2) x y) n ι)).restrictScalars ℝ
  have factors (ι : Fin n → Fin 3) :
      ∃ Q : Row → Row,
        (∀ J, IsHilbertSobolevJetOn Y 2 J → IsHilbertSobolevJetOn Y 2 (Q J)) ∧
        (∀ J, ∀ y ∈ Y, Q J [] y = O ι y (J [] y)) ∧
        ∀ v : List (Fin 3), v.length ≤ 2 →
          ∃ A : Fin 4 → Phys → K →L[ℝ] K,
            (∀ q, AEStronglyMeasurable (A q) ν ∧
              ∀ᵐ y ∂ν, ‖A q y‖ ≤ D n ι + C / n.factorial) ∧
            ∀ J, ∀ y ∈ Y, Q J v y = ∑ q, A q y (J (g2LowerInputs v q) y) := by
    obtain ⟨sm,cap,diff,zero,_⟩ := pair l hl hlq E.cell.green_eq g n hn hnm ι
    have sub : Y ⊆ ball (0 : Phys) (‖R-c‖/2) := ball_subset_ball (hsL.trans hLR)
    have hc : 0 ≤ C / n.factorial := div_nonneg hC (Nat.cast_nonneg _)
    exact E.g2_top_taylor_factor hN g η hη c R Z ζ (o+ρ) ht fit data.sep_c clear inj
      hy hn ι hc (hD n ι) (fun w hw => (sm w hw).mono sub)
      (fun w hw y h => cap w hw y (sub h))
      (fun w hw y h => diff w hw y (sub h)) (fun y h => zero y (sub h))
      (paid l hl hlo E hN g n hn hnm ι)
  choose Q hQ base terms using factors
  let P := fun (J : Fin (2*e.val+1) → Row) w y => ∑ p : G2TaylorIndex e,
    (-taylorCoupling e a p) • Q p.1 (J p.2) w y
  refine ⟨P,?_,?_,?_⟩
  · intro J hJ
    exact G2Top.sum_receiver_jet
      (f := fun (p : G2TaylorIndex e) w y => (-taylorCoupling e a p) • Q p.1 (J p.2) w y)
      (fun p => G2Top.scale_receiver_jet (hQ p.1 _ (hJ p.2)) _)
  · intro J y h t he
    unfold P
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [GroundCell.g2TopLowerSlot,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [base ι (J β) y h,he β,neg_smul] <;> rfl
  · intro v hv
    choose T hT read using fun ι => terms ι v hv
    let A := fun (q : G2TaylorIndex e × Fin 4) y =>
      (-taylorCoupling e a q.1) • T q.1.1 q.2 y
    refine ⟨A,?_,?_⟩
    · intro q
      refine ⟨(hT q.1.1 q.2).1.fun_const_smul (-taylorCoupling e a q.1),?_⟩
      filter_upwards [(hT q.1.1 q.2).2] with y h
      have op := ContinuousLinearMap.opNorm_smul_le (-taylorCoupling e a q.1) (T q.1.1 q.2 y)
      rw [norm_neg,Real.norm_eq_abs] at op
      have s1 : |taylorCoupling e a q.1| * ‖T q.1.1 q.2 y‖ ≤ charge k e (a,q.1) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
      have s2 : charge k e (a,q.1) ≤ ∑ p, charge k e p :=
        Finset.single_le_sum (f := charge k e) (fun p _ => nn k e p) (Finset.mem_univ (a,q.1))
      exact (op.trans s1).trans s2
    · intro J y h
      conv_rhs => rw [Fintype.sum_prod_type]
      unfold P
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [read p.1 (J p.2) y h,Finset.smul_sum] <;> rfl

end ThermalCrystals.Ground

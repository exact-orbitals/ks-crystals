import ThermalCrystals.PeriodicGreenSymbol
import ThermalCrystals.RadialMeanPoisson
import ThermalCrystals.Uniqueness.Fourier
import ThermalCrystals.CutoffEstimates
import Common.Analysis.TestFnOps

/-!
# Local representatives of the periodic Coulomb Green function

All radii and Laplacians below are in physical Euclidean coordinates.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Laplacian ENNReal

noncomputable section

namespace ThermalCrystals

private def greenToCoord (Λ : Lattice) : Phys →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.mulVecLin Λ.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap

private def greenFromCoord (Λ : Lattice) : (Fin 3 → ℝ) →L[ℝ] Phys :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (Matrix.mulVecLin Λ.A).toContinuousLinearMap

private theorem greenToCoord_apply (Λ : Lattice) (x : Phys) : greenToCoord Λ x = toCoord Λ x := rfl

private theorem greenFromCoord_apply (Λ : Lattice) (x : Fin 3 → ℝ) :
    greenFromCoord Λ x = fromCoord Λ x := rfl

/-- The lattice projection to the reduced torus, viewed in physical coordinates. -/
def greenProjection (Λ : Lattice) : Phys → Cell := Λ.lift id

private theorem greenProjection_openQuotient (Λ : Lattice) :
    IsOpenQuotientMap (greenProjection Λ) := by
  let e : Phys ≃ₜ (Fin 3 → ℝ) :=
    ⟨⟨toCoord Λ, fromCoord Λ, fromCoord_toCoord Λ, toCoord_fromCoord Λ⟩,
      (greenToCoord Λ).continuous, (greenFromCoord Λ).continuous⟩
  have h : IsOpenQuotientMap toCell :=
    IsOpenQuotientMap.piMap (fun _ : Fin 3 =>
      (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle))))
  exact h.comp e.isOpenQuotientMap

private theorem greenProjection_zero (Λ : Lattice) : greenProjection Λ 0 = 0 := by
  change toCell (greenToCoord Λ 0) = 0
  rw [map_zero]
  rfl

private theorem greenProjection_add (Λ : Lattice) (x y : Phys) :
    greenProjection Λ (x + y) = greenProjection Λ x + greenProjection Λ y := by
  change toCell (greenToCoord Λ (x + y)) = toCell (greenToCoord Λ x) + toCell (greenToCoord Λ y)
  rw [map_add]
  rfl

private theorem greenProjection_sub (Λ : Lattice) (x y : Phys) :
    greenProjection Λ (x - y) = greenProjection Λ x - greenProjection Λ y := by
  change toCell (greenToCoord Λ (x - y)) = toCell (greenToCoord Λ x) - toCell (greenToCoord Λ y)
  rw [map_sub]
  rfl

/-- The physical positions which represent the deleted pole of the reduced torus. -/
def greenOffPole (Λ : Lattice) : Set Phys := {x | greenProjection Λ x ≠ 0}

private theorem isOpen_greenOffPole (Λ : Lattice) : IsOpen (greenOffPole Λ) :=
  isClosed_singleton.isOpen_compl.preimage (greenProjection_openQuotient Λ).continuous

/-- The lattice vector with integer coefficients `n` in the columns of the primitive matrix. -/
def greenLatticeVector (Λ : Lattice) (n : Fin 3 → ℤ) : Phys :=
  fromCoord Λ (fun i => (n i : ℝ))

private theorem greenLatticeVector_zero (Λ : Lattice) : greenLatticeVector Λ 0 = 0 := by
  change greenFromCoord Λ (fun i : Fin 3 => ((0 : Fin 3 → ℤ) i : ℝ)) = 0
  rw [show (fun i : Fin 3 => ((0 : Fin 3 → ℤ) i : ℝ)) = 0 from funext fun _ => Int.cast_zero,
    map_zero]

private theorem greenLatticeVector_injective (Λ : Lattice) :
    Function.Injective (greenLatticeVector Λ) := by
  intro n m h
  have hc := congrArg (toCoord Λ) h
  simp only [greenLatticeVector, toCoord_fromCoord] at hc
  funext i
  exact_mod_cast congrFun hc i

private theorem greenProjection_eq_zero_iff (Λ : Lattice) (x : Phys) :
    greenProjection Λ x = 0 ↔ ∃ n, greenLatticeVector Λ n = x := by
  constructor
  · intro hx
    have hz (i : Fin 3) : ((toCoord Λ x i : ℝ) : UnitAddCircle) = 0 := congrFun hx i
    choose n hn using fun i => (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hz i)
    refine ⟨n, ?_⟩
    have he : (fun i => (n i : ℝ)) = toCoord Λ x := by
      funext i
      simpa using hn i
    rw [greenLatticeVector, he, fromCoord_toCoord]
  · rintro ⟨n, rfl⟩
    ext i
    change ((toCoord Λ (fromCoord Λ fun j => (n j : ℝ)) i : ℝ) : UnitAddCircle) = 0
    rw [toCoord_fromCoord]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n i, by simp⟩

/-- The injectivity radius is half the shortest nonzero physical lattice-vector length. -/
def greenInjectivityRadius (Λ : Lattice) : ℝ :=
  (sInf {r : ℝ | ∃ n : Fin 3 → ℤ, n ≠ 0 ∧ ‖greenLatticeVector Λ n‖ = r}) / 2

private theorem finite_short_greenVectors (Λ : Lattice) (M : ℝ) :
    {n : Fin 3 → ℤ | ‖greenLatticeVector Λ n‖ ≤ M}.Finite := by
  let B := ⌈‖greenToCoord Λ‖ * M⌉
  refine (Set.Finite.pi (fun _ : Fin 3 => Set.finite_Icc (-B) B)).subset ?_
  intro n hn
  simp only [mem_univ_pi, mem_Icc]
  intro i
  have hcoord : (greenToCoord Λ (greenLatticeVector Λ n)) i = (n i : ℝ) := by
    rw [greenToCoord_apply, greenLatticeVector, toCoord_fromCoord]
  have h1 := norm_le_pi_norm (greenToCoord Λ (greenLatticeVector Λ n)) i
  have h2 := (greenToCoord Λ).le_opNorm (greenLatticeVector Λ n)
  have hbound : |(n i : ℝ)| ≤ (B : ℝ) := calc
    _ = ‖(greenToCoord Λ (greenLatticeVector Λ n)) i‖ := by rw [hcoord, Real.norm_eq_abs]
    _ ≤ ‖greenToCoord Λ (greenLatticeVector Λ n)‖ := h1
    _ ≤ ‖greenToCoord Λ‖ * ‖greenLatticeVector Λ n‖ := h2
    _ ≤ ‖greenToCoord Λ‖ * M := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ ≤ (B : ℝ) := Int.le_ceil _
  obtain ⟨hl, hu⟩ := abs_le.mp hbound
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

/-- The radius is attained by a nonzero lattice vector and is strictly positive. -/
theorem greenInjectivityRadius_spec (Λ : Lattice) :
    0 < greenInjectivityRadius Λ ∧
      (∃ n : Fin 3 → ℤ, n ≠ 0 ∧ ‖greenLatticeVector Λ n‖ = 2 * greenInjectivityRadius Λ) ∧
      ∀ n : Fin 3 → ℤ, n ≠ 0 → 2 * greenInjectivityRadius Λ ≤ ‖greenLatticeVector Λ n‖ := by
  let n₀ : Fin 3 → ℤ := fun _ => 1
  have hn₀ : n₀ ≠ 0 := fun h => by simpa [n₀] using congrFun h (0 : Fin 3)
  let M := ‖greenLatticeVector Λ n₀‖
  let S := {n : Fin 3 → ℤ | n ≠ 0 ∧ ‖greenLatticeVector Λ n‖ ≤ M}
  have hfin : S.Finite := (finite_short_greenVectors Λ M).subset fun _ hn => hn.2
  have hne : S.Nonempty := ⟨n₀, hn₀, le_rfl⟩
  obtain ⟨n, hn, hmin⟩ := S.exists_min_image (fun n => ‖greenLatticeVector Λ n‖) hfin hne
  have hle (m : Fin 3 → ℤ) (hm : m ≠ 0) : ‖greenLatticeVector Λ n‖ ≤ ‖greenLatticeVector Λ m‖ := by
    by_cases h : ‖greenLatticeVector Λ m‖ ≤ M
    · exact hmin m ⟨hm, h⟩
    · exact hn.2.trans (le_of_not_ge h)
  have hmin' : IsLeast {r : ℝ | ∃ m : Fin 3 → ℤ, m ≠ 0 ∧ ‖greenLatticeVector Λ m‖ = r}
      ‖greenLatticeVector Λ n‖ := by
    refine ⟨⟨n, hn.1, rfl⟩, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact hle m hm
  have hnorm : 0 < ‖greenLatticeVector Λ n‖ := by
    rw [norm_pos_iff, ← greenLatticeVector_zero Λ]
    exact (greenLatticeVector_injective Λ).ne hn.1
  simp only [greenInjectivityRadius, hmin'.csInf_eq]
  refine ⟨by positivity, ⟨n, hn.1, by ring⟩, fun m hm => ?_⟩
  convert hle m hm using 1
  ring

private theorem green_ball_offPole (Λ : Lattice) {x : Phys}
    (hx : x ∈ ball 0 (greenInjectivityRadius Λ)) (hx0 : x ≠ 0) : x ∈ greenOffPole Λ := by
  intro hp
  obtain ⟨n, rfl⟩ := (greenProjection_eq_zero_iff Λ x).mp hp
  have hn : n ≠ 0 := by rintro rfl; exact hx0 (greenLatticeVector_zero Λ)
  have hb := (greenInjectivityRadius_spec Λ).2.2 n hn
  have hpos := (greenInjectivityRadius_spec Λ).1
  rw [mem_ball, dist_zero_right] at hx
  linarith

private theorem periodicGreen_ae_unique {Λ : Lattice} {G H : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) (hH : IsPeriodicGreen Λ H) : G =ᵐ[μcell] H := by
  have hGi : Integrable (fun θ => (G θ : ℂ)) μcell := Integrable.ofReal hG.1
  have hHi : Integrable (fun θ => (H θ : ℂ)) μcell := Integrable.ofReal hH.1
  have hi := hGi.sub hHi
  have hc (n : Fin 3 → ℤ) : coeff (fun θ => (G θ : ℂ) - (H θ : ℂ)) n =
      coeff (fun θ => (G θ : ℂ)) n - coeff (fun θ => (H θ : ℂ)) n := by
    unfold coeff
    simp_rw [mul_sub]
    apply integral_sub
    · exact hGi.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun θ => (norm_mFourier_apply (-n) θ).le)
    · exact hHi.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun θ => (norm_mFourier_apply (-n) θ).le)
  have he := Uniqueness.ae_zero_of_coeff_zero hi (fun n => by
    change coeff (fun θ => (G θ : ℂ) - (H θ : ℂ)) n = 0
    rw [hc, periodicGreen_coeff hG, periodicGreen_coeff hH, sub_self])
  filter_upwards [he] with θ hθ
  exact Complex.ofReal_injective (sub_eq_zero.mp hθ)

/-- A pointwise representative on the punctured torus and its Euclidean expansion around
the pole. The harmonic part extends smoothly through the origin. -/
structure GreenLocalRepresentative (Λ : Lattice) (G : Cell → ℝ) where
  value : Cell → ℝ
  ae_eq : value =ᵐ[μcell] G
  continuous : ContinuousOn value ({0}ᶜ : Set Cell)
  smooth : ContDiffOn ℝ ∞ (Λ.lift value) (greenOffPole Λ)
  harmonicPart : Phys → ℝ
  harmonicSmooth : ContDiffOn ℝ ∞ harmonicPart (ball 0 (greenInjectivityRadius Λ))
  harmonic : ∀ x ∈ ball 0 (greenInjectivityRadius Λ), Δ harmonicPart x = 0
  expansion : ∀ x ∈ ball 0 (greenInjectivityRadius Λ), x ≠ 0 →
    Λ.lift value x = ‖x‖⁻¹ + harmonicPart x + (2 * Real.pi / (3 * Λ.vol)) * ‖x‖ ^ 2

private theorem greenValue_eqOn {f g : Cell → ℝ} (h : f =ᵐ[μcell] g)
    (hf : ContinuousOn f ({0}ᶜ : Set Cell)) (hg : ContinuousOn g ({0}ᶜ : Set Cell)) :
    EqOn f g ({0}ᶜ : Set Cell) := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  exact μcell.eqOn_open_of_ae_eq (ae_restrict_of_ae h) isClosed_singleton.isOpen_compl hf hg

/-- Representatives with the same weak Green equation agree pointwise off the pole. -/
theorem GreenLocalRepresentative.unique {Λ : Lattice} {G H : Cell → ℝ}
    (g : GreenLocalRepresentative Λ G) (h : GreenLocalRepresentative Λ H)
    (hG : IsPeriodicGreen Λ G) (hH : IsPeriodicGreen Λ H) :
    EqOn g.value h.value ({0}ᶜ : Set Cell) :=
  greenValue_eqOn (g.ae_eq.trans ((periodicGreen_ae_unique hG hH).trans h.ae_eq.symm))
    g.continuous h.continuous

private theorem greenProjection_supercell (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L) (x : Phys) :
    greenProjection (Λ.supercell L hL) x = greenProjection Λ ((L : ℝ)⁻¹ • x) := by
  have hx := toCoord_supercell_fromCoord Λ L hL (toCoord (Λ.supercell L hL) x)
  rw [fromCoord_toCoord] at hx
  change toCell (toCoord (Λ.supercell L hL) x) = toCell (greenToCoord Λ ((L : ℝ)⁻¹ • x))
  rw [map_smul, greenToCoord_apply, hx, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (by omega)

private theorem GreenLocalRepresentative.pointwise_scale {Λ : Lattice} {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) (g : GreenLocalRepresentative Λ G)
    (L : ℕ) (hL : 1 ≤ L) {H : Cell → ℝ} (hH : IsPeriodicGreen (Λ.supercell L hL) H)
    (h : GreenLocalRepresentative (Λ.supercell L hL) H) {x : Phys}
    (hx : x ∈ greenOffPole (Λ.supercell L hL)) :
    (Λ.supercell L hL).lift h.value x =
      (L : ℝ)⁻¹ * Λ.lift g.value ((L : ℝ)⁻¹ • x) := by
  have hscale := periodicGreen_scale hG L hL
  have ha : h.value =ᵐ[μcell] fun θ => (L : ℝ)⁻¹ * g.value θ := by
    refine h.ae_eq.trans ((periodicGreen_ae_unique hH hscale).trans ?_)
    exact EventuallyEq.rfl.mul g.ae_eq.symm
  have he := greenValue_eqOn ha h.continuous (continuousOn_const.mul g.continuous)
  change h.value (greenProjection (Λ.supercell L hL) x) = _
  rw [he hx, greenProjection_supercell]
  rfl

/-- Primitive off-pole lower bound and local uniform Coulomb remainder. -/
theorem GreenLocalRepresentative.base_bounds {Λ : Lattice} {G : Cell → ℝ}
    (g : GreenLocalRepresentative Λ G) {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < greenInjectivityRadius Λ) :
    ∃ C ≥ (0 : ℝ),
      (∀ θ : Cell, θ ≠ 0 → -C ≤ g.value θ) ∧
      ∀ x : Phys, 0 < ‖x‖ → ‖x‖ ≤ δ → |Λ.lift g.value x - ‖x‖⁻¹| ≤ C := by
  let b (x : Phys) := g.harmonicPart x + (2 * Real.pi / (3 * Λ.vol)) * ‖x‖ ^ 2
  have hb : ContinuousOn b (closedBall 0 δ) := by
    apply ContinuousOn.add (g.harmonicSmooth.continuousOn.mono (closedBall_subset_ball hsmall))
    exact (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Phys) δ).exists_bound_of_continuousOn hb
  let U := greenProjection Λ '' ball 0 δ
  have hU : IsOpen U := (greenProjection_openQuotient Λ).isOpenMap _ isOpen_ball
  have hU0 : (0 : Cell) ∈ U := ⟨0, mem_ball_self hδ, greenProjection_zero Λ⟩
  obtain ⟨B, hB⟩ := hU.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (g.continuous.mono (fun θ hθ hz => hθ (hz ▸ hU0) : Uᶜ ⊆ ({0}ᶜ : Set Cell)))
  refine ⟨max 0 (max M B), le_max_left _ _, ?_, ?_⟩
  · intro θ hθ
    by_cases hθU : θ ∈ U
    · obtain ⟨x, hx, rfl⟩ := hθU
      have hx0 : x ≠ 0 := by rintro rfl; exact hθ (greenProjection_zero Λ)
      have hval := g.expansion x (ball_subset_ball hsmall.le hx) hx0
      have hbM : |b x| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM x (ball_subset_closedBall hx)
      have hMb := (abs_le.mp hbM).1
      change -max 0 (max M B) ≤ Λ.lift g.value x
      calc
        -max 0 (max M B) ≤ -M := neg_le_neg ((le_max_left M B).trans (le_max_right 0 _))
        _ ≤ b x := hMb
        _ ≤ Λ.lift g.value x := by
          rw [hval]
          dsimp [b]
          have hn : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
          linarith
    · have hθB : |g.value θ| ≤ B := by simpa only [Real.norm_eq_abs] using hB θ hθU
      exact (neg_le_neg ((le_max_right M B).trans (le_max_right 0 _))).trans (abs_le.mp hθB).1
  · intro x hx hxδ
    have hxclosed : x ∈ closedBall (0 : Phys) δ := by simpa [mem_closedBall, dist_zero_right] using hxδ
    have he := g.expansion x (closedBall_subset_ball hsmall hxclosed) (norm_pos_iff.mp hx)
    have he' : Λ.lift g.value x - ‖x‖⁻¹ = b x := by rw [he]; dsimp [b]; ring
    rw [he', ← Real.norm_eq_abs]
    exact (hM x hxclosed).trans ((le_max_left M B).trans (le_max_right 0 _))

/-- Continuity off the pole upgrades the scaling identity to pointwise equality.
For every fixed smear radius below one quarter of the primitive injectivity radius, the
same finite constant bounds the negative part and the Coulomb-subtracted remainder by `C/L`. -/
theorem GreenLocalRepresentative.lower_scaled {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (g : GreenLocalRepresentative Λ G) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ < greenInjectivityRadius Λ / 4) :
    ∃ C ≥ (0 : ℝ), ∀ (L : ℕ) (hL : 1 ≤ L) {H : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell L hL) H → ∀ h : GreenLocalRepresentative (Λ.supercell L hL) H,
      (∀ x ∈ greenOffPole (Λ.supercell L hL),
        (Λ.supercell L hL).lift h.value x = (L : ℝ)⁻¹ * Λ.lift g.value ((L : ℝ)⁻¹ • x) ∧
        -(C / (L : ℝ)) ≤ (Λ.supercell L hL).lift h.value x) ∧
      ∀ x : Phys, 0 < ‖x‖ → ‖x‖ ≤ δ →
        |(Λ.supercell L hL).lift h.value x - ‖x‖⁻¹| ≤ C / (L : ℝ) := by
  have hδR : δ < greenInjectivityRadius Λ := by
    linarith [(greenInjectivityRadius_spec Λ).1]
  obtain ⟨C, hC, hlow, hreg⟩ := g.base_bounds hδ hδR
  refine ⟨C, hC, ?_⟩
  intro L hL H hH h
  have hL1 : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : 0 < (L : ℝ) := by linarith
  have hinv : 0 < (L : ℝ)⁻¹ := inv_pos.mpr hLpos
  constructor
  · intro x hx
    have hs := GreenLocalRepresentative.pointwise_scale hG g L hL hH h hx
    refine ⟨hs, ?_⟩
    have hx' : greenProjection Λ ((L : ℝ)⁻¹ • x) ≠ 0 := by
      rwa [← greenProjection_supercell Λ L hL x]
    rw [hs, div_eq_inv_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hlow _ hx') hinv.le
  · intro x hx hxδ
    let y : Phys := (L : ℝ)⁻¹ • x
    have hy : ‖y‖ = (L : ℝ)⁻¹ * ‖x‖ := by simp [y, norm_smul, Real.norm_of_nonneg hinv.le]
    have hyp : 0 < ‖y‖ := by rw [hy]; positivity
    have hyδ : ‖y‖ ≤ δ := by
      rw [hy, ← div_eq_inv_mul]
      exact (div_le_self hx.le hL1).trans hxδ
    have hoff : x ∈ greenOffPole (Λ.supercell L hL) := by
      change greenProjection (Λ.supercell L hL) x ≠ 0
      rw [greenProjection_supercell]
      exact green_ball_offPole Λ (by simpa [mem_ball, dist_zero_right] using hyδ.trans_lt hδR)
        (norm_pos_iff.mp hyp)
    have hs := GreenLocalRepresentative.pointwise_scale hG g L hL hH h hoff
    have hsing : (L : ℝ)⁻¹ * ‖y‖⁻¹ = ‖x‖⁻¹ := by rw [hy]; field_simp [hLpos.ne', hx.ne']
    rw [hs, ← hsing, ← mul_sub, abs_mul, abs_of_pos hinv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hreg y hyp hyδ) hinv.le

private def greenClosedChart (Λ : Lattice) (a : Fin 3 → ℝ) : Set Phys :=
  fromCoord Λ '' {z | ∀ i, z i ∈ Ioc (a i) (a i + 1)}

private def greenOpenChart (Λ : Lattice) (a : Fin 3 → ℝ) : Set Phys :=
  {x | ∀ i, toCoord Λ x i ∈ Ioo (a i) (a i + 1)}

private theorem greenOpenChart_open (Λ : Lattice) (a : Fin 3 → ℝ) :
    IsOpen (greenOpenChart Λ a) := by
  change IsOpen (greenToCoord Λ ⁻¹' {z | ∀ i, z i ∈ Ioo (a i) (a i + 1)})
  have h : IsOpen (Set.univ.pi (fun i : Fin 3 => Ioo (a i) (a i + 1))) :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hset : (Set.univ.pi (fun i : Fin 3 => Ioo (a i) (a i + 1))) =
      {z | ∀ i, z i ∈ Ioo (a i) (a i + 1)} := by ext z; simp
  rw [← hset]
  exact h.preimage (greenToCoord Λ).continuous

private theorem greenOpenChart_subset (Λ : Lattice) (a : Fin 3 → ℝ) :
    greenOpenChart Λ a ⊆ greenClosedChart Λ a := by
  intro x hx
  exact ⟨toCoord Λ x, fun i => Ioo_subset_Ioc_self (hx i), fromCoord_toCoord Λ x⟩

private def greenChartLift (Λ : Lattice) (a : Fin 3 → ℝ) (θ : Cell) : Phys :=
  fromCoord Λ ((UnitAddTorus.measurableEquivPiIoc a) θ).1

private theorem greenProjection_chartLift (Λ : Lattice) (a : Fin 3 → ℝ) (θ : Cell) :
    greenProjection Λ (greenChartLift Λ a θ) = θ := by
  change toCell (toCoord Λ (fromCoord Λ ((UnitAddTorus.measurableEquivPiIoc a) θ).1)) = θ
  rw [toCoord_fromCoord]
  exact (UnitAddTorus.measurableEquivPiIoc a).symm_apply_apply θ

private theorem greenChartLift_projection (Λ : Lattice) (a : Fin 3 → ℝ) {x : Phys}
    (hx : x ∈ greenClosedChart Λ a) : greenChartLift Λ a (greenProjection Λ x) = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  let e := UnitAddTorus.measurableEquivPiIoc a
  change fromCoord Λ (e (toCell (toCoord Λ (fromCoord Λ z)))).1 = fromCoord Λ z
  rw [toCoord_fromCoord]
  change fromCoord Λ (e (e.symm ⟨z, hz⟩)).1 = fromCoord Λ z
  rw [e.apply_symm_apply]

private theorem greenChartLift_map (Λ : Lattice) (a : Fin 3 → ℝ) :
    Measure.map (greenChartLift Λ a) μcell =
      ENNReal.ofReal Λ.vol⁻¹ • (volume : Measure Phys).restrict (greenClosedChart Λ a) := by
  let T := {z : Fin 3 → ℝ | ∀ i, z i ∈ Ioc (a i) (a i + 1)}
  let e := UnitAddTorus.measurableEquivPiIoc a
  have hT : MeasurableSet T := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hμ : Measure.map e μcell = Measure.comap Subtype.val (volume : Measure (Fin 3 → ℝ)) :=
    (UnitAddTorus.measurePreserving_equivPiIoc a).map_eq
  have hchange : (volume : Measure Phys).restrict (greenClosedChart Λ a) =
      ENNReal.ofReal Λ.vol • Measure.map (fromCoord Λ)
        ((volume : Measure (Fin 3 → ℝ)).restrict T) := by
    let e₀ := coordMeasurableEquiv Λ
    have hvol : ENNReal.ofReal Λ.vol • Measure.map e₀ (volume : Measure (Fin 3 → ℝ)) = volume := by
      change ENNReal.ofReal Λ.vol • Measure.map (fromCoord Λ) volume = volume
      rw [map_fromCoord_volume, show |Λ.A.det| = Λ.vol from rfl,
        smul_smul, ← ENNReal.ofReal_mul (vol_pos Λ).le,
        mul_inv_cancel₀ (vol_pos Λ).ne', ENNReal.ofReal_one, one_smul]
    change volume.restrict (e₀ '' T) = ENNReal.ofReal Λ.vol • Measure.map e₀ (volume.restrict T)
    nth_rw 1 [← hvol]
    rw [Measure.restrict_smul, e₀.restrict_map, preimage_image_eq _ e₀.injective]
  have hcomp : greenChartLift Λ a = fromCoord Λ ∘ Subtype.val ∘ e := rfl
  rw [hcomp, ← Measure.map_map (continuous_fromCoord Λ).measurable
    (measurable_subtype_coe.comp e.measurable), ← Measure.map_map measurable_subtype_coe e.measurable,
    hμ]
  change Measure.map (fromCoord Λ)
    (Measure.map (Subtype.val : T → (Fin 3 → ℝ))
      (Measure.comap Subtype.val (volume : Measure (Fin 3 → ℝ)))) = _
  rw [map_comap_subtype_coe hT, hchange, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (vol_pos Λ).le), inv_mul_cancel₀ (vol_pos Λ).ne',
    ENNReal.ofReal_one, one_smul]

private theorem greenProjection_chart_map (Λ : Lattice) (a : Fin 3 → ℝ) :
    Measure.map (greenProjection Λ) ((volume : Measure Phys).restrict (greenClosedChart Λ a)) =
      ENNReal.ofReal Λ.vol • μcell := by
  have hres : (volume : Measure Phys).restrict (greenClosedChart Λ a) =
      ENNReal.ofReal Λ.vol • Measure.map (greenChartLift Λ a) μcell := by
    rw [greenChartLift_map, smul_smul, ← ENNReal.ofReal_mul (vol_pos Λ).le,
      mul_inv_cancel₀ (vol_pos Λ).ne', ENNReal.ofReal_one, one_smul]
  have hp : Measurable (greenProjection Λ) := (greenProjection_openQuotient Λ).continuous.measurable
  have hq : Measurable (greenChartLift Λ a) :=
    (continuous_fromCoord Λ).measurable.comp
      (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc a).measurable)
  rw [hres, Measure.map_smul _ hp.aemeasurable, Measure.map_map hp hq]
  have hid : greenProjection Λ ∘ greenChartLift Λ a = id :=
    funext (greenProjection_chartLift Λ a)
  rw [hid, Measure.map_id]

private theorem green_lift_chart_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Lattice) (a : Fin 3 → ℝ) {f : Cell → E} (hf : Integrable f μcell) :
    (∫ x in greenClosedChart Λ a, Λ.lift f x) = Λ.vol • (∫ θ, f θ ∂μcell) := by
  have hq : Measurable (greenProjection Λ) := (greenProjection_openQuotient Λ).continuous.measurable
  have hi : Integrable f (Measure.map (greenProjection Λ)
      ((volume : Measure Phys).restrict (greenClosedChart Λ a))) := by
    rw [greenProjection_chart_map]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  change (∫ x in greenClosedChart Λ a, f (greenProjection Λ x)) = _
  rw [← integral_map hq.aemeasurable hi.aestronglyMeasurable,
    greenProjection_chart_map, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le]

private theorem green_lift_chart_integrable (Λ : Lattice) (a : Fin 3 → ℝ)
    {G : Cell → ℝ} (h : Integrable G μcell) :
    IntegrableOn (Λ.lift G) (greenClosedChart Λ a) volume := by
  have hq : Measurable (greenProjection Λ) := (greenProjection_openQuotient Λ).continuous.measurable
  have hi : Integrable G (Measure.map (greenProjection Λ)
      ((volume : Measure Phys).restrict (greenClosedChart Λ a))) := by
    rw [greenProjection_chart_map]
    exact h.smul_measure ENNReal.ofReal_ne_top
  exact hi.comp_aemeasurable hq.aemeasurable

private theorem green_periodize_test (Λ : Lattice) (a : Fin 3 → ℝ) {φ : Phys → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ greenOpenChart Λ a) :
    ∃ p : Cell → ℂ, IsSmoothCell p ∧
      (∀ θ, p θ = (φ (greenChartLift Λ a θ) : ℂ)) ∧
      ∀ x ∈ greenClosedChart Λ a, Λ.lift p =ᶠ[𝓝 x] fun y => (φ y : ℂ) := by
  let p : Cell → ℂ := fun θ => (φ (greenChartLift Λ a θ) : ℂ)
  let q := greenProjection Λ
  have hclosed : IsClosed (q '' tsupport φ) :=
    (hc.isCompact.image (greenProjection_openQuotient Λ).continuous).isClosed
  have htrans {x y : Phys} (hy : y ∈ greenOpenChart Λ a) (hxy : q y = q x) :
      Λ.lift p =ᶠ[𝓝 x] fun z => (φ (z + (y - x)) : ℂ) := by
    have hd : q (y - x) = 0 := by
      change greenProjection Λ (y - x) = 0
      rw [greenProjection_sub]
      exact sub_eq_zero.mpr hxy
    have hn : {z | z + (y - x) ∈ greenOpenChart Λ a} ∈ 𝓝 x := by
      apply ((greenOpenChart_open Λ a).preimage (continuous_id.add continuous_const)).mem_nhds
      change x + (y - x) ∈ greenOpenChart Λ a
      rwa [show x + (y - x) = y by abel]
    filter_upwards [hn] with z hz
    have hqz : q (z + (y - x)) = q z := by
      change greenProjection Λ (z + (y - x)) = q z
      rw [greenProjection_add, show greenProjection Λ (y - x) = 0 from hd, add_zero]
    change (φ (greenChartLift Λ a (q z)) : ℂ) = _
    rw [← hqz, greenChartLift_projection Λ a (greenOpenChart_subset Λ a hz)]
  have hz {x : Phys} (hx : q x ∉ q '' tsupport φ) : Λ.lift p =ᶠ[𝓝 x] 0 := by
    have hn : q ⁻¹' (q '' tsupport φ)ᶜ ∈ 𝓝 x :=
      (hclosed.isOpen_compl.preimage (greenProjection_openQuotient Λ).continuous).mem_nhds hx
    filter_upwards [hn] with z hz
    have hzn : greenChartLift Λ a (q z) ∉ tsupport φ := fun hmem =>
      hz ⟨_, hmem, greenProjection_chartLift Λ a (q z)⟩
    change (φ (greenChartLift Λ a (q z)) : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport hzn, Complex.ofReal_zero]
  have hphys : ContDiff ℝ ∞ (Λ.lift p) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : q x ∈ q '' tsupport φ
    · obtain ⟨y, hy, hq⟩ := hx
      have hsmooth : ContDiff ℝ ∞ (fun z : Phys => (φ (z + (y - x)) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hφ.comp (contDiff_id.add contDiff_const))
      exact hsmooth.contDiffAt.congr_of_eventuallyEq (htrans (hs hy) hq)
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (hz hx)
  refine ⟨p, ?_, fun _ => rfl, ?_⟩
  · unfold IsSmoothCell
    convert hphys.comp (greenFromCoord Λ).contDiff using 1
    funext z
    change p (toCell z) = p (toCell (toCoord Λ (fromCoord Λ z)))
    rw [toCoord_fromCoord]
  · intro x hx
    by_cases hxs : x ∈ tsupport φ
    · simpa only [sub_self, add_zero] using htrans (hs hxs) (rfl : q x = q x)
    · have hq : q x ∉ q '' tsupport φ := by
        rintro ⟨y, hy, he⟩
        have h := congrArg (greenChartLift Λ a) he
        rw [greenChartLift_projection Λ a (greenOpenChart_subset Λ a (hs hy)),
          greenChartLift_projection Λ a hx] at h
        exact hxs (h ▸ hy)
      refine (hz hq).trans ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxs] with y hy
      change (0 : ℂ) = (φ y : ℂ)
      rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero]

/-- The landed torus Green equation gives the Euclidean weak equation for a test supported
inside a physical chart. The pole term is evaluated at the unique lift of the cell origin
in the chart's half-open parallelepiped. -/
private theorem green_chart_weak {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (a : Fin 3 → ℝ) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ greenOpenChart Λ a) :
    Integrable (fun x => Λ.lift G x * (-(Δ φ x))) volume ∧
    (∫ x, Λ.lift G x * (-(Δ φ x))) =
      4 * Real.pi * (φ (greenChartLift Λ a 0) - (∫ x, φ x) / Λ.vol) := by
  obtain ⟨p, hps, hp, hnear⟩ := green_periodize_test Λ a hφ hc hs
  obtain ⟨d, hd, htest⟩ := periodicGreen_smooth_test hG p hps
  let P := greenClosedChart Λ a
  have hPm : MeasurableSet P := (coordMeasurableEquiv Λ).measurableEmbedding.measurableSet_image.2
    (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  have hφzero {x : Phys} (hx : x ∉ P) : x ∉ tsupport φ :=
    fun ht => hx (greenOpenChart_subset Λ a (hs ht))
  have hdp (x : Phys) (hx : x ∈ P) : Λ.lift d x = ((-(Δ φ x) : ℝ) : ℂ) := by
    rw [hd, (InnerProductSpace.laplacian_congr_nhds (hnear x hx)).eq_of_nhds]
    have h2 : ContDiffAt ℝ 2 φ x := hφ.contDiffAt.of_le (by simp)
    have hm := h2.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    change Δ (fun y => (φ y : ℂ)) x = (Δ φ x : ℂ) at hm
    rw [hm, Complex.ofReal_neg]
  have hdin : Integrable (fun θ => (G θ : ℂ) * d θ) μcell :=
    hG.1.ofReal.mul_bdd d.continuous.aestronglyMeasurable
      (Eventually.of_forall d.norm_coe_le_norm)
  have hpin : Integrable p μcell :=
    (continuous_of_isSmoothCell hps).integrable_of_hasCompactSupport (.of_compactSpace p)
  have hmean : (((∫ x, φ x) : ℝ) : ℂ) = (Λ.vol : ℂ) * (∫ θ, p θ ∂μcell) := by
    rw [← integral_complex_ofReal, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := P) (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (hφzero hx), Complex.ofReal_zero])]
    calc
      _ = ∫ x in P, Λ.lift p x := setIntegral_congr_fun hPm fun x hx => (hnear x hx).eq_of_nhds.symm
      _ = _ := by
        rw [green_lift_chart_integral Λ a hpin]
        rfl
  have hpair : (((∫ x, Λ.lift G x * (-(Δ φ x))) : ℝ) : ℂ) =
      (Λ.vol : ℂ) * (∫ θ, (G θ : ℂ) * d θ ∂μcell) := by
    rw [← integral_complex_ofReal, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := P) (fun x hx => by
        rw [AdjointCoulomb.laplacian_eq_zero_off_support hφ (hφzero hx), neg_zero, mul_zero,
          Complex.ofReal_zero])]
    calc
      _ = ∫ x in P, Λ.lift (fun θ => (G θ : ℂ) * d θ) x := by
        apply setIntegral_congr_fun hPm
        intro x hx
        change ((Λ.lift G x * (-(Δ φ x)) : ℝ) : ℂ) = ((Λ.lift G x : ℝ) : ℂ) * Λ.lift d x
        rw [Complex.ofReal_mul, hdp x hx]
      _ = _ := by
        rw [green_lift_chart_integral Λ a hdin]
        rfl
  have hval := congrArg Complex.re (hpair.trans (congrArg ((Λ.vol : ℂ) * ·) htest))
  have hmean' := congrArg Complex.re hmean
  have hvol : Λ.vol ≠ 0 := (vol_pos Λ).ne'
  refine ⟨?_, ?_⟩
  · apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := P)
    · have hφb := (AdjointCoulomb.laplacian_test hφ hc).2.isCompact_range
        (AdjointCoulomb.laplacian_test hφ hc).1.continuous
      obtain ⟨B, hB⟩ := hφb.isBounded.exists_norm_le
      refine (green_lift_chart_integrable Λ a hG.1).mul_bdd (c := B)
        ((AdjointCoulomb.laplacian_test hφ hc).1.continuous.neg.aestronglyMeasurable) ?_
      exact Eventually.of_forall fun x => by rw [norm_neg]; exact hB _ ⟨x, rfl⟩
    · intro x hx
      rw [AdjointCoulomb.laplacian_eq_zero_off_support hφ (hφzero hx), neg_zero, mul_zero]
  · simp only [hp 0, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re] at hval hmean'
    have hμ : (∫ x, φ x) / Λ.vol = (∫ θ, p θ ∂μcell).re := (div_eq_iff hvol).mpr (by
      rw [mul_comm]
      exact hmean')
    rw [hval, hμ]
    field_simp

/-- The Euclidean classical inputs used by local Green regularity. These statements concern
arbitrary physical open sets and test functions. -/
structure GreenEuclideanRegularity : Prop where
  /-- Weyl's lemma in dimension three for a weakly harmonic locally integrable function.
  A classical input. -/
  weyl : ∀ (U : Set Phys), IsOpen U → ∀ f : Phys → ℝ, LocallyIntegrableOn f U volume →
    (∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x => f x * (-(Δ φ x))) volume ∧ (∫ x, f x * (-(Δ φ x))) = 0) →
    ∃ h : Phys → ℝ, ContDiffOn ℝ ∞ h U ∧ (∀ x ∈ U, Δ h x = 0) ∧ h =ᵐ[volume.restrict U] f
  /-- The three-dimensional Laplace fundamental solution and its local integrability.
  A classical input; the test integral equals `4π f(0)`. -/
  newton : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹) volume ∧
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => ‖x‖⁻¹ * (-(Δ φ x))) volume ∧
      (∫ x, ‖x‖⁻¹ * (-(Δ φ x))) = 4 * Real.pi * φ 0

private theorem green_quadratic_smooth (c : ℝ) : ContDiff ℝ ∞ (fun x : Phys => c * ‖x‖ ^ 2) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private theorem green_quadratic_laplacian (c : ℝ) (x : Phys) :
    Δ (fun y : Phys => c * ‖y‖ ^ 2) x = 6 * c := by
  change Δ (c • fun y : Phys => ‖y‖ ^ 2) x = _
  rw [InnerProductSpace.laplacian_smul c (contDiff_norm_sq ℝ).contDiffAt, laplacian_norm_sq_phys]
  simp [mul_comm]

private theorem green_quadratic_pairing (c : ℝ) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun x => c * ‖x‖ ^ 2 * (-(Δ φ x))) volume ∧
    (∫ x, c * ‖x‖ ^ 2 * (-(Δ φ x))) = -(6 * c) * (∫ x, φ x) := by
  let Q : Phys → ℝ := fun x => c * ‖x‖ ^ 2
  have hQ := green_quadratic_smooth c
  obtain ⟨χ, hχ, -, hχ1⟩ := CoulombSystems.exists_testFns_eq_one hc.isCompact isOpen_univ (subset_univ _)
  have hqχ : ContDiff ℝ ∞ (χ * Q) := hχ.1.mul hQ
  have hqχc : HasCompactSupport (χ * Q) := hχ.2.1.mul_right
  have heq := (AdjointCoulomb.classical_dist_laplacian hqχ hqχc).2.2 φ ⟨hφ, hc, subset_univ _⟩
  have hχeq (x : Phys) (hx : x ∈ tsupport φ) : χ * Q =ᶠ[𝓝 x] Q := by
    filter_upwards [mem_nhdsSet_iff_forall.mp hχ1 x hx] with y hy
    change χ y * Q y = Q y
    rw [show χ y = 1 from hy, one_mul]
  have hleft : (fun x => (χ * Q) x * Δ φ x) = fun x => Q x * Δ φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [(hχeq x hx).eq_of_nhds]
    · rw [AdjointCoulomb.laplacian_eq_zero_off_support hφ hx, mul_zero, mul_zero]
  have hright : (fun x => Δ (χ * Q) x * φ x) = fun x => (6 * c) * φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [(InnerProductSpace.laplacian_congr_nhds (hχeq x hx)).eq_of_nhds,
        green_quadratic_laplacian]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  change (∫ x, (χ * Q) x * Δ φ x) = (∫ x, Δ (χ * Q) x * φ x) at heq
  rw [hleft, hright, integral_const_mul] at heq
  have hΔ := AdjointCoulomb.laplacian_test hφ hc
  have hint : Integrable (fun x => Q x * Δ φ x) volume :=
    (hQ.continuous.mul hΔ.1.continuous).integrable_of_hasCompactSupport hΔ.2.mul_left
  refine ⟨by simpa [Q, mul_neg] using hint.neg, ?_⟩
  change (∫ x, Q x * (-(Δ φ x))) = _
  simp_rw [mul_neg, integral_neg, heq, neg_mul]

private theorem green_chart_harmonic (inputs : GreenEuclideanRegularity)
    {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) (a : Fin 3 → ℝ)
    {U : Set Phys} (hU : IsOpen U) (hchart : U ⊆ greenOpenChart Λ a)
    (hasPole : Bool) (hpole : if hasPole then greenChartLift Λ a 0 = 0 else greenChartLift Λ a 0 ∉ U) :
    ∃ h : Phys → ℝ, ContDiffOn ℝ ∞ h U ∧ (∀ x ∈ U, Δ h x = 0) ∧
      h =ᵐ[volume.restrict U] fun x => Λ.lift G x - (if hasPole then ‖x‖⁻¹ else 0) -
        (2 * Real.pi / (3 * Λ.vol)) * ‖x‖ ^ 2 := by
  let c := 2 * Real.pi / (3 * Λ.vol)
  let N (x : Phys) : ℝ := if hasPole then ‖x‖⁻¹ else 0
  let Q (x : Phys) := c * ‖x‖ ^ 2
  have hN : LocallyIntegrable N volume := by
    cases hasPole
    · exact continuous_const.locallyIntegrable
    · exact inputs.newton.1
  have hQ : LocallyIntegrable Q volume := (green_quadratic_smooth c).continuous.locallyIntegrable
  have hGlocal := ((green_lift_chart_integrable Λ a hG.1).mono_set
    (hchart.trans (greenOpenChart_subset Λ a))).locallyIntegrableOn
  have hloc := (hGlocal.sub (hN.locallyIntegrableOn U)).sub (hQ.locallyIntegrableOn U)
  refine inputs.weyl U hU _ hloc fun φ hφ hc hs => ?_
  obtain ⟨hGi, hGe⟩ := green_chart_weak hG a hφ hc (hs.trans hchart)
  obtain ⟨hQi, hQe⟩ := green_quadratic_pairing c hφ hc
  have hNe : Integrable (fun x => N x * (-(Δ φ x))) volume ∧
      (∫ x, N x * (-(Δ φ x))) = 4 * Real.pi * φ (greenChartLift Λ a 0) := by
    cases hasPole
    · have hzero : φ (greenChartLift Λ a 0) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hx => hpole (hs hx)
      simp [N, hzero]
    · have hp : greenChartLift Λ a 0 = 0 := hpole
      rw [hp]
      exact inputs.newton.2 φ hφ hc
  simp_rw [sub_mul]
  refine ⟨(hGi.sub hNe.1).sub hQi, ?_⟩
  change (∫ x, ((fun x => Λ.lift G x * (-(Δ φ x))) - (fun x => N x * (-(Δ φ x)))) x -
    c * ‖x‖ ^ 2 * (-(Δ φ x))) = 0
  rw [integral_sub (hGi.sub hNe.1) hQi]
  simp only [Pi.sub_apply]
  rw [integral_sub hGi hNe.1, hGe, hNe.2, hQe]
  dsimp [c]
  field_simp [(vol_pos Λ).ne']
  ring

private theorem smooth_green_lift (inputs : GreenEuclideanRegularity)
    {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    ∃ w : Phys → ℝ, ContDiffOn ℝ ∞ w (greenOffPole Λ) ∧
      (∀ x ∈ greenOffPole Λ, Δ w x = 4 * Real.pi / Λ.vol) ∧
      w =ᵐ[volume] Λ.lift G ∧ EqOn w (Λ.lift G) (greenOffPole Λ)ᶜ := by
  classical
  let D := greenOffPole Λ
  let c := 2 * Real.pi / (3 * Λ.vol)
  have hd : IsOpen D := isOpen_greenOffPole Λ
  have hloc (p : D) : ∃ U : Set Phys, IsOpen U ∧ p.1 ∈ U ∧ U ⊆ D ∧
      ∃ f : Phys → ℝ, ContDiffOn ℝ ∞ f U ∧ (∀ x ∈ U, Δ f x = 4 * Real.pi / Λ.vol) ∧
        f =ᵐ[volume.restrict U] Λ.lift G := by
    let a : Fin 3 → ℝ := fun i => toCoord Λ p.1 i - 1 / 2
    let U := greenOpenChart Λ a ∩ D
    have hU : IsOpen U := (greenOpenChart_open Λ a).inter hd
    have hp : p.1 ∈ U := ⟨fun i => ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩, p.2⟩
    have hno : greenChartLift Λ a 0 ∉ U := by
      intro hg
      exact hg.2 (greenProjection_chartLift Λ a 0)
    obtain ⟨h, hs, hΔ, he⟩ := green_chart_harmonic inputs hG a hU inter_subset_left false hno
    let Q := fun x : Phys => c * ‖x‖ ^ 2
    let f := h + Q
    have hQ := green_quadratic_smooth c
    refine ⟨U, hU, hp, inter_subset_right, f, hs.add hQ.contDiffOn, ?_, ?_⟩
    · intro x hx
      have h2 : ContDiffAt ℝ 2 h x := (hs.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
      change Δ (h + Q) x = _
      rw [h2.laplacian_add (hQ.contDiffAt.of_le (by simp)),
        hΔ x hx, zero_add, green_quadratic_laplacian]
      dsimp [c]
      ring
    · filter_upwards [he] with x hx
      change h x + Q x = Λ.lift G x
      change h x = Λ.lift G x - 0 - Q x at hx
      rw [hx]
      ring
  choose U hU hmem hsub f hf hΔ he using hloc
  let w : Phys → ℝ := fun x => if hx : x ∈ D then f ⟨x, hx⟩ x else Λ.lift G x
  have hagree (p : D) : EqOn w (f p) (U p) := by
    intro x hx
    let q : D := ⟨x, hsub p hx⟩
    have hq : x ∈ U q := hmem q
    have h1 : f q =ᵐ[volume.restrict (U q ∩ U p)] Λ.lift G :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (he q)
    have h2 : f p =ᵐ[volume.restrict (U q ∩ U p)] Λ.lift G :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (he p)
    have h := volume.eqOn_open_of_ae_eq (h1.trans h2.symm) ((hU q).inter (hU p))
      ((hf q).continuousOn.mono inter_subset_left) ((hf p).continuousOn.mono inter_subset_right)
    exact (dite_eq_left q.property).trans (h ⟨hq, hx⟩)
  have hnear (p : D) : w =ᶠ[𝓝 p.1] f p := by
    filter_upwards [(hU p).mem_nhds (hmem p)] with x hx using hagree p hx
  refine ⟨w, ?_, ?_, ?_, fun x hx => dite_eq_right hx⟩
  · intro x hx
    let p : D := ⟨x, hx⟩
    exact (((hf p).contDiffAt ((hU p).mem_nhds (hmem p))).congr_of_eventuallyEq
      (hnear p)).contDiffWithinAt
  · intro x hx
    let p : D := ⟨x, hx⟩
    exact (InnerProductSpace.laplacian_congr_nhds (hnear p)).eq_of_nhds.trans (hΔ p x (hmem p))
  · apply ae_of_ae_restrict_of_ae_restrict_compl D
    · have hcover : D ⊆ ⋃ p : D, U p := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
      obtain ⟨s, hs, hscover⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover U hU hcover
      let : Countable s := hs.to_subtype
      have hset : D = ⋃ p : s, U p := by
        apply Subset.antisymm
        · simpa only [biUnion_eq_iUnion] using hscover
        · exact iUnion_subset fun p => hsub p
      rw [hset]
      apply (ae_eq_restrict_iUnion_iff _ _ _).2
      intro p
      have hp : w =ᵐ[volume.restrict (U p)] f p := by
        filter_upwards [ae_restrict_mem (hU p).measurableSet] with x hx using hagree p hx
      exact hp.trans (he p)
    · filter_upwards [ae_restrict_mem hd.isClosed_compl.measurableSet] with x hx
      exact dite_eq_right hx

private theorem green_descend_lift {Λ : Lattice} {G : Cell → ℝ} {w : Phys → ℝ}
    (hw : ContDiffOn ℝ ∞ w (greenOffPole Λ)) (hae : w =ᵐ[volume] Λ.lift G)
    (hzero : EqOn w (Λ.lift G) (greenOffPole Λ)ᶜ) :
    ∃ f : Cell → ℝ, f =ᵐ[μcell] G ∧ ContinuousOn f ({0}ᶜ : Set Cell) ∧ Λ.lift f = w := by
  let q := greenProjection Λ
  let lift₀ := greenChartLift Λ (fun _ => 0)
  let f : Cell → ℝ := w ∘ lift₀
  have hf : Λ.lift f = w := by
    funext x
    let y := lift₀ (q x)
    let d := y - x
    have hqyx : q y = q x := greenProjection_chartLift Λ _ _
    have hqd : q d = 0 := by
      change greenProjection Λ (y - x) = 0
      rw [greenProjection_sub]
      exact sub_eq_zero.mpr hqyx
    have ht (z : Phys) : q (z + d) = q z := by
      change greenProjection Λ (z + d) = q z
      rw [greenProjection_add, show greenProjection Λ d = 0 from hqd, add_zero]
    change w y = w x
    by_cases hx : x ∈ greenOffPole Λ
    · have he := (measurePreserving_add_right (volume : Measure Phys) d).quasiMeasurePreserving.ae_eq_comp hae
      have hi : (fun z => w (z + d)) =ᵐ[volume] w := by
        filter_upwards [he, hae] with z h₁ h₂
        change w (z + d) = G (q (z + d)) at h₁
        change w z = G (q z) at h₂
        rw [h₁, h₂, ht]
      have hc : ContinuousOn (fun z => w (z + d)) (greenOffPole Λ) :=
        hw.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          (fun z hz => by change q (z + d) ≠ 0; rwa [ht])
      have hEq := volume.eqOn_open_of_ae_eq (ae_restrict_of_ae hi) (isOpen_greenOffPole Λ) hc hw.continuousOn
      have hxd : x + d = y := by dsimp [d]; abel
      simpa only [hxd] using hEq hx
    · have hy : y ∈ (greenOffPole Λ)ᶜ := by
        intro hy
        apply hx
        change q x ≠ 0
        exact hqyx ▸ hy
      change x ∈ (greenOffPole Λ)ᶜ at hx
      rw [hzero hy, hzero hx]
      exact congrArg G hqyx
  have hm : Measurable lift₀ := (continuous_fromCoord Λ).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable)
  have hmp : QuasiMeasurePreserving lift₀ μcell volume := by
    refine ⟨hm.aemeasurable, ?_⟩
    change Measure.map (greenChartLift Λ _) μcell ≪ volume
    rw [greenChartLift_map]
    exact (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  refine ⟨f, ?_, ?_, hf⟩
  · have he := hmp.ae_eq_comp hae
    filter_upwards [he] with θ hθ
    change w (lift₀ θ) = G (q (lift₀ θ)) at hθ
    change w (lift₀ θ) = G (greenProjection Λ (greenChartLift Λ _ θ)) at hθ
    rw [greenProjection_chartLift] at hθ
    exact hθ
  · apply (greenProjection_openQuotient Λ).isQuotientMap.continuousOn_isOpen_iff
      isClosed_singleton.isOpen_compl |>.2
    change ContinuousOn (Λ.lift f) (greenOffPole Λ)
    rw [hf]
    exact hw.continuousOn

private theorem green_newton_off_origin (inputs : GreenEuclideanRegularity) :
    ContDiffOn ℝ ∞ (fun x : Phys => ‖x‖⁻¹) ({0}ᶜ : Set Phys) ∧
      ∀ x : Phys, x ≠ 0 → Δ (fun y : Phys => ‖y‖⁻¹) x = 0 := by
  let D : Set Phys := {0}ᶜ
  have hD : IsOpen D := isClosed_singleton.isOpen_compl
  have hzero (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
      Integrable (fun x => ‖x‖⁻¹ * (-(Δ φ x))) volume ∧ (∫ x, ‖x‖⁻¹ * (-(Δ φ x))) = 0 := by
    obtain ⟨hi, he⟩ := inputs.newton.2 φ hφ hc
    refine ⟨hi, ?_⟩
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun hm => (hs hm) rfl)
    rw [he, hφ0, mul_zero]
  obtain ⟨h, hs, hΔ, he⟩ := inputs.weyl D hD _ (inputs.newton.1.locallyIntegrableOn D) hzero
  have hc : ContinuousOn (fun x : Phys => ‖x‖⁻¹) D :=
    continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr (fun h => hx h)
  have hEq := volume.eqOn_open_of_ae_eq he hD hs.continuousOn hc
  refine ⟨hs.congr hEq.symm, ?_⟩
  intro x hx
  have hh : (fun y : Phys => ‖y‖⁻¹) =ᶠ[𝓝 x] h := by
    filter_upwards [hD.mem_nhds (show x ∈ D from hx)] with y hy using (hEq hy).symm
  exact (InnerProductSpace.laplacian_congr_nhds hh).eq_of_nhds.trans (hΔ x hx)

/-- Any zero-mean weak Green function has a smooth off-pole representative, unique there,
with its Newton singularity, smoothly harmonic remainder and the physical quadratic term.
The local proof uses the Euclidean fundamental solution and Weyl's lemma after transferring
the landed weak equation to physical charts. -/
theorem green_local_regular (inputs : GreenEuclideanRegularity)
    {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    Nonempty (GreenLocalRepresentative Λ G) := by
  classical
  obtain ⟨w, hw, hΔw, hwG, hzero⟩ := smooth_green_lift inputs hG
  obtain ⟨g, hg, hgc, hglift⟩ := green_descend_lift hw hwG hzero
  obtain ⟨hNs, hNΔ⟩ := green_newton_off_origin inputs
  let a : Fin 3 → ℝ := fun _ => -(1 / 2)
  let U := greenOpenChart Λ a
  let V := ball (0 : Phys) (greenInjectivityRadius Λ)
  let D : Set Phys := {0}ᶜ
  let c := 2 * Real.pi / (3 * Λ.vol)
  let Q (x : Phys) := c * ‖x‖ ^ 2
  let R (x : Phys) := w x - ‖x‖⁻¹ - Q x
  have hQs := green_quadratic_smooth c
  have hU : IsOpen U := greenOpenChart_open Λ a
  have hD : IsOpen D := isClosed_singleton.isOpen_compl
  have h0U : (0 : Phys) ∈ U := by
    intro i
    change greenToCoord Λ 0 i ∈ Ioo (a i) (a i + 1)
    rw [map_zero]
    norm_num [a]
  have h0V : (0 : Phys) ∈ V := mem_ball_self (greenInjectivityRadius_spec Λ).1
  have ha : greenChartLift Λ a 0 = 0 := by
    rw [← greenProjection_zero Λ]
    exact greenChartLift_projection Λ a (greenOpenChart_subset Λ a h0U)
  obtain ⟨h, hs, hΔ, he⟩ := green_chart_harmonic inputs hG a hU subset_rfl true ha
  have hVO : V ∩ D ⊆ greenOffPole Λ := fun x hx => green_ball_offPole Λ hx.1 hx.2
  have hRs : ContDiffOn ℝ ∞ R (V ∩ D) :=
    ((hw.mono hVO).sub (hNs.mono inter_subset_right)).sub hQs.contDiffOn
  have hRΔ (x : Phys) (hx : x ∈ V ∩ D) : Δ R x = 0 := by
    have hW : ContDiffAt ℝ 2 w x :=
      (hw.contDiffAt ((isOpen_greenOffPole Λ).mem_nhds (hVO hx))).of_le (by simp)
    have hN : ContDiffAt ℝ 2 (fun y : Phys => ‖y‖⁻¹) x :=
      (hNs.contDiffAt (hD.mem_nhds hx.2)).of_le (by simp)
    have hQ : ContDiffAt ℝ 2 Q x := hQs.contDiffAt.of_le (by simp)
    have hR₂ : ContDiffAt ℝ 2 (w - fun y : Phys => ‖y‖⁻¹) x := hW.sub hN
    change Δ (w - (fun y : Phys => ‖y‖⁻¹) - Q) x = 0
    rw [hR₂.laplacian_sub hQ, hW.laplacian_sub hN,
      hΔw x (hVO hx), hNΔ x hx.2, green_quadratic_laplacian]
    dsimp [c]
    ring
  have hUV : IsOpen (U ∩ (V ∩ D)) := hU.inter (isOpen_ball.inter hD)
  have hUVae : h =ᵐ[volume.restrict (U ∩ (V ∩ D))] R := by
    have he' := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : U ∩ (V ∩ D) ⊆ U) he
    filter_upwards [he', ae_restrict_of_ae hwG] with x h₁ h₂
    change h x = Λ.lift G x - ‖x‖⁻¹ - Q x at h₁
    change h x = w x - ‖x‖⁻¹ - Q x
    rwa [h₂]
  have hUVeq := volume.eqOn_open_of_ae_eq hUVae hUV
    (hs.continuousOn.mono inter_subset_left) (hRs.continuousOn.mono inter_subset_right)
  let H (x : Phys) : ℝ := if x = 0 then h x else R x
  have hH0 : H =ᶠ[𝓝 (0 : Phys)] h := by
    filter_upwards [(hU.inter isOpen_ball).mem_nhds ⟨h0U, h0V⟩] with x hx
    by_cases hx0 : x = 0
    · exact ite_eq_left hx0
    · exact (ite_eq_right hx0).trans (hUVeq ⟨hx.1, hx.2, hx0⟩).symm
  have hHn {x : Phys} (hx : x ∈ D) : H =ᶠ[𝓝 x] R := by
    filter_upwards [hD.mem_nhds hx] with y hy
    exact ite_eq_right hy
  refine ⟨⟨g, hg, hgc, hglift ▸ hw, H, ?_, ?_, ?_⟩⟩
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      exact ((hs.contDiffAt (hU.mem_nhds h0U)).congr_of_eventuallyEq hH0).contDiffWithinAt
    · have hh := hRs.contDiffAt ((isOpen_ball.inter hD).mem_nhds ⟨hx, hx0⟩)
      exact (hh.congr_of_eventuallyEq (hHn hx0)).contDiffWithinAt
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      exact (InnerProductSpace.laplacian_congr_nhds hH0).eq_of_nhds.trans (hΔ 0 h0U)
    · exact (InnerProductSpace.laplacian_congr_nhds (hHn hx0)).eq_of_nhds.trans (hRΔ x ⟨hx, hx0⟩)
  · intro x _ hx0
    rw [hglift, show H x = R x from ite_eq_right hx0]
    dsimp [R, Q]
    ring

/-- The `C/L` bounds hold on the constructed representatives of any weak Green solutions on
the homothetic supercells. -/
theorem green_lower_scaled (inputs : GreenEuclideanRegularity)
    {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ < greenInjectivityRadius Λ / 4) :
    ∃ (g : GreenLocalRepresentative Λ G) (C : ℝ), 0 ≤ C ∧
      ∀ (L : ℕ) (hL : 1 ≤ L) {H : Cell → ℝ}, IsPeriodicGreen (Λ.supercell L hL) H →
      ∃ h : GreenLocalRepresentative (Λ.supercell L hL) H,
        (∀ x ∈ greenOffPole (Λ.supercell L hL),
          (Λ.supercell L hL).lift h.value x = (L : ℝ)⁻¹ * Λ.lift g.value ((L : ℝ)⁻¹ • x) ∧
          -(C / (L : ℝ)) ≤ (Λ.supercell L hL).lift h.value x) ∧
        ∀ x : Phys, 0 < ‖x‖ → ‖x‖ ≤ δ →
          |(Λ.supercell L hL).lift h.value x - ‖x‖⁻¹| ≤ C / (L : ℝ) := by
  obtain ⟨g⟩ := green_local_regular inputs hG
  obtain ⟨C, hC, hbound⟩ := GreenLocalRepresentative.lower_scaled hG g hδ hsmall
  refine ⟨g, C, hC, ?_⟩
  intro L hL H hH
  obtain ⟨h⟩ := green_local_regular inputs hH
  exact ⟨h, hbound L hL hH h⟩

/-- The cubic lattice has radius `1/2`. Its first unit coordinate projects to the pole,
and the quarter-unit displacement on the same coordinate is genuinely off the pole. -/
theorem probe_green_geometry :
    greenInjectivityRadius NeutralMotif.probeLattice = 1 / 2 ∧
    greenLatticeVector NeutralMotif.probeLattice (Pi.single 0 1) = EuclideanSpace.single 0 1 ∧
    greenProjection NeutralMotif.probeLattice (EuclideanSpace.single 0 1) = 0 ∧
    (1 / 4 : ℝ) • EuclideanSpace.single 0 1 ∈ greenOffPole NeutralMotif.probeLattice := by
  let Λ := NeutralMotif.probeLattice
  let n : Fin 3 → ℤ := Pi.single 0 1
  have hn : n ≠ 0 := fun h => by simpa [n] using congrFun h (0 : Fin 3)
  have hv (m : Fin 3 → ℤ) (i : Fin 3) : greenLatticeVector Λ m i = m i := by
    simp [greenLatticeVector, fromCoord, Λ, NeutralMotif.probeLattice]
  have he : greenLatticeVector Λ n = EuclideanSpace.single 0 1 := by
    ext i
    rw [hv]
    change (n i : ℝ) = (PiLp.single 2 (0 : Fin 3) (1 : ℝ) : Phys) i
    rw [PiLp.single_apply]
    by_cases hi : i = 0 <;> simp [n, hi]
  have hE : ‖(EuclideanSpace.single 0 1 : Phys)‖ = 1 := by simp
  obtain ⟨_, ⟨m, hm, hmin⟩, hle⟩ := greenInjectivityRadius_spec Λ
  have hup := hle n hn
  rw [he, hE] at hup
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  have habs : 1 ≤ |(m i : ℝ)| := by
    by_cases hp : 0 < m i
    · have hge : (1 : ℤ) ≤ m i := by omega
      rw [abs_of_pos (show (0 : ℝ) < m i by exact_mod_cast hp)]
      exact_mod_cast hge
    · have hle : (1 : ℤ) ≤ -m i := by omega
      rw [abs_of_nonpos (show (m i : ℝ) ≤ 0 by exact_mod_cast le_of_not_gt hp)]
      exact_mod_cast hle
  have hl := PiLp.norm_apply_le (greenLatticeVector Λ m) i
  rw [hmin] at hl
  have hli : 1 ≤ 2 * greenInjectivityRadius Λ := by
    rw [Real.norm_eq_abs, hv] at hl
    exact habs.trans hl
  have hrad : greenInjectivityRadius Λ = 1 / 2 := by linarith
  refine ⟨hrad, he, (greenProjection_eq_zero_iff Λ _).mpr ⟨n, he⟩, ?_⟩
  apply green_ball_offPole Λ
  · rw [mem_ball, dist_zero_right, hrad, norm_smul, hE]
    norm_num
  · rw [← norm_pos_iff, norm_smul, hE]
    norm_num

/-- A measurable primitive chart carries physical cell volume to a
submeasure of Euclidean volume. Subtracting its Coulomb pole leaves a
globally bounded remainder for the local Green representative. -/
theorem GreenLocalRepresentative.coulomb_chart {Λ : Lattice} {G : Cell → ℝ}
    (g : GreenLocalRepresentative Λ G) :
    ∃ p : Cell → Phys, Measurable p ∧
      Measure.map p (ENNReal.ofReal Λ.vol • μcell) ≤ volume ∧
      ∃ C : ℝ, ∀ θ, |g.value θ - ‖p θ‖⁻¹| ≤ C := by
  let a : Fin 3 → ℝ := fun _ => -(1/2)
  let p := greenChartLift Λ a
  have meas : Measurable p := (continuous_fromCoord Λ).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc a).measurable)
  refine ⟨p,meas,?_,?_⟩
  · rw [Measure.map_smul _ meas.aemeasurable,show Measure.map p μcell = _ from greenChartLift_map Λ a,
      smul_smul,← ENNReal.ofReal_mul (vol_pos Λ).le,mul_inv_cancel₀ (vol_pos Λ).ne',ENNReal.ofReal_one,one_smul]
    exact Measure.restrict_le_self
  have h0 : (0 : Phys) ∈ greenOpenChart Λ a := by
    intro i
    change greenToCoord Λ 0 i ∈ Ioo (a i) (a i+1)
    rw [map_zero]; norm_num [a]
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ((greenOpenChart_open Λ a).mem_nhds h0)
  let δ := min r (greenInjectivityRadius Λ/2)
  have rad := (greenInjectivityRadius_spec Λ).1
  have hδ : 0 < δ := lt_min hr (by positivity)
  have small : δ < greenInjectivityRadius Λ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨C,hC,_,near⟩ := g.base_bounds hδ small
  let U := greenProjection Λ '' ball 0 δ
  have hU : IsOpen U := (greenProjection_openQuotient Λ).isOpenMap _ isOpen_ball
  have zero : (0 : Cell) ∈ U := ⟨0,mem_ball_self hδ,greenProjection_zero Λ⟩
  obtain ⟨B,bound⟩ := hU.isClosed_compl.isCompact.exists_bound_of_continuousOn
    (g.continuous.mono (fun θ hθ hz => hθ (hz ▸ zero) : Uᶜ ⊆ ({0}ᶜ : Set Cell)))
  refine ⟨max |g.value 0| (max C (B+δ⁻¹)),fun θ => ?_⟩
  by_cases ht : θ ∈ U
  · obtain ⟨x,hx,rfl⟩ := ht
    have lift : p (greenProjection Λ x) = x := greenChartLift_projection Λ a
      (greenOpenChart_subset Λ a (sub (ball_subset_ball (min_le_left _ _) hx)))
    rw [lift]
    by_cases hx₀ : x = 0
    · subst x; simp only [greenProjection_zero,norm_zero,inv_zero,sub_zero]; exact le_max_left _ _
    · have H := near x (norm_pos_iff.mpr hx₀) (mem_ball_zero_iff.mp hx).le
      exact H.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have dist : δ ≤ ‖p θ‖ := by
      by_contra! close
      exact ht ⟨p θ,mem_ball_zero_iff.mpr close, greenProjection_chartLift Λ a θ⟩
    have hB : |g.value θ| ≤ B := by simpa only [Real.norm_eq_abs] using bound θ ht
    have inv : |‖p θ‖⁻¹| ≤ δ⁻¹ := by
      rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_anti₀ hδ dist
    exact (abs_sub _ _).trans ((add_le_add hB inv).trans ((le_max_right _ _).trans (le_max_right _ _)))

end ThermalCrystals

module

public import ThermalCrystals.Ground.RadialLiftJet
public import ThermalCrystals.Ground.JetBound
public import ThermalCrystals.Ground.TailHardy
public import ThermalCrystals.Ground.TwoTagTailSlice
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The radial lift of a local jet

A function on `ℝ⁶` with bounded weak derivatives on a ball, cut off by a product of a function of
`‖x‖` and a function of `y`, is a mixed jet on `ℝ³ × ℝ³`. The radial lift of one of its angular
coefficients is then the lift of the function near the axes (`exists_ball_lift`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology
open ThermalCrystals.Ground.ColumnRegularity
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

/-! ## A bounded operator and a jet -/

section Map

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak derivatives along one direction commute with a bounded operator. -/
private theorem map_step (A : F →L[ℝ] H) (e : E) {f g : E → F} {f' g' : E → H}
    (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume) (hf : MemLp f 2 volume)
    (weak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, fderiv ℝ φ z e • f z = -∫ z, φ z • g z)
    (weak' : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, fderiv ℝ φ z e • f' z = -∫ z, φ z • g' z)
    (same : (fun z => A (f z)) =ᵐ[volume] f') : (fun z => A (g z)) =ᵐ[volume] g' := by
  have Ag : MemLp (fun z => A (g z)) 2 volume := A.comp_memLp' hg
  refine ae_eq_of_integral_contDiff_smul_eq (Ag.locallyIntegrable one_le_two)
    (hg'.locallyIntegrable one_le_two) fun φ hφ hc => ?_
  have dc : Continuous fun z => fderiv ℝ φ z e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun z => φ z • g z) volume :=
    (hg.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have i2 : Integrable (fun z => fderiv ℝ φ z e • f z) volume :=
    (hf.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport dc
      (hc.fderiv_apply ℝ e)
  have left : ∫ z, φ z • A (g z) = A (∫ z, φ z • g z) := by
    rw [← A.integral_comp_comm i1]
    simp only [map_smul]
  have right : A (∫ z, fderiv ℝ φ z e • f z) = ∫ z, fderiv ℝ φ z e • f' z := by
    rw [← A.integral_comp_comm i2]
    refine integral_congr_ae (same.mono fun z hz => ?_)
    simp only [map_smul]
    exact congrArg (fderiv ℝ φ z e • ·) hz
  have one := weak φ hφ hc
  have two := weak' φ hφ hc
  rw [← right, one, map_neg, neg_inj] at two
  rw [left, two]

end Map

private theorem sum_single_smul {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (j : Fin n)
    (g : Fin n → V) : ∑ k, (EuclideanSpace.single j (1:ℝ)) k • g k = g j := by
  simp only [PiLp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- A bounded operator maps a jet to a jet of the image. -/
theorem _root_.ThermalCrystals.Ground.IsMixedSobolevJet.map_ae {n m p s : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : F →L[ℝ] H)
    {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → F}
    {L : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H}
    (hJ : IsMixedSobolevJet p s J) (hL : IsMixedSobolevJet p s L)
    (same : (fun z => A (J [] [] z)) =ᵐ[volume] L [] []) :
    ∀ u v, u.length ≤ p → v.length ≤ s → (fun z => A (J u v z)) =ᵐ[volume] L u v := by
  have second : ∀ v : List (Fin m), v.length ≤ s →
      (fun z => A (J [] v z)) =ᵐ[volume] L [] v := by
    intro v
    induction v with
    | nil => exact fun _ => same
    | cons k v ih =>
      intro hv
      have lt : v.length < s := by simpa using hv
      refine map_step A (0, EuclideanSpace.single k 1) (hJ.memLp [] _ (Nat.zero_le _) hv)
        (hL.memLp [] _ (Nat.zero_le _) hv) (hJ.memLp [] v (Nat.zero_le _) lt.le)
        (fun φ hφ hc => ?_) (fun φ hφ hc => ?_) (ih lt.le)
      · have h := hJ.weakY [] v (Nat.zero_le _) lt φ hφ hc (EuclideanSpace.single k 1)
        simpa only [sum_single_smul k fun i => J [] (i :: v) _] using h
      · have h := hL.weakY [] v (Nat.zero_le _) lt φ hφ hc (EuclideanSpace.single k 1)
        simpa only [sum_single_smul k fun i => L [] (i :: v) _] using h
  intro u v hu hv
  induction u with
  | nil => exact second v hv
  | cons j u ih =>
    have lt : u.length < p := by simpa using hu
    refine map_step A (EuclideanSpace.single j 1, 0) (hJ.memLp _ v hu hv) (hL.memLp _ v hu hv)
      (hJ.memLp u v lt.le hv) (fun φ hφ hc => ?_) (fun φ hφ hc => ?_) (ih lt.le)
    · have h := hJ.weakX u v lt hv φ hφ hc (EuclideanSpace.single j 1)
      simpa only [sum_single_smul j fun i => J (i :: u) v _] using h
    · have h := hL.weakX u v lt hv φ hφ hc (EuclideanSpace.single j 1)
      simpa only [sum_single_smul j fun i => L (i :: u) v _] using h

namespace LiftRegularity

attribute [local instance] InnerProductSpace.complexToReal

/-! ## Words in the two tags -/

/-- The multiset of letters of a word `u` in the first tag and a word `v` in the second. -/
def tagWord (u v : List (Fin 3)) : Multiset (Fin 6) :=
  ((u.map letterX : List (Fin 6)) : Multiset (Fin 6)) +
    ((v.map letterY : List (Fin 6)) : Multiset (Fin 6))

private theorem order_letterY (v : List (Fin 3)) :
    orderX ((v.map letterY : List (Fin 6)) : Multiset (Fin 6)) = 0 ∧
      orderY ((v.map letterY : List (Fin 6)) : Multiset (Fin 6)) = v.length := by
  induction v with
  | nil => exact ⟨rfl, rfl⟩
  | cons i v ih =>
    change orderX (letterY i ::ₘ ((v.map letterY : List (Fin 6)) : Multiset (Fin 6))) = 0 ∧
      orderY (letterY i ::ₘ ((v.map letterY : List (Fin 6)) : Multiset (Fin 6))) = _
    rw [orderX_cons_letterY, orderY_cons_letterY, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem tagWord_mem {p s : ℕ} {u v : List (Fin 3)} (hu : u.length ≤ p)
    (hv : v.length ≤ s) : tagWord u v ∈ tagOrder p s := by
  refine ⟨?_, ?_⟩
  · rw [tagWord, orderX_add, (order_letterX u).1, (order_letterY v).1, add_zero]
    exact hu
  · rw [tagWord, orderY_add, (order_letterX u).2, (order_letterY v).2, zero_add]
    exact hv

private theorem card_tagWord (u v : List (Fin 3)) : (tagWord u v).card = u.length + v.length := by
  simp only [tagWord, Multiset.card_add, Multiset.coe_card, List.length_map]

private theorem tagWord_consX (j : Fin 3) (u v : List (Fin 3)) :
    tagWord (j :: u) v = letterX j ::ₘ tagWord u v := by
  change (letterX j ::ₘ ((u.map letterX : List (Fin 6)) : Multiset (Fin 6))) + _ = _
  rw [Multiset.cons_add]
  rfl

private theorem tagWord_consY (k : Fin 3) (u v : List (Fin 3)) :
    tagWord u (k :: v) = letterY k ::ₘ tagWord u v := by
  change _ + (letterY k ::ₘ ((v.map letterY : List (Fin 6)) : Multiset (Fin 6))) = _
  rw [Multiset.add_cons]
  rfl

/-! ## Weak gradients read through the two tags -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem weak_along {i : Fin 6} {F F' : Column 6 H} (h : HasCoordinateDerivative i F F')
    {e : Phys × Phys} (he : jointTagCoords (EuclideanSpace.single i (1:ℝ)) = e)
    {φ : Phys × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ p, fderiv ℝ φ p e • F (jointTagCoords.symm p) =
      -∫ p, φ p • F' (jointTagCoords.symm p) := by
  let ψ : Cutoff 6 := ⟨fun z => φ (jointTagCoords z),
    hφ.comp jointTagCoords.toContinuousLinearMap.contDiff,
    hc.comp_homeomorph jointTagCoords.toHomeomorph, fun _ _ => trivial⟩
  have weak := h.weak ψ
  have change_var (G : Euclid 6 → H) : ∫ z, G z = ∫ p, G (jointTagCoords.symm p) :=
    (jointTagCoords_symm_preserving.integral_comp
      jointTagCoords.symm.toHomeomorph.measurableEmbedding G).symm
  rw [change_var, change_var fun z => ψ z • F' z] at weak
  have der (p : Phys × Phys) :
      cutDeriv i ψ (jointTagCoords.symm p) = fderiv ℝ φ p e := by
    rw [cutDeriv_apply]
    change fderiv ℝ (φ ∘ jointTagCoords) (jointTagCoords.symm p) _ = _
    rw [jointTagCoords.comp_right_fderiv, jointTagCoords.apply_symm_apply, ← he]
    rfl
  have val (p : Phys × Phys) : ψ (jointTagCoords.symm p) = φ p :=
    congrArg φ (jointTagCoords.apply_symm_apply p)
  simpa only [der, val] using weak

private theorem weak_gradient {dir : Phys →L[ℝ] Phys × Phys} {letter : Fin 3 → Fin 6}
    (hdir : ∀ j, jointTagCoords (EuclideanSpace.single (letter j) (1:ℝ)) =
      dir (EuclideanSpace.single j 1))
    {f : Phys × Phys → H} {g : Fin 3 → Phys × Phys → H} {F : Column 6 H}
    {F' : Fin 3 → Column 6 H} (hf : f =ᵐ[volume] fun p => F (jointTagCoords.symm p))
    (hg : ∀ j, g j =ᵐ[volume] fun p => F' j (jointTagCoords.symm p))
    (h : ∀ j, HasCoordinateDerivative (letter j) F (F' j))
    {φ : Phys × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Phys) :
    ∫ z, fderiv ℝ φ z (dir v) • f z = -∫ z, φ z • ∑ j, v j • g j z := by
  have fm : MemLp f 2 volume :=
    ((Lp.memLp F).comp_measurePreserving jointTagCoords_symm_preserving).ae_eq hf.symm
  have gm (j : Fin 3) : MemLp (g j) 2 volume :=
    ((Lp.memLp (F' j)).comp_measurePreserving jointTagCoords_symm_preserving).ae_eq (hg j).symm
  have dc (e : Phys × Phys) : Continuous fun z => fderiv ℝ φ z e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 (e : Phys × Phys) : Integrable (fun z => fderiv ℝ φ z e • f z) volume :=
    (fm.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport (dc e)
      (hc.fderiv_apply ℝ e)
  have i2 (j : Fin 3) : Integrable (fun z => φ z • g j z) volume :=
    ((gm j).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hc
  have coord (j : Fin 3) : ∫ z, fderiv ℝ φ z (dir (EuclideanSpace.single j 1)) • f z =
      -∫ z, φ z • g j z := by
    have one := weak_along (h j) (hdir j) hφ hc
    have a : ∫ z, fderiv ℝ φ z (dir (EuclideanSpace.single j 1)) • f z =
        ∫ z, fderiv ℝ φ z (dir (EuclideanSpace.single j 1)) • F (jointTagCoords.symm z) :=
      integral_congr_ae (hf.mono fun z hz => congrArg (_ • ·) hz)
    have b : ∫ z, φ z • g j z = ∫ z, φ z • F' j (jointTagCoords.symm z) :=
      integral_congr_ae ((hg j).mono fun z hz => congrArg (φ z • ·) hz)
    rw [a, b]
    exact one
  have split (z : Phys × Phys) : fderiv ℝ φ z (dir v) • f z =
      ∑ j, v j • (fderiv ℝ φ z (dir (EuclideanSpace.single j 1)) • f z) := by
    have expand : v = ∑ j, v j • EuclideanSpace.single j (1:ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    conv_lhs => rw [expand]
    simp only [map_sum, map_smul, Finset.sum_smul, smul_eq_mul, mul_smul]
  have right (z : Phys × Phys) : φ z • ∑ j, v j • g j z = ∑ j, v j • (φ z • g j z) := by
    simp only [Finset.smul_sum, smul_comm (φ z)]
  simp only [split, right]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun j _ => by rw [integral_smul, integral_smul, coord j, smul_neg]
  · exact fun j _ => (i2 j).smul (v j)
  · exact fun j _ => (i1 _).smul (v j)

/-! ## The mixed norm from bounds on the entries -/

private theorem mixedJetIntegral_le
    (J : List (Fin 3) → List (Fin 3) → Phys × Phys → H) (A : ℝ) :
    ∀ (i l : ℕ) (w v : List (Fin 3)),
      (∀ w' v' : List (Fin 3), w'.length = i + w.length → v'.length = l + v.length →
        ∫ z, ‖J w' v' z‖ ^ 2 ≤ A) → mixedJetIntegral J i l w v ≤ 3 ^ (i + l) * A
  | 0, 0, w, v, h => by
    simpa only [mixedJetIntegral, add_zero, pow_zero, one_mul] using
      h w v (Nat.zero_add _).symm (Nat.zero_add _).symm
  | 0, l + 1, w, v, h => by
    rw [mixedJetIntegral]
    refine (Finset.sum_le_sum fun k _ => mixedJetIntegral_le J A 0 l w (k :: v)
      fun w' v' hw hv => h w' v' hw (by rw [hv, List.length_cons]; omega)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add,
      pow_succ]
    push_cast
    ring
  | i + 1, l, w, v, h => by
    rw [mixedJetIntegral]
    refine (Finset.sum_le_sum fun j _ => mixedJetIntegral_le J A i l (j :: w) v
      fun w' v' hw hv => h w' v' (by rw [hw, List.length_cons]; omega) hv).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show i + 1 + l = i + l + 1 by omega, pow_succ]
    push_cast
    ring

/-! ## Identities near the axes -/

/-- Functions which agree near the axes have the same angular coefficients there. -/
private theorem angCoeff_near {r₀ : ℝ} (d : ℕ) (k : SphIdx) {u w : Phys × Phys → H}
    (h : ∀ᵐ q ∂(volume : Measure (Euclid 6)), q ∈ tagBall r₀ r₀ →
      u (jointTagCoords q) = w (jointTagCoords q)) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r₀ → z.2 ∈ ball 0 r₀ →
      angCoeff k (fun x => u (x, z.2)) ‖z.1‖ = angCoeff k (fun x => w (x, z.2)) ‖z.1‖ := by
  filter_upwards [ae_lift d (ae_spheres h)] with z hz h1 h2
  unfold angCoeff
  refine integral_congr_ae (hz.mono fun σ hσ => ?_)
  have mem : jointTagCoords.symm (‖z.1‖ • (σ : Phys), z.2) ∈ tagBall r₀ r₀ := by
    refine ⟨?_, ?_⟩
    · rw [tagX_jointTagCoords_symm, norm_smul, norm_norm, norm_eq_of_mem_sphere σ, mul_one]
      exact mem_ball_zero_iff.1 h1
    · rw [tagY_jointTagCoords_symm]
      exact mem_ball_zero_iff.1 h2
  have eq := hσ mem
  rw [jointTagCoords.apply_symm_apply] at eq
  exact congrArg (Yk k σ • ·) eq

/-! ## The cut-off jet -/

/-- **A local jet cut off by a product.** A function with bounded weak derivatives near the two
tags, times a function of `‖x‖` and a function of `y`, is a mixed jet on `ℝ³ × ℝ³`. Closer to the
tags its derivatives are those of the function. -/
theorem exists_ball_jet.{u} {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) :
    ∃ (χ : Cutoff 6) (η : ℝ → ℝ) (θ : Phys → ℝ), (∀ z, χ z = η ‖tagX z‖ * θ (tagY z)) ∧ (∀ z ∈ tagBall r₀ r₀, χ z = 1) ∧
      ∃ C : ℕ → ℕ → ℝ, (∀ p s, 0 ≤ C p s) ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (f : Euclid 6 → H),
        ∃ J : List (Fin 3) → List (Fin 3) → Phys × Phys → H,
          (∀ p, J [] [] p = χ (jointTagCoords.symm p) • f (jointTagCoords.symm p)) ∧
          ∀ p s B, JetBound (tagBall r₁ r₁) (tagOrder p s) B f →
            IsMixedSobolevJet p s J ∧ mixedJetNormSq J p s ≤ (C p s * B) ^ 2 ∧
            ∀ (u v : List (Fin 3)) (g : Euclid 6 → H), u.length ≤ p → v.length ≤ s →
              LocallyL2 (tagBall r₁ r₁) g → HasWeakDerivative (tagBall r₁ r₁) (tagWord u v) f g →
              ∀ᵐ q ∂(volume : Measure (Euclid 6)), q ∈ tagBall r₀ r₀ →
                J u v (jointTagCoords q) = g q := by
  obtain ⟨r, h₀, h₁⟩ := exists_between hr
  obtain ⟨χ, η, θ, -, -, -, product, one, supp⟩ := exists_product_cutoff hr₀ hr₀ h₀ h₀
  have inside : tsupport (⇑χ) ⊆ tagBall r₁ r₁ :=
    supp.trans fun z hz => ⟨hz.1.trans h₁, hz.2.trans h₁⟩
  have near_sub : tagBall r₀ r₀ ⊆ tagBall r₁ r₁ := fun z hz =>
    ⟨hz.1.trans hr, hz.2.trans hr⟩
  choose M hM0 hM using fun N => χ.exists_bound N
  set N : ℕ → ℕ → ℝ := fun p s =>
    ∑ i ∈ Finset.range (p + 1), ∑ l ∈ Finset.range (s + 1), (3:ℝ) ^ (i + l) with hN
  have N0 (p s : ℕ) : 0 ≤ N p s :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨χ, η, θ, product, one,
    fun p s => Real.sqrt (N p s) * (2 ^ (p + s) * M (p + s)),
    fun p s => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (hM0 _)), ?_⟩
  intro H _ _ _ _ f
  classical
  set U : Set (Euclid 6) := tagBall r₁ r₁ with hU
  have openU : IsOpen U := isOpen_tagBall r₁ r₁
  -- one weak derivative for each word, chosen once for all orders
  set D : Multiset (Fin 6) → Euclid 6 → H := fun c => if c = 0 then f else
    if h : ∃ g, LocallyL2 U g ∧ HasWeakDerivative U c f g then h.choose else 0 with hD
  set G : Multiset (Fin 6) → Column 6 H := fun c => LocalJet.cutFamily χ D c with hG
  set J : List (Fin 3) → List (Fin 3) → Phys × Phys → H := fun u v =>
    if u = [] ∧ v = [] then fun p => χ (jointTagCoords.symm p) • f (jointTagCoords.symm p)
    else fun p => G (tagWord u v) (jointTagCoords.symm p) with hJ
  have family {S : Set (Multiset (Fin 6))} {j : Multiset (Fin 6) → Euclid 6 → H}
      (jet : LocalJet U S j) (j0 : j 0 = f) {c : Multiset (Fin 6)} (hc : c ∈ S) :
      G c = LocalJet.cutFamily χ j c := by
    have same (b : Multiset (Fin 6)) (hb : b ∈ S) (φ : Cutoff 6) (hφ : tsupport (⇑φ) ⊆ U) :
        cutFunction φ (D b) = cutFunction φ (j b) := by
      by_cases h0 : b = 0
      · subst h0
        simp only [hD, ↓reduceIte, j0]
      have ex : ∃ g, LocallyL2 U g ∧ HasWeakDerivative U b f g :=
        ⟨j b, jet.mem b hb, j0 ▸ jet.weak b hb⟩
      have Db : D b = ex.choose := by simp only [hD, ite_eq_right h0, dite_eq_left ex]
      have ae := HasWeakDerivative.unique openU ex.choose_spec.1 (jet.mem b hb)
        ex.choose_spec.2 (j0 ▸ jet.weak b hb)
      rw [Db]
      refine Lp.ext ?_
      filter_upwards [cutFunction_ae ex.choose_spec.1 hφ, cutFunction_ae (jet.mem b hb) hφ, ae]
        with z e1 e2 e3
      rw [e1, e2]
      by_cases hz : z ∈ U
      · rw [e3 hz]
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
        rw [this, zero_smul, zero_smul]
    simp only [hG, LocalJet.cutFamily]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_)
    have le : q.2 ≤ c := Multiset.mem_antidiagonal.mp hq ▸ Multiset.le_add_left _ _
    exact same _ (jet.lower le hc) _ ((tsupport_cutDerivs _ χ).trans inside)
  refine ⟨J, fun p => by simp only [hJ, and_self, ↓reduceIte], fun p s B h => ?_⟩
  obtain ⟨j, jet, j0, bound⟩ := h
  have zero : (0 : Multiset (Fin 6)) ∈ tagOrder p s := zero_mem_tagOrder p s
  have entry (u v : List (Fin 3)) :
      J u v =ᵐ[volume] fun q => G (tagWord u v) (jointTagCoords.symm q) := by
    by_cases h0 : u = [] ∧ v = []
    · obtain ⟨rfl, rfl⟩ := h0
      have G0 : G (tagWord [] []) = cutFunction χ f := by
        change LocalJet.cutFamily χ D 0 = _
        simp only [LocalJet.cutFamily, Multiset.antidiagonal_zero, Multiset.map_singleton,
          Multiset.sum_singleton, cutDerivs_zero, hD, ↓reduceIte]
      have loc : LocallyL2 U f := j0 ▸ jet.mem 0 zero
      have ae := jointTagCoords_symm_preserving.quasiMeasurePreserving.ae_eq_comp
        (cutFunction_ae loc inside)
      rw [G0]
      simp only [hJ, and_self, ↓reduceIte]
      exact ae.symm
    · simp only [hJ, ite_eq_right h0]
      exact EventuallyEq.rfl
  have mem (u v : List (Fin 3)) : MemLp (J u v) 2 volume :=
    ((Lp.memLp _).comp_measurePreserving jointTagCoords_symm_preserving).ae_eq (entry u v).symm
  have derivative (u v : List (Fin 3)) (i : Fin 6) (hi : i ::ₘ tagWord u v ∈ tagOrder p s) :
      HasCoordinateDerivative i (G (tagWord u v)) (G (i ::ₘ tagWord u v)) := by
    have low : tagWord u v ∈ tagOrder p s :=
      jet.lower (Multiset.le_cons_self _ i) hi
    rw [family jet j0 hi, family jet j0 low]
    exact (jet.hasDerivativesBelow_cutFamily inside hi).step i _ le_rfl
  refine ⟨⟨fun w v _ _ => mem w v, fun w v hw hv => ?_, fun w v hw hv => ?_⟩, ?_,
    fun u v g hu hv loc weak => ?_⟩
  · intro φ hφ hc e
    refine weak_gradient (dir := ContinuousLinearMap.inl ℝ Phys Phys)
      (letter := fun k => letterX k)
      (fun k => Prod.ext (tagX_single_letterX k) (tagY_single_letterX k)) (entry w v)
      (F' := fun k => G (tagWord (k :: w) v)) (fun k => entry (k :: w) v) (fun k => ?_) hφ hc e
    have inS : tagWord (k :: w) v ∈ tagOrder p s := tagWord_mem (by simpa using hw) hv
    rw [tagWord_consX] at inS ⊢
    exact derivative w v _ inS
  · intro φ hφ hc e
    refine weak_gradient (dir := ContinuousLinearMap.inr ℝ Phys Phys)
      (letter := fun k => letterY k)
      (fun k => Prod.ext (tagX_single_letterY k) (tagY_single_letterY k)) (entry w v)
      (F' := fun k => G (tagWord w (k :: v))) (fun k => entry w (k :: v)) (fun k => ?_) hφ hc e
    have inS : tagWord w (k :: v) ∈ tagOrder p s := tagWord_mem hw (by simpa using hv)
    rw [tagWord_consY] at inS ⊢
    exact derivative w v _ inS
  · have each (w v : List (Fin 3)) (hw : w.length ≤ p) (hv : v.length ≤ s) :
        ∫ z, ‖J w v z‖ ^ 2 ≤ (2 ^ (p + s) * M (p + s) * B) ^ 2 := by
      have inS := tagWord_mem hw hv
      have card : (tagWord w v).card ≤ p + s := by
        rw [card_tagWord]
        omega
      have value : ∫ z, ‖J w v z‖ ^ 2 = ‖G (tagWord w v)‖ ^ 2 := by
        have a : ∫ z, ‖J w v z‖ ^ 2 =
            ∫ z, ‖G (tagWord w v) (jointTagCoords.symm z)‖ ^ 2 :=
          integral_congr_ae ((entry w v).mono fun z hz => congrArg (‖·‖ ^ 2) hz)
        have b : ∫ z, ‖G (tagWord w v) (jointTagCoords.symm z)‖ ^ 2 =
            ∫ q, ‖G (tagWord w v) q‖ ^ 2 :=
          jointTagCoords_symm_preserving.integral_comp
            jointTagCoords.symm.toHomeomorph.measurableEmbedding
            (fun q => ‖G (tagWord w v) q‖ ^ 2)
        rw [a, b, ← RadialLift.norm_toLp_sq (Lp.memLp (G (tagWord w v))), Lp.toLp_coeFn]
      have small := norm_cutFamily_le (U := U) (J := j) (φ := χ) inside (a := tagWord w v)
        (hM0 (p + s))
        (fun c hc z => hM (p + s) c ((Multiset.card_le_card hc).trans card) z)
        (fun c hc => bound c (jet.lower hc inS))
      rw [← family jet j0 inS] at small
      have MB : 0 ≤ M (p + s) * B :=
        nonneg_of_mul_nonneg_right ((norm_nonneg _).trans small) (by positivity)
      rw [value]
      refine pow_le_pow_left₀ (norm_nonneg _) (small.trans ?_) 2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two card) MB
    have root : (Real.sqrt (N p s) * (2 ^ (p + s) * M (p + s)) * B) ^ 2 =
        N p s * (2 ^ (p + s) * M (p + s) * B) ^ 2 := by
      rw [mul_assoc, mul_pow, Real.sq_sqrt (N0 p s)]
    rw [root]
    unfold mixedJetNormSq
    simp only [hN, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => ?_
    refine mixedJetIntegral_le J _ i l [] [] fun w v hw hv => each w v ?_ ?_
    · rw [hw]
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    · rw [hv]
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  · have ha := tagWord_mem hu hv
    have e0 := jointTagCoords_preserving.quasiMeasurePreserving.ae (entry u v)
    have e1 := cutFamily_value jet inside (isOpen_tagBall r₀ r₀) one ha
    have e2 := HasWeakDerivative.unique openU (jet.mem _ ha) loc (j0 ▸ jet.weak _ ha) weak
    rw [family jet j0 ha] at e0
    filter_upwards [e0, e1, e2] with q h0 h1 h2 hq
    rw [h0, jointTagCoords.symm_apply_apply, h1 hq, h2 (near_sub hq)]

/-! ## The lift -/

/-- **The radial lift of a local jet.** Near the axes it is the lift of the angular coefficient, and
so are its derivatives in the second tag, its radial derivative and its Laplacian. -/
theorem exists_ball_lift.{u} (d : ℕ) (α : Fin (2 * d + 1)) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀)
    (hr : r₀ < r₁) :
    ∃ χ : ℝ × Phys → ℝ, (∀ t y, 0 ≤ t → t < r₀ → y ∈ ball (0 : Phys) r₀ → χ (t, y) = 1) ∧
      ∃ C : ℕ → ℕ → ℝ, (∀ p s, 0 ≤ C p s) ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (f : Euclid 6 → H),
        ∃ L : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H,
          (∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), L [] [] z =
            χ (‖z.1‖, z.2) • (‖z.1‖⁻¹ ^ d) •
              angCoeff ⟨d, α⟩ (fun x => f (jointTagCoords.symm (x, z.2))) ‖z.1‖) ∧
          (∀ p s B, JetBound (tagBall r₁ r₁) (tagOrder p s) B f →
            IsMixedSobolevJet p s L ∧ mixedJetNormSq L p s ≤ (C p s * B) ^ 2) ∧
          ∀ (B : ℝ) (g : Multiset (Fin 6) → Euclid 6 → H),
            JetBound (tagBall r₁ r₁) (tagOrder 2 2) B f →
            (∀ a ∈ tagOrder 2 2, HasWeakDerivative (tagBall r₁ r₁) a f (g a)) →
            (∀ a ∈ tagOrder 2 2, LocallyL2 (tagBall r₁ r₁) (g a)) →
            ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
              z.1 ∈ ball 0 r₀ → z.2 ∈ ball 0 r₀ →
              let lift (u : Phys → H) : H := (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, α⟩ u ‖z.1‖
              (∀ k, L [] [k, k] z =
                lift fun x => g {letterY k, letterY k} (jointTagCoords.symm (x, z.2))) ∧
              (∀ k, L [] [k] z = lift fun x => g {letterY k} (jointTagCoords.symm (x, z.2))) ∧
              (∑ j, (z.1 j / ‖z.1‖) • L [j] [] z = lift fun x =>
                ∑ k, (x k / ‖x‖) • g {letterX k} (jointTagCoords.symm (x, z.2)) -
                  (d / ‖x‖) • f (jointTagCoords.symm (x, z.2))) ∧
              ∑ j, L [j, j] [] z = lift fun x =>
                ∑ k, g {letterX k, letterX k} (jointTagCoords.symm (x, z.2)) := by
  obtain ⟨χ, η, θ, product, one, C, hC, cut⟩ := exists_ball_jet.{u} hr₀ hr
  obtain ⟨CA, hCA, lifted⟩ := exists_radial_lift.{u} d α
  refine ⟨fun q => η q.1 * θ q.2, fun t y ht0 ht hy => ?_, fun p s => Real.sqrt (CA p s) * C p s,
    fun p s => mul_nonneg (Real.sqrt_nonneg _) (hC p s), ?_⟩
  · set e : Phys := EuclideanSpace.single 0 1 with he
    have ne : ‖t • e‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht0, he, PiLp.norm_single, norm_one, mul_one]
    have mem : jointTagCoords.symm (t • e, y) ∈ tagBall r₀ r₀ := by
      refine ⟨?_, ?_⟩
      · rw [tagX_jointTagCoords_symm, ne]
        exact ht
      · rw [tagY_jointTagCoords_symm]
        exact mem_ball_zero_iff.1 hy
    have val := one _ mem
    rw [product, tagX_jointTagCoords_symm, tagY_jointTagCoords_symm, ne] at val
    exact val
  intro H _ _ _ _ f
  obtain ⟨J, J0, jetJ⟩ := cut f
  obtain ⟨L, value, jets, second, radial, laplacian⟩ := lifted (H := H) J
  refine ⟨L, ?_, fun p s B h => ?_, fun B g h weak loc => ?_⟩
  · filter_upwards [value] with z hz
    rw [hz]
    have e : angCoeff ⟨d, α⟩ (fun x => J [] [] (x, z.2)) ‖z.1‖ = (η ‖z.1‖ * θ z.2) •
        angCoeff ⟨d, α⟩ (fun x => f (jointTagCoords.symm (x, z.2))) ‖z.1‖ := by
      unfold angCoeff
      rw [← integral_smul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      have nσ : ‖‖z.1‖ • (σ : Phys)‖ = ‖z.1‖ := by
        rw [norm_smul, norm_eq_of_mem_sphere σ, mul_one, norm_norm]
      simp only [J0, product, tagX_jointTagCoords_symm,
        tagY_jointTagCoords_symm, nσ]
      exact smul_comm _ _ _
    rw [e]
    exact smul_comm _ _ _
  · obtain ⟨jet, norm, -⟩ := jetJ p s B h
    obtain ⟨jetL, normL⟩ := jets p s jet
    refine ⟨jetL, normL.trans ((mul_le_mul_of_nonneg_left norm (hCA p s)).trans_eq ?_)⟩
    change _ = (Real.sqrt (CA p s) * C p s * B) ^ 2
    rw [mul_assoc, mul_pow (Real.sqrt _), Real.sq_sqrt (hCA p s)]
  · have jet2 (p s : ℕ) (hp : p ≤ 2) (hs : s ≤ 2) : IsMixedSobolevJet p s J :=
      (jetJ p s B (h.mono subset_rfl (isLowerSet_tagOrder p s) (tagOrder_mono hp hs) le_rfl)).1
    have entry (u v : List (Fin 3)) (hu : u.length ≤ 2) (hv : v.length ≤ 2) :
        ∀ᵐ q ∂(volume : Measure (Euclid 6)), q ∈ tagBall r₀ r₀ →
          J u v (jointTagCoords q) = g (tagWord u v) q :=
      (jetJ 2 2 B h).2.2 u v _ hu hv (loc _ (tagWord_mem hu hv)) (weak _ (tagWord_mem hu hv))
    have base : ∀ᵐ q ∂(volume : Measure (Euclid 6)), q ∈ tagBall r₀ r₀ →
        J [] [] (jointTagCoords q) = f q := by
      refine .of_forall fun q hq => ?_
      simp only [J0, jointTagCoords.symm_apply_apply, one q hq, one_smul]
    have second_eq (k : Fin 3) := second 2 [k, k] (jet2 0 2 (by omega) le_rfl) le_rfl
    have radial_eq := radial (jet2 1 0 (by omega) (by omega))
    have lap_eq := laplacian (jet2 2 0 le_rfl (by omega))
    have yy (k : Fin 3) := angCoeff_near (r₀ := r₀) d ⟨d, α⟩ (u := J [] [k, k])
      (w := fun p => g {letterY k, letterY k} (jointTagCoords.symm p)) (by
        filter_upwards [entry [] [k, k] (by simp) le_rfl] with q hq mem
        rw [jointTagCoords.symm_apply_apply]
        exact hq mem)
    have rad := angCoeff_near (r₀ := r₀) d ⟨d, α⟩
      (u := fun p => ∑ k, (p.1 k / ‖p.1‖) • J [k] [] p - (d / ‖p.1‖) • J [] [] p)
      (w := fun p => ∑ k, (p.1 k / ‖p.1‖) • g {letterX k} (jointTagCoords.symm p) -
        (d / ‖p.1‖) • f (jointTagCoords.symm p)) (by
        have first : ∀ᵐ q ∂(volume : Measure (Euclid 6)), ∀ k : Fin 3, q ∈ tagBall r₀ r₀ →
            J [k] [] (jointTagCoords q) = g {letterX k} q :=
          ae_all_iff.2 fun k => entry [k] [] (by simp) (by simp)
        filter_upwards [first, base] with q h1 h2 mem
        simp only [jointTagCoords.symm_apply_apply, h2 mem]
        exact congrArg (· - _) (Finset.sum_congr rfl fun k _ => by rw [h1 k mem]))
    have xx := angCoeff_near (r₀ := r₀) d ⟨d, α⟩ (u := fun p => ∑ k, J [k, k] [] p)
      (w := fun p => ∑ k, g {letterX k, letterX k} (jointTagCoords.symm p)) (by
        have first : ∀ᵐ q ∂(volume : Measure (Euclid 6)), ∀ k : Fin 3, q ∈ tagBall r₀ r₀ →
            J [k, k] [] (jointTagCoords q) = g {letterX k, letterX k} q :=
          ae_all_iff.2 fun k => entry [k, k] [] le_rfl (by simp)
        filter_upwards [first] with q h1 mem
        simp only [jointTagCoords.symm_apply_apply]
        exact Finset.sum_congr rfl fun k _ => h1 k mem)
    have first_eq (k : Fin 3) := second 1 [k] (jet2 0 1 (by omega) (by omega)) le_rfl
    have y1 (k : Fin 3) := angCoeff_near (r₀ := r₀) d ⟨d, α⟩ (u := J [] [k])
      (w := fun p => g {letterY k} (jointTagCoords.symm p)) (by
        filter_upwards [entry [] [k] (by simp) (by simp)] with q hq mem
        rw [jointTagCoords.symm_apply_apply]
        exact hq mem)
    filter_upwards [ae_all_iff.2 second_eq, radial_eq, lap_eq, ae_all_iff.2 yy, rad, xx,
      ae_all_iff.2 first_eq, ae_all_iff.2 y1] with z s1 s2 s3 n1 n2 n3 s4 n4 m1 m2
    intro lift
    refine ⟨fun k => ?_, fun k => ?_, ?_, ?_⟩
    · exact (s1 k).trans (congrArg _ (n1 k m1 m2))
    · exact (s4 k).trans (congrArg _ (n4 k m1 m2))
    · exact s2.trans (congrArg _ (n2 m1 m2))
    · exact s3.trans (congrArg _ (n3 m1 m2))

end LiftRegularity

end ThermalCrystals.Ground

module

public import ThermalCrystals.Ground.LiftDifferenceTranslation
public import ThermalCrystals.Defs

/-!
# Derivatives of a homogeneous function of one variable of a pair

For a smooth function `g` on `ℝ³ \ {0}` that is homogeneous of degree `a`, and a linear map `L`
into `ℝ³`, the partial derivatives of `g ∘ L` of order `k` are bounded by `C ‖L z‖ ^ (a - k)`, and
vanish when one of the coordinate directions lies in the kernel of `L`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

section Letters
variable {n : ℕ}

/-- The derivative along the `i`-th coordinate. -/
private def along (i : Fin n) (f : Euclid n → ℝ) (z : Euclid n) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i (1:ℝ))

/-- Iterated derivative along a word. -/
private def word (l : List (Fin n)) (f : Euclid n → ℝ) : Euclid n → ℝ := l.foldr along f

private theorem word_cons (i : Fin n) (l : List (Fin n)) (f : Euclid n → ℝ) :
    word (i :: l) f = along i (word l f) := rfl

private theorem along_smooth {W : Set (Euclid n)} (openW : IsOpen W) {f : Euclid n → ℝ}
    (smooth : ContDiffOn ℝ ∞ f W) (i : Fin n) : ContDiffOn ℝ ∞ (along i f) W :=
  (smooth.fderiv_of_isOpen openW (by simp)).clm_apply contDiffOn_const

private theorem word_smooth {W : Set (Euclid n)} (openW : IsOpen W) {f : Euclid n → ℝ}
    (smooth : ContDiffOn ℝ ∞ f W) (l : List (Fin n)) : ContDiffOn ℝ ∞ (word l f) W := by
  induction l with
  | nil => exact smooth
  | cons i l ih => exact along_smooth openW ih i

private theorem along_comm {W : Set (Euclid n)} (openW : IsOpen W) {f : Euclid n → ℝ}
    (smooth : ContDiffOn ℝ ∞ f W) (i j : Fin n) {z : Euclid n} (hz : z ∈ W) :
    along i (along j f) z = along j (along i f) z := by
  have at_z := smooth.contDiffAt (openW.mem_nhds hz)
  have second : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (at_z.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have value (a b : Fin n) : along a (along b f) z =
      fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single a (1:ℝ)) (EuclideanSpace.single b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b (1:ℝ))) z
      (EuclideanSpace.single a (1:ℝ)) = _
    rw [fderiv_clm_apply second (differentiableAt_const _), fderiv_fun_const]
    simp
  have symm : IsSymmSndFDerivAt ℝ f z := at_z.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  rw [value, value]
  exact symm.eq _ _

private theorem word_perm {W : Set (Euclid n)} (openW : IsOpen W) {f : Euclid n → ℝ}
    (smooth : ContDiffOn ℝ ∞ f W) {l l' : List (Fin n)} (p : l.Perm l') :
    ∀ z ∈ W, word l f z = word l' f z := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons i _ ih =>
    intro z hz
    have same : word _ f =ᶠ[𝓝 z] word _ f := Filter.mem_of_superset (openW.mem_nhds hz) ih
    simp only [word_cons, along, same.fderiv_eq]
  | swap i j l => exact fun z hz => along_comm openW (word_smooth openW smooth l) j i hz
  | trans _ _ ih ih' => exact fun z hz => (ih z hz).trans (ih' z hz)

/-- Invariance under a translation passes to the derivatives. -/
private theorem word_invariant {f : Euclid n → ℝ} {v : Euclid n} (inv : ∀ z, f (z + v) = f z)
    (l : List (Fin n)) : ∀ z, word l f (z + v) = word l f z := by
  induction l with
  | nil => exact inv
  | cons i l ih =>
    intro z
    have same : (fun y => word l f (y + v)) = word l f := funext ih
    change fderiv ℝ (word l f) (z + v) _ = fderiv ℝ (word l f) z _
    rw [← fderiv_comp_add_right, same]

end Letters

/-- The partial derivatives of `g ∘ L` for a homogeneous function `g`, indexed by multisets of
coordinates. -/
theorem exists_homogeneous_family {n : ℕ} (L : Euclid n →L[ℝ] Phys) {g : Phys → ℝ}
    (smooth : ContDiffOn ℝ (⊤ : ℕ∞) g {0}ᶜ) {a : ℤ}
    (hom : ∀ t : ℝ, 0 < t → ∀ x, x ≠ 0 → g (t • x) = t ^ a * g x) :
    ∃ m : Multiset (Fin n) → Euclid n → ℝ, (∀ z, L z ≠ 0 → m 0 z = g (L z)) ∧
      (∀ c, ContinuousOn (m c) {z | L z ≠ 0}) ∧
      (∀ i c z, L z ≠ 0 →
        HasDerivAt (fun t : ℝ => m c (z + t • EuclideanSpace.single i (1:ℝ))) (m (i ::ₘ c) z) 0) ∧
      (∀ c i, i ∈ c → L (EuclideanSpace.single i (1:ℝ)) = 0 → ∀ z, L z ≠ 0 → m c z = 0) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ c, c.card = k → ∀ z, L z ≠ 0 →
        |m c z| ≤ C * ‖L z‖ ^ (a - k) := by
  classical
  set W : Set (Euclid n) := {z | L z ≠ 0} with hW
  have openW : IsOpen W := isOpen_compl_singleton.preimage L.continuous
  set G : Euclid n → ℝ := fun z => g (L z) with hG
  have Gsmooth : ContDiffOn ℝ ∞ G W :=
    ContDiffOn.comp (g := g) (f := L) (t := {0}ᶜ) smooth L.contDiff.contDiffOn fun z hz => hz
  have diff (l : List (Fin n)) (z : Euclid n) (hz : z ∈ W) : DifferentiableAt ℝ (word l G) z :=
    ((word_smooth openW Gsmooth l).contDiffAt (openW.mem_nhds hz)).differentiableAt (by simp)
  set m : Multiset (Fin n) → Euclid n → ℝ := fun c => word c.toList G with hm
  have perm (c : Multiset (Fin n)) (l : List (Fin n)) (h : (l : Multiset (Fin n)) = c)
      (z : Euclid n) (hz : z ∈ W) : m c z = word l G z :=
    word_perm openW Gsmooth (Multiset.coe_eq_coe.mp (c.coe_toList.trans h.symm)) z hz
  have cons (i : Fin n) (c : Multiset (Fin n)) (z : Euclid n) (hz : z ∈ W) :
      m (i ::ₘ c) z = along i (word c.toList G) z := by
    rw [perm (i ::ₘ c) (i :: c.toList) (by rw [← Multiset.cons_coe, c.coe_toList]) z hz, word_cons]
  -- invariance along the kernel
  have kernel (v : Euclid n) (hv : L v = 0) (l : List (Fin n)) (z : Euclid n) :
      word l G (z + v) = word l G z :=
    word_invariant (fun y => by simp only [hG, map_add, hv, add_zero]) l z
  -- homogeneity
  have homogeneous (l : List (Fin n)) (s : ℝ) (hs : 0 < s) :
      ∀ z ∈ W, word l G (s • z) = s ^ (a - l.length) * word l G z := by
    have scaled (z : Euclid n) (hz : z ∈ W) : s • z ∈ W := by
      change L (s • z) ≠ 0
      rw [map_smul]
      exact smul_ne_zero hs.ne' hz
    induction l with
    | nil =>
      intro z hz
      change g (L (s • z)) = s ^ (a - ((0:ℕ):ℤ)) * g (L z)
      rw [map_smul, Nat.cast_zero, sub_zero]
      exact hom s hs _ hz
    | cons i l ih =>
      intro z hz
      have same : (fun y => word l G (s • y)) =ᶠ[𝓝 z] fun y => s ^ (a - l.length) * word l G y :=
        Filter.mem_of_superset (openW.mem_nhds hz) ih
      have chain : fderiv ℝ (fun y => word l G (s • y)) z = s • fderiv ℝ (word l G) (s • z) := by
        have inner : HasFDerivAt (fun y : Euclid n => s • y)
            (s • ContinuousLinearMap.id ℝ (Euclid n)) z := (hasFDerivAt_id z).const_smul s
        have composed : HasFDerivAt (fun y => word l G (s • y))
            ((fderiv ℝ (word l G) (s • z)).comp (s • ContinuousLinearMap.id ℝ (Euclid n))) z :=
          (diff l _ (scaled z hz)).hasFDerivAt.comp z inner
        rw [composed.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
      have key := congrArg (fun T : Euclid n →L[ℝ] ℝ => T (EuclideanSpace.single i (1:ℝ)))
        (chain.symm.trans (same.fderiv_eq.trans
          (fderiv_const_mul (diff l z hz) (s ^ (a - l.length)))))
      simp only [smul_apply, smul_eq_mul] at key
      change along i (word l G) (s • z) = s ^ (a - ((i :: l).length : ℤ)) * along i (word l G) z
      unfold along
      have power : s ^ (a - l.length) = s * s ^ (a - ((i :: l).length : ℤ)) := by
        rw [mul_comm, ← zpow_add_one₀ hs.ne']
        congr 1
        rw [List.length_cons]
        push_cast
        ring
      rw [power, mul_assoc] at key
      exact mul_left_cancel₀ hs.ne' key
  refine ⟨m, fun z _ => ?_, fun c => (word_smooth openW Gsmooth _).continuousOn,
    fun i c z hz => ?_, fun c i hi vanish z hz => ?_, fun k => ?_⟩
  · simp only [hm, Multiset.toList_zero]
    rfl
  · rw [cons i c z hz]
    exact (diff c.toList z hz).hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i (1:ℝ))
  · obtain ⟨c', rfl⟩ := Multiset.exists_cons_of_mem hi
    rw [cons i c' z hz]
    change fderiv ℝ (word c'.toList G) z (EuclideanSpace.single i (1:ℝ)) = 0
    rw [← (diff c'.toList z hz).lineDeriv_eq_fderiv]
    have constant : (fun t : ℝ => word c'.toList G (z + t • EuclideanSpace.single i (1:ℝ))) =
        fun _ => word c'.toList G z :=
      funext fun t => kernel _ (by rw [map_smul, vanish, smul_zero]) _ z
    unfold lineDeriv
    rw [constant]
    exact deriv_const _ _
  · -- a compact section of the cone
    set V := LinearMap.range (L : Euclid n →ₗ[ℝ] Phys) with hV
    obtain ⟨Q₀, hQ₀⟩ := (L : Euclid n →ₗ[ℝ] Phys).rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    obtain ⟨Q, hQ⟩ := Q₀.exists_extend
    have section_ (y : Phys) (hy : y ∈ V) : L (Q y) = y := by
      have value : Q y = Q₀ ⟨y, hy⟩ := by
        have := LinearMap.congr_fun hQ ⟨y, hy⟩
        simpa using this
      rw [value]
      have := LinearMap.congr_fun hQ₀ ⟨y, hy⟩
      exact congrArg Subtype.val this
    set K : Set (Euclid n) := Q '' (sphere (0 : Phys) 1 ∩ (V : Set Phys)) with hK
    have Kcompact : IsCompact K :=
      ((isCompact_sphere (0 : Phys) 1).inter_right V.isClosed_of_finiteDimensional).image
        Q.continuous_of_finiteDimensional
    have Ksub : K ⊆ W := by
      rintro _ ⟨y, ⟨unit, range⟩, rfl⟩
      change L (Q y) ≠ 0
      rw [section_ y range]
      exact ne_of_mem_sphere unit one_ne_zero
    have each (f : Fin k → Fin n) : ∃ M : ℝ, ∀ w ∈ K, ‖word (List.ofFn f) G w‖ ≤ M :=
      Kcompact.exists_bound_of_continuousOn ((word_smooth openW Gsmooth _).continuousOn.mono Ksub)
    choose M hM using each
    refine ⟨∑ f, |M f|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun c hc z hz => ?_⟩
    have length : c.toList.length = k := by rw [Multiset.length_toList, hc]
    set f : Fin k → Fin n := fun j => c.toList.get (j.cast length.symm) with hf
    have word_f : List.ofFn f = c.toList := by
      refine List.ext_get (by simp [length]) fun j h₁ h₂ => ?_
      simp [hf]
    set s : ℝ := ‖L z‖ with hs
    have spos : 0 < s := norm_pos_iff.mpr hz
    set y : Phys := s⁻¹ • L z with hy
    have yV : y ∈ V := V.smul_mem _ ⟨z, rfl⟩
    have ysphere : y ∈ sphere (0 : Phys) 1 := by
      rw [mem_sphere_zero_iff_norm, hy, norm_smul, norm_inv, Real.norm_of_nonneg spos.le,
        inv_mul_cancel₀ spos.ne']
    have wK : Q y ∈ K := ⟨y, ⟨ysphere, yV⟩, rfl⟩
    have back : L (s • Q y) = L z := by
      rw [map_smul, section_ y yV, hy, smul_inv_smul₀ spos.ne']
    have moved : word c.toList G z = word c.toList G (s • Q y) := by
      have := kernel (z - s • Q y) (by rw [map_sub, back, sub_self]) c.toList (s • Q y)
      rwa [add_sub_cancel] at this
    change |word c.toList G z| ≤ _
    rw [moved, homogeneous _ s spos _ (Ksub wK), length, abs_mul,
      abs_of_pos (zpow_pos spos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_pos spos _).le
    have bound := hM f _ wK
    rw [word_f, Real.norm_eq_abs] at bound
    exact bound.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun f => |M f|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f)))

end ThermalCrystals.Ground.LiftRegularity

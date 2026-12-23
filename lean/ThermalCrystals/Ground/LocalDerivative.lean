module

public import ThermalCrystals.Ground.LocalizedEnergyStep

/-!
# Weak derivatives and difference quotients

If the weak derivative of an `L²` column along one coordinate is square integrable, the difference
quotients converge to it. Smooth cutoffs can be multiplied and differentiated, and
there is one that is one on a given compact set.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff Convolution ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ## Weak derivatives and difference quotients -/

/-- The translate of a cutoff. -/
def Cutoff.shift (a : Euclid n) (φ : Cutoff n) : Cutoff n :=
  ⟨fun x => φ (x - a), φ.contDiff.comp (contDiff_id.sub contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight a), fun _ _ => trivial⟩

theorem Cutoff.shift_apply (a : Euclid n) (φ : Cutoff n) (x : Euclid n) :
    Cutoff.shift a φ x = φ (x - a) := rfl

theorem cutDeriv_apply (i : Fin n) (φ : Cutoff n) (x : Euclid n) :
    cutDeriv i φ x = fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) := rfl

theorem cutDeriv_shift (i : Fin n) (a : Euclid n) (φ : Cutoff n) (x : Euclid n) :
    cutDeriv i (Cutoff.shift a φ) x = cutDeriv i φ (x - a) := by
  rw [cutDeriv_apply, cutDeriv_apply]
  exact congrArg (fun L : Euclid n →L[ℝ] ℝ => L (EuclideanSpace.single i (1:ℝ)))
    (fderiv_comp_sub (f := φ) a)

private theorem testPairing_shift (φ : Cutoff n) (f : Column n H) (a : Euclid n) :
    ∫ x, φ x • translate a f x = ∫ x, Cutoff.shift a φ x • f x := by
  calc _ = ∫ x, (fun z => φ (z - a) • f z) (x + a) := by
        refine integral_congr_ae ?_
        filter_upwards [translate_ae a f] with x hx
        simp [hx]
    _ = _ := integral_add_right_eq_self (μ := (volume : Measure (Euclid n)))
        (fun z => φ (z - a) • f z) a

private theorem hasDerivAt_testPairing {i : Fin n} {u v : Column n H}
    (weak : ∀ φ : Cutoff n, ∫ z, cutDeriv i φ z • u z = -∫ z, φ z • v z) (φ : Cutoff n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, φ x • translate (s • EuclideanSpace.single i (1:ℝ)) u x)
      (∫ x, φ x • translate (t • EuclideanSpace.single i (1:ℝ)) v x) t := by
  set e : Euclid n := EuclideanSpace.single i (1:ℝ)
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)
  let ρ (x : Euclid n) := φ (-x)
  have smooth : ContDiff ℝ ∞ ρ := φ.contDiff.comp contDiff_neg
  have compact : HasCompactSupport ρ := φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
  have localU := (Lp.memLp u).locallyIntegrable (by norm_num : 1 ≤ (2:ℝ≥0∞))
  have deriv := compact.hasFDerivAt_convolution_right L.flip (μ := volume) localU
    (smooth.of_le (by simp)) (t • e)
  have path : HasDerivAt (fun s : ℝ => s • e) e t := by
    simpa using (hasDerivAt_id t).smul_const e
  have read (s : ℝ) : ∫ x, φ x • translate (s • e) u x =
      ((u : Euclid n → H) ⋆[L.flip, volume] ρ) (s • e) := by
    rw [testPairing_shift, convolution_def]
    exact integral_congr_ae (.of_forall fun x => by simp [L, ρ, Cutoff.shift_apply])
  simp_rw [read]
  refine (deriv.comp_hasDerivAt t path).congr_deriv ?_
  have exists_conv := (compact.fderiv ℝ).convolutionExists_right (L.flip.precompR (Euclid n)) localU
    (smooth.continuous_fderiv (by simp)) (t • e)
  rw [testPairing_shift, ← neg_eq_iff_eq_neg.mpr (weak (Cutoff.shift (t • e) φ)), convolution_def,
    ContinuousLinearMap.integral_apply exists_conv.integrable, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have chain : fderiv ℝ ρ (t • e - x) e = -cutDeriv i φ (x - t • e) := by
    have inner : HasFDerivAt (fun y : Euclid n => -y) (-ContinuousLinearMap.id ℝ (Euclid n))
      (t • e - x) := (hasFDerivAt_id _).neg
    change fderiv ℝ (φ ∘ fun y : Euclid n => -y) (t • e - x) e = _
    rw [((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp _ inner).fderiv]
    simp [cutDeriv_apply, e]
  change fderiv ℝ ρ (t • e - x) e • u x = -(cutDeriv i (Cutoff.shift (t • e) φ) x • u x)
  rw [chain, cutDeriv_shift, neg_smul]

/-- An `L²` weak derivative along a coordinate is the limit of the difference quotients. -/
theorem HasCoordinateDerivative.of_weak {i : Fin n} {u v : Column n H}
    (weak : ∀ φ : Cutoff n, ∫ z, cutDeriv i φ z • u z = -∫ z, φ z • v z) :
    HasCoordinateDerivative i u v := by
  set e : Euclid n := EuclideanSpace.single i (1:ℝ)
  let w (t : ℝ) := translate (t • e) v
  have cw : Continuous w := (translate_continuous _).comp (continuous_id.smul continuous_const)
  have integral (h : ℝ) : translate (h • e) u - u = ∫ t in (0:ℝ)..h, w t := by
    apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
      ((Lp.memLp _).locallyIntegrable (by norm_num))
    intro φ hd hc
    let ψ : Cutoff n := ⟨φ, hd, hc, fun _ _ => trivial⟩
    have mem : MemLp φ 2 (volume : Measure (Euclid n)) := hd.continuous.memLp_of_hasCompactSupport hc
    let P := testPairing (H := H) mem
    rw [← testPairing_apply mem, ← testPairing_apply mem]
    change P (translate (h • e) u - u) = P (∫ t in (0:ℝ)..h, w t)
    rw [P.map_sub, ← P.intervalIntegral_comp_comm (cw.intervalIntegrable _ _)]
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
      (f := fun t => P (translate (t • e) u)) (f' := fun t => P (w t))
      (fun t _ => by
        simp only [P, testPairing_apply mem]
        exact hasDerivAt_testPairing weak ψ t)
      ((P.continuous.comp cw).intervalIntegrable _ _)
    simpa only [zero_smul, translate_zero] using ft.symm
  have prim := intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable 0 0)
    cw.stronglyMeasurable.stronglyMeasurableAtFilter cw.continuousAt
  have slope : Tendsto (fun h => slope (fun b => ∫ t in (0:ℝ)..b, w t) 0 h) (𝓝[≠] 0) (𝓝 (w 0)) :=
    prim.tendsto_slope
  simp only [slope_def_module, sub_zero, intervalIntegral.integral_same] at slope
  simp only [← integral, w, zero_smul, translate_zero] at slope
  exact slope

/-! ## Cutoffs -/

/-- The product of two cutoffs. -/
def Cutoff.mul (φ ψ : Cutoff n) : Cutoff n :=
  ⟨fun x => φ x * ψ x, φ.contDiff.mul ψ.contDiff, φ.hasCompactSupport.mul_right,
    fun _ _ => trivial⟩

theorem Cutoff.tsupport_mul_right (φ ψ : Cutoff n) :
    tsupport (⇑(Cutoff.mul φ ψ)) ⊆ tsupport (⇑ψ) :=
  tsupport_mul_subset_right (f := φ) (g := ψ)

theorem cutDeriv_mul (i : Fin n) (φ ψ : Cutoff n) (x : Euclid n) :
    cutDeriv i (Cutoff.mul φ ψ) x = cutDeriv i φ x * ψ x + φ x * cutDeriv i ψ x := by
  have h := ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.mul
    (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [cutDeriv_apply]
  change fderiv ℝ (⇑φ * ⇑ψ) x _ = _
  rw [h]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    cutDeriv_apply]
  ring

theorem tsupport_cutDeriv (i : Fin n) (φ : Cutoff n) : tsupport (⇑(cutDeriv i φ)) ⊆ tsupport (⇑φ) :=
  tsupport_fderiv_apply_subset ℝ _

theorem cutDeriv_comm (i j : Fin n) (φ : Cutoff n) :
    cutDeriv i (cutDeriv j φ) = cutDeriv j (cutDeriv i φ) := by
  have second (k l : Fin n) (x : Euclid n) : cutDeriv k (cutDeriv l φ) x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single k (1:ℝ)) (EuclideanSpace.single l (1:ℝ)) := by
    have d : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((φ.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
    rw [cutDeriv_apply]
    change fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single l (1:ℝ))) x _ = _
    rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
    simp
  refine DFunLike.ext _ _ fun x => ?_
  rw [second, second]
  exact (φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

instance : LeftCommutative (cutDeriv (n := n)) := ⟨cutDeriv_comm⟩

/-- The iterated partial derivative of a cutoff. -/
def cutDerivs (c : Multiset (Fin n)) (φ : Cutoff n) : Cutoff n := c.foldr cutDeriv φ

@[simp] theorem cutDerivs_zero (φ : Cutoff n) : cutDerivs 0 φ = φ := Multiset.foldr_zero _ _

theorem cutDerivs_cons (i : Fin n) (c : Multiset (Fin n)) (φ : Cutoff n) :
    cutDerivs (i ::ₘ c) φ = cutDeriv i (cutDerivs c φ) := Multiset.foldr_cons _ _ _ _

theorem cutDerivs_cons' (i : Fin n) (c : Multiset (Fin n)) (φ : Cutoff n) :
    cutDerivs (i ::ₘ c) φ = cutDerivs c (cutDeriv i φ) := by
  induction c using Multiset.induction_on with
  | empty => rw [cutDerivs_cons, cutDerivs_zero, cutDerivs_zero]
  | cons j c ih => rw [cutDerivs_cons, cutDerivs_cons, cutDeriv_comm, ← cutDerivs_cons, ih,
      cutDerivs_cons]

theorem tsupport_cutDerivs (c : Multiset (Fin n)) (φ : Cutoff n) :
    tsupport (⇑(cutDerivs c φ)) ⊆ tsupport (⇑φ) := by
  induction c using Multiset.induction_on with
  | empty => rw [cutDerivs_zero]
  | cons i c ih => rw [cutDerivs_cons]; exact (tsupport_cutDeriv i _).trans ih

/-- A compact subset of an open set has a cutoff that is one near it. -/
theorem Cutoff.exists_plateau {K U : Set (Euclid n)} (hK : IsCompact K) (hU : IsOpen U)
    (sub : K ⊆ U) : ∃ φ : Cutoff n, tsupport (⇑φ) ⊆ U ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∃ V : Set (Euclid n), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, φ x = 1 := by
  obtain ⟨δ, pos, inside⟩ := hK.exists_cthickening_subset_open hU sub
  obtain ⟨f, smooth, range, zero, one⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n :=
      (⊤ : ℕ∞))
    (s := (thickening δ K)ᶜ) (t := cthickening (δ / 2) K) isOpen_thickening.isClosed_compl
    isClosed_cthickening
    (disjoint_compl_left_iff_subset.mpr (cthickening_subset_thickening' pos (by linarith) K))
  have supp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra h
    exact hx ((zero x).mp fun h' => h (thickening_subset_cthickening _ _ h'))
  refine ⟨⟨f, smooth, hK.cthickening.of_isClosed_subset (isClosed_tsupport f) supp,
    fun _ _ => trivial⟩, supp.trans inside, fun x => range (mem_range_self x),
    thickening (δ / 2) K, isOpen_thickening, self_subset_thickening (by linarith) K, fun x hx =>
      (one x).mp (thickening_subset_cthickening _ _ hx)⟩

end ThermalCrystals.Ground.LiftRegularity

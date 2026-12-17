import ThermalCrystals.Ground.TwoHoleTailWeakLimit
import ThermalCrystals.Ground.GenericAngularEnergy
import ThermalCrystals.Ground.GenericProductChartMultiplier

/-!
# Section conditions pass to weak limits

Weak limits in `L²` preserve weak gradients and form representatives.
`section_of_weakTo_closed` constructs a limit section when the full transverse jet is weakly
closed.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- **Weak closedness of the full transverse jet.** Weakly convergent form coordinates and
bundled transverse derivatives whose terms satisfy the projected memberships have limits that
satisfy them. -/
def AngularEnergyFibre.JetClosed {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {ny : ℕ} (A : AngularEnergyFibre H Q ny) : Prop :=
  ∀ (q : ℕ → Lp Q 2 μ) (q' : Lp Q 2 μ) (d : ℕ → Lp (PiLp 2 (fun _ : Fin ny => H)) 2 μ)
    (d' : Lp (PiLp 2 (fun _ : Fin ny => H)) 2 μ),
    WeakTo q q' → WeakTo d d' →
    (∀ n i, ∀ᵐ x ∂μ, (A.embed (q n x), d n x i) ∈ A.derivativeGraph i) →
    ∀ i, ∀ᵐ x ∂μ, (A.embed (q' x), d' x i) ∈ A.derivativeGraph i

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem WeakTo.inner_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {s : ℕ → V} {v : V}
    (h : WeakTo s v) (f : V) : Tendsto (fun n => ⟪f, s n⟫_ℂ) atTop (𝓝 ⟪f, v⟫_ℂ) := by
  have := (Complex.continuous_conj.tendsto _).comp (h f)
  simpa [Function.comp_def, inner_conj_symm] using this

omit [CompleteSpace H] in
theorem testVec_memLp {ψ : Phys → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (h : H) :
    MemLp (fun x : Phys => (ψ x : ℂ) • h) 2 μ := by
  have hc' : HasCompactSupport (fun x : Phys => (ψ x : ℂ) • h) :=
    (hc.comp_left Complex.ofReal_zero).smul_right (f' := fun _ : Phys => h)
  exact ((Complex.continuous_ofReal.comp hψ).smul continuous_const).memLp_of_hasCompactSupport hc'

/-- The `L²` test vector `ψ ⊗ h` of a continuous compactly supported scalar. -/
def testVec {ψ : Phys → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (h : H) : Lp H 2 μ :=
  (testVec_memLp hψ hc h).toLp _

omit [CompleteSpace H] in
theorem coeFn_testVec {ψ : Phys → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (h : H) :
    ⇑(testVec hψ hc h) =ᵐ[μ] fun x => (ψ x : ℂ) • h := by
  unfold testVec
  exact MemLp.coeFn_toLp _

/-- Pairing a constant with a cut-off integral is an `L²` inner product. -/
theorem inner_integral_smul {ψ : Phys → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (h : H)
    (F : Lp H 2 μ) : ⟪h, ∫ x, ψ x • F x⟫_ℂ = ⟪testVec hψ hc h, F⟫_ℂ := by
  have loc : LocallyIntegrable (fun x => F x) μ := (Lp.memLp F).locallyIntegrable (by norm_num)
  have int : Integrable (fun x => ψ x • F x) μ := loc.integrable_smul_left_of_hasCompactSupport hψ hc
  rw [← integral_inner int h, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testVec hψ hc h] with x hx
  rw [hx, inner_smul_left, ← Complex.coe_smul, inner_smul_right, Complex.conj_ofReal]

/-- **Weak gradients pass to weak limits.** -/
theorem hasHilbertWeakGradient_of_weakTo {f : ℕ → Lp H 2 μ} {f' : Lp H 2 μ} {g : ℕ → Fin 3 → Lp H 2 μ}
    {g' : Fin 3 → Lp H 2 μ} (hf : WeakTo f f') (hg : ∀ a, WeakTo (fun n => g n a) (g' a))
    (weak : ∀ n, HasHilbertWeakGradient (f n) (fun a => g n a)) :
    HasHilbertWeakGradient f' (fun a => g' a) := by
  intro φ hφ hc v
  have hd : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (fun x => fderiv ℝ φ x v) := hc.fderiv_apply (𝕜 := ℝ) v
  have split (F : Fin 3 → Lp H 2 μ) (h : H) :
      ⟪h, -∫ x, φ x • ∑ a, v a • F a x⟫_ℂ = -∑ a, (v a : ℂ) * ⟪testVec hφ.continuous hc h, F a⟫_ℂ := by
    have loc (a : Fin 3) : Integrable (fun x => φ x • F a x) μ :=
      ((Lp.memLp (F a)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have e : (∫ x, φ x • ∑ a, v a • F a x) = ∑ a, (v a : ℂ) • ∫ x, φ x • F a x := by
      simp_rw [Finset.smul_sum]
      have int (a : Fin 3) : Integrable (fun x => φ x • v a • F a x) μ :=
        ((loc a).smul (v a)).congr (Eventually.of_forall fun x => by
          simp only [Pi.smul_apply]; exact smul_comm _ _ _)
      rw [integral_finsetSum _ (fun a _ => int a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← integral_smul]
      congr 1; funext x
      rw [smul_comm, Complex.coe_smul]
    rw [e, inner_neg_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_smul_right, inner_integral_smul hφ.continuous hc h]
  refine ext_inner_left ℂ fun h => ?_
  rw [inner_integral_smul hd hdc h, split]
  have lim1 := hf.inner_left (testVec hd hdc h)
  have lim2 : Tendsto (fun n => -∑ a, (v a : ℂ) * ⟪testVec hφ.continuous hc h, g n a⟫_ℂ) atTop
      (𝓝 (-∑ a, (v a : ℂ) * ⟪testVec hφ.continuous hc h, g' a⟫_ℂ)) :=
    (tendsto_finsetSum _ fun a _ => ((hg a).inner_left _).const_mul _).neg
  refine tendsto_nhds_unique lim1 (lim2.congr fun n => ?_)
  rw [← split, ← inner_integral_smul hd hdc h, weak n φ hφ hc v]

theorem WeakTo.unique {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {s : ℕ → V} {v w : V}
    (h₁ : WeakTo s v) (h₂ : WeakTo s w) : v = w :=
  ext_inner_right ℂ fun f => tendsto_nhds_unique (h₁ f) (h₂ f)

theorem weakTo_const {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v : V) :
    WeakTo (fun _ => v) v := fun _ => tendsto_const_nhds

/-- **The form representative passes to weak limits.** -/
theorem form_coe_of_weakTo {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] H) {form : ℕ → Lp Q 2 μ} {form' : Lp Q 2 μ} {wt : ℕ → Lp H 2 μ} {wt' : Lp H 2 μ}
    (hf : WeakTo form form') (hw : WeakTo wt wt') (coe : ∀ n, ∀ᵐ x ∂μ, E (form n x) = wt n x) :
    ∀ᵐ x ∂μ, E (form' x) = wt' x := by
  let T := E.compLpL 2 μ
  have eq : ∀ n, T (form n) = wt n := fun n => Lp.ext (by
    filter_upwards [E.coeFn_compLpL (form n), coe n] with x h1 h2
    rw [h1, h2])
  have lim : WeakTo (fun n => T (form n)) (T form') := hf.map T
  simp only [eq] at lim
  have e : T form' = wt' := lim.unique hw
  have h : ⇑(T form') =ᵐ[μ] fun a => E (form' a) := E.coeFn_compLpL form'
  rw [e] at h
  filter_upwards [h] with x hx
  exact hx.symm

/-- Bundle finitely many `L²` functions into one `L²(ℓ²)` vector. -/
def bundle {m : ℕ} (g : Fin m → Phys → H) (hg : ∀ j, MemLp (g j) 2 μ) : Lp (PiLp 2 (fun _ : Fin m => H)) 2 μ :=
  (MemLp.of_eval_piLp (f := fun x => WithLp.toLp 2 (fun j => g j x)) (fun j => hg j)).toLp _

theorem bundle_norm_sq {m : ℕ} (g : Fin m → Phys → H) (hg : ∀ j, MemLp (g j) 2 μ) :
    ‖bundle g hg‖^2 = ∫ x, ∑ j, ‖g j x‖^2 := by
  rw [← DifferenceQuotientLimit.integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (MemLp.of_eval_piLp (f := fun x => WithLp.toLp 2 (fun j => g j x))
    (fun j => hg j))] with x hx
  change ‖bundle g hg x‖^2 = _
  rw [show bundle g hg x = WithLp.toLp 2 (fun j => g j x) from hx, PiLp.norm_sq_eq_of_L2]

omit [CompleteSpace H] in
theorem bundle_proj {m : ℕ} (g : Fin m → Phys → H) (hg : ∀ j, MemLp (g j) 2 μ) (j : Fin m) :
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => H) j).compLpL 2 μ (bundle g hg) = (hg j).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [(PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => H) j).coeFn_compLpL (bundle g hg),
    MemLp.coeFn_toLp (MemLp.of_eval_piLp (f := fun x => WithLp.toLp 2 (fun j => g j x)) (fun j => hg j)),
    (hg j).coeFn_toLp] with x h1 h2 h3
  rw [h1, h3]
  change (bundle g hg x) j = g j x
  rw [show bundle g hg x = WithLp.toLp 2 (fun j => g j x) from h2]

theorem lp_norm_sq_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f : Phys → V} (hf : MemLp f 2 μ) : ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← DifferenceQuotientLimit.integral_norm_sq]
  exact integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])

theorem lp_piLp_norm_sq {m : ℕ} (X : Lp (PiLp 2 (fun _ : Fin m => H)) 2 μ) :
    ‖X‖^2 = ∫ x, ∑ j, ‖X x j‖^2 := by
  rw [← DifferenceQuotientLimit.integral_norm_sq]
  exact integral_congr_ae (Eventually.of_forall fun x => PiLp.norm_sq_eq_of_L2 _ _)

omit [CompleteSpace H] in
theorem coeFn_proj {m : ℕ} (X : Lp (PiLp 2 (fun _ : Fin m => H)) 2 μ) (j : Fin m) :
    ⇑((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => H) j).compLpL 2 μ X) =ᵐ[μ] fun x => X x j :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => H) j).coeFn_compLpL X

/-- **A section for a weak limit with a closed full jet.** The three weak limits control
the gradient, transverse and form energies by `K` in total. Hardy bounds the inverse-radius
energy by four times the gradient energy. -/
theorem section_of_weakTo_closed [TopologicalSpace.SeparableSpace H] {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] {ny : ℕ}
    (A : AngularEnergyFibre H Q ny) (hA : A.JetClosed)
    {k : ℕ} {a δ : ℝ} (J : H →L[ℂ] H) (χ : ℝ → ℝ) (u : Lp H 2 μ)
    (bare : MemLp (localizedTail k u J χ) 2 μ)
    (wmem : MemLp (localizedTail k u J (fun r => angularWeight a δ r*χ r)) 2 μ)
    (D : ℕ → AngularEnergySection A k a δ)
    (conv : WeakTo (fun n => (D n).weighted_mem.toLp _) (wmem.toLp _)) {K : ℝ} (hK : ∀ n, (D n).energy ≤ K) :
    ∃ D' : AngularEnergySection A k a δ, D'.u = u ∧ D'.J = J ∧ D'.χ = χ ∧ D'.energy ≤ 5*K := by
  have hFact : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : TopologicalSpace.SeparableSpace (Lp (PiLp 2 (fun _ : Fin 3 => H)) 2 μ) := by
    have : SecondCountableTopology (Lp (PiLp 2 (fun _ : Fin 3 => H)) 2 μ) := Lp.SecondCountableTopology
    infer_instance
  have : TopologicalSpace.SeparableSpace (Lp (PiLp 2 (fun _ : Fin ny => H)) 2 μ) := by
    have : SecondCountableTopology (Lp (PiLp 2 (fun _ : Fin ny => H)) 2 μ) := Lp.SecondCountableTopology
    infer_instance
  have : TopologicalSpace.SeparableSpace (Lp (Q) 2 μ) := by
    have : SecondCountableTopology (Lp (Q) 2 μ) := Lp.SecondCountableTopology
    infer_instance
  have nx (n : ℕ) : 0 ≤ (D n).xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ni (n : ℕ) : 0 ≤ (D n).invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have nyE (n : ℕ) : 0 ≤ (D n).yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nf (n : ℕ) : 0 ≤ (D n).formEnergy := integral_nonneg fun _ => sq_nonneg _
  have bnd (n : ℕ) : (D n).xEnergy+(D n).yEnergy+(D n).formEnergy ≤ K := by
    have := hK n
    change (D n).xEnergy+(D n).invEnergy+(D n).yEnergy+(D n).formEnergy ≤ K at this
    linarith [ni n]
  have hK0 : 0 ≤ K := by linarith [bnd 0, nx 0, nyE 0, nf 0]
  let X := fun n => bundle (D n).dx (D n).dx_mem
  let Y := fun n => bundle (D n).dy (D n).dy_mem
  let F := fun n => (D n).form_mem.toLp _
  have eX (n : ℕ) : ‖X n‖^2 = (D n).xEnergy := bundle_norm_sq _ _
  have eY (n : ℕ) : ‖Y n‖^2 = (D n).yEnergy := bundle_norm_sq _ _
  have eF (n : ℕ) : ‖F n‖^2 = (D n).formEnergy := lp_norm_sq_eq _
  have sq_le {t : ℝ} (ht : 0 ≤ t) (h : t^2 ≤ K) : t ≤ Real.sqrt K := Real.le_sqrt_of_sq_le h
  have bX (n : ℕ) : ‖X n‖ ≤ Real.sqrt K := sq_le (norm_nonneg _) (by rw [eX]; linarith [bnd n, nyE n, nf n])
  have bY (n : ℕ) : ‖Y n‖ ≤ Real.sqrt K := sq_le (norm_nonneg _) (by rw [eY]; linarith [bnd n, nx n, nf n])
  have bF (n : ℕ) : ‖F n‖ ≤ Real.sqrt K := sq_le (norm_nonneg _) (by rw [eF]; linarith [bnd n, nx n, nyE n])
  obtain ⟨X', -, φ₁, hφ₁, hX⟩ := exists_weakTo_subseq X (Real.sqrt K) bX
  obtain ⟨Y', -, φ₂, hφ₂, hY⟩ := exists_weakTo_subseq (Y ∘ φ₁) (Real.sqrt K) (fun n => bY _)
  obtain ⟨F', -, φ₃, hφ₃, hF⟩ := exists_weakTo_subseq (F ∘ φ₁ ∘ φ₂) (Real.sqrt K) (fun n => bF _)
  let ψ := φ₁ ∘ φ₂ ∘ φ₃
  have hψ : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
  have hX' : WeakTo (X ∘ ψ) X' := hX.comp (hφ₂.comp hφ₃)
  have hY' : WeakTo (Y ∘ ψ) Y' := hY.comp hφ₃
  have hF' : WeakTo (F ∘ ψ) F' := hF
  have hW : WeakTo (fun n => (D (ψ n)).weighted_mem.toLp _) (wmem.toLp _) := conv.comp hψ
  have hdx (j : Fin 3) : WeakTo (fun n => ((D (ψ n)).dx_mem j).toLp _)
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => H) j).compLpL 2 μ X') := by
    have := hX'.map ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => H) j).compLpL 2 μ)
    simpa only [Function.comp_apply, X, bundle_proj] using this
  have gradL := hasHilbertWeakGradient_of_weakTo hW hdx (fun n =>
    chartWeakGradient_congr_ae (D (ψ n)).dx_weak ((D (ψ n)).weighted_mem.coeFn_toLp).symm
      (fun j => ((D (ψ n)).dx_mem j).coeFn_toLp.symm))
  have grad : HasHilbertWeakGradient (localizedTail k u J (fun r => angularWeight a δ r*χ r))
      (fun j x => X' x j) :=
    chartWeakGradient_congr_ae gradL wmem.coeFn_toLp (fun j => coeFn_proj X' j)
  have fc : ∀ᵐ x ∂μ, A.embed (F' x) = localizedTail k u J (fun r => angularWeight a δ r*χ r) x := by
    have g := form_coe_of_weakTo A.embed hF' hW (fun n => by
      filter_upwards [(D (ψ n)).form_coe, (D (ψ n)).weighted_mem.coeFn_toLp, (D (ψ n)).form_mem.coeFn_toLp]
        with x h1 h2 h3
      change A.embed (F (ψ n) x) = _
      rw [h2, h3]; exact h1)
    filter_upwards [g, wmem.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have dyw (i : Fin ny) : ∀ᵐ x ∂μ, (localizedTail k u J (fun r => angularWeight a δ r*χ r) x, Y' x i) ∈
      A.derivativeGraph i := by
    have mem : ∀ n i, ∀ᵐ x ∂μ, (A.embed ((F ∘ ψ) n x), (Y ∘ ψ) n x i) ∈ A.derivativeGraph i := by
      intro n i
      have hp := coeFn_proj (Y (ψ n)) i
      have hb : (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin ny => H) i).compLpL 2 μ (Y (ψ n)) =
          ((D (ψ n)).dy_mem i).toLp _ := bundle_proj _ _ i
      rw [hb] at hp
      filter_upwards [(D (ψ n)).dy_weak i, (D (ψ n)).form_coe, (D (ψ n)).form_mem.coeFn_toLp,
        ((D (ψ n)).dy_mem i).coeFn_toLp, hp] with x h1 h2 h3 h4 h5
      simp only [Function.comp_apply]
      change (A.embed (F (ψ n) x), Y (ψ n) x i) ∈ A.derivativeGraph i
      rw [h3, ← h5, h4, h2]
      exact h1
    have g := hA (F ∘ ψ) F' (Y ∘ ψ) Y' hF' hY' mem i
    filter_upwards [g, fc] with x h1 h2
    rw [h2] at h1; exact h1
  let D' : AngularEnergySection A k a δ := {
    u := u, J := J, χ := χ, dx := fun j x => X' x j, dy := fun i x => Y' x i, formRep := fun x => F' x
    bare_mem := bare
    weighted_mem := wmem
    dx_mem := (Lp.memLp X').eval_piLp
    dy_mem := (Lp.memLp Y').eval_piLp
    form_mem := Lp.memLp F'
    dx_weak := grad
    dy_weak := dyw
    form_coe := fc }
  refine ⟨D', rfl, rfl, rfl, ?_⟩
  have lsc := weakTo_sq_le₄ hX' hY' hF' (weakTo_const (0 : ℂ)) hK0 (fun n => by
    simp only [Function.comp_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [eX, eY, eF]; exact bnd _)
  have ex : D'.xEnergy = ‖X'‖^2 := (lp_piLp_norm_sq X').symm
  have ey : D'.yEnergy = ‖Y'‖^2 := (lp_piLp_norm_sq Y').symm
  have ef : D'.formEnergy = ‖F'‖^2 := (DifferenceQuotientLimit.integral_norm_sq F')
  have hardy := D'.hardy
  have hinv : D'.invEnergy ≤ 4*D'.xEnergy := by
    have nI : 0 ≤ D'.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hk : (1:ℝ)/4 ≤ ((k:ℝ)+1/2)^2 := by nlinarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    nlinarith
  change D'.xEnergy+D'.invEnergy+D'.yEnergy+D'.formEnergy ≤ 5*K
  rw [ex, ey, ef] at *
  have n0 : 0 ≤ ‖X'‖^2 := sq_nonneg _
  have n1 : 0 ≤ ‖Y'‖^2 := sq_nonneg _
  have n2 : 0 ≤ ‖F'‖^2 := sq_nonneg _
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at lsc
  linarith

end ThermalCrystals.Ground.ColumnEngine

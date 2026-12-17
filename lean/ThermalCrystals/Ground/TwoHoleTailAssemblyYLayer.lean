import ThermalCrystals.Ground.TwoHoleTailAssemblyXLayer
import ThermalCrystals.Ground.TwoHoleTailYWordStep

/-!
# The y-layer of the 2B engine at one step (2B.T, item 8, y-stages)

For a fixed y-letter and step, the quotient family `C` satisfies the original row with the
y-sources of the root family `Cr` (`yquotient_word_row`) and a paid drift correction. `YPadData`
collects the per-pad hypotheses; these are the item-9 debts in their recorded shapes.
`yword_pad_assembly` runs the engine `word_pad_engine` over the quotient x-indices. The extra row
source of the word step is the y-sources plus the correction: `ySource_bound` and the correction
bound give its constant, and the y-sources' masked masses and the correction masses are cited
against a cap `M`. The bound does not depend on the step, so it is uniform along `h_k → 0`
(route B).
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

/-- **Per-pad data of the y-layer at one step.** `C` is the quotient family (y-letter and step
fixed), `Cr` the root family; the fields are the hypotheses of the word step at every pad
`j ≤ top`: the quotient word rows with the y-sources of `Cr`, the jets of `F₀` (constant `C₀`)
and of the y-difference form `Gy` (constant `Cy`), the split `Gy = frozen + S + P` (constant `Cq`),
and the shifted-mask identities for `J₂`. -/
structure YPadData {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (G : AngularChartDomain F Q H n) {Ncol : ℕ} (Cr C : ConormalChartColumns G.kinetic Ncol)
    (K₂ top : ℕ) (Zmax ζmax κmax σmax C₁ C₂ C₀ Cy Cq Md Rb B c : ℝ) where
  Z : ℝ
  ζ : ℝ
  κ : ℝ
  hZ : 0 ≤ Z ∧ Z ≤ Zmax
  hζ : 0 ≤ ζ ∧ ζ ≤ ζmax
  hκ : 0 ≤ κ ∧ κ ≤ κmax
  norming : ∀ f, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i, ‖G.dy i f‖^2
  J : ℕ → G.Mask
  vel : ∀ j, (J j).Velocity
  U : ℕ → Set Phys
  O : ℕ → Set Phys
  radius : ℕ → ℝ
  χ : ℕ → ℝ → ℝ
  m : ℕ → ℕ → ℕ
  σ : ℕ → ℕ → ℝ
  A : ∀ j k, k ≤ K₂ → (J j).ChartForm (O j) k (m j k) (σ j k) C₁ C₂
  F₀ : ∀ j, ConormalChartForm F (U j)
  Gy : ∀ j, ConormalChartForm F (U j)
  frozen : ℕ → (F →L⋆[ℂ] F →L[ℂ] ℂ)
  S : ∀ j k, k ≤ K₂ → AngularChartIncrement F (O j) k Cq
  P : ∀ j k, k ≤ K₂ → AngularChartIncrement F (O j) k Cq
  J₂ : ℕ → (F →L[ℂ] F)
  openU : ∀ j, IsOpen (U j)
  geom : ∀ j ≤ top, IsOpen (O j) ∧ Convex ℝ (O j) ∧ O j ⊆ U j ∧ (∀ x ∈ U j, ‖x‖ ≤ Rb) ∧
    0 ≤ radius j ∧ radius j ≤ Rb ∧ closedBall (0:Phys) (radius j) ⊆ O j
  σ_le : ∀ j ≤ top, ∀ k ≤ K₂, 0 ≤ σ j k ∧ σ j k ≤ σmax
  same : ∀ j ≤ top, ∀ k (hk : k ≤ K₂), ∀ x ∈ O j, (F₀ j).val x = (A j k hk).full x
  jets : ∀ j ≤ top, ∀ i, 1 ≤ i → i ≤ K₂ → ∀ x ∈ O j, ∀ f h,
    ‖iteratedFDeriv ℝ i (fun y => (F₀ j).val y f h) x‖ ≤ C₀ * ‖f‖ * ‖h‖
  comm : ∀ j ≤ top, ∀ f h, ∃ c : ℂ, ∀ x ∈ O j,
    (F₀ j).val x ((J j).full ((J j).full f)) h = (F₀ j).val x ((J j).full f) ((J j).full h) + c
  gjets : ∀ j ≤ top, ∀ i, 1 ≤ i → i ≤ K₂ → ∀ x ∈ O j, ∀ f h,
    ‖iteratedFDeriv ℝ i (fun y => (Gy j).val y f h) x‖ ≤ Cy * ‖f‖ * ‖h‖
  hfr : ∀ j ≤ top, ∀ f h, ‖frozen j f h‖ ≤ Cq * ‖f‖ * ‖h‖
  split : ∀ j ≤ top, ∀ k (hk : k ≤ K₂), ∀ x ∈ O j, (Gy j).val x = frozen j + ((S j k hk).val x + (P j k hk).val x)
  hJ₂ : ∀ j ≤ top, ∀ f h, frozen j ((J j).full ((J j).full f)) h = frozen j ((J j).full f) (J₂ j h)
  hJ₂' : ∀ j ≤ top, ∀ k (hk : k ≤ K₂), ∀ x ∈ O j, ∀ f h,
    ((S j k hk).val x + (P j k hk).val x) ((J j).full ((J j).full f)) h =
    ((S j k hk).val x + (P j k hk).val x) ((J j).full f) (J₂ j h)
  smooth : ∀ j ≤ top, ContDiff ℝ ∞ (fun x : Phys => χ j ‖x‖)
  compact : ∀ j ≤ top, HasCompactSupport (fun x : Phys => χ j ‖x‖)
  vanish : ∀ j ≤ top, ∀ r > radius j, χ j r = 0
  diff : ∀ j ≤ top, ∀ r > 0, DifferentiableAt ℝ (χ j) r
  meas : ∀ j ≤ top, Measurable (χ j)
  nonneg : ∀ j ≤ top, ∀ r, 0 ≤ χ j r
  supp : ∀ j ≤ top, ∀ r, χ j r ≠ 0 → r ≤ 1
  nest : ∀ j ≤ top, ∀ r, |χ j r| ≤ χ (j+1) r
  cut_der : ∀ j ≤ top, ∀ x i, |fderiv ℝ (fun z : Phys => χ j ‖z‖) x (EuclideanSpace.single i 1)| ≤ c * χ (j+1) ‖x‖
  dom_form : ∀ j ≤ top, ∀ k (hk : k ≤ K₂) f, (∑ i, ‖(A j k hk).derivative i f‖^2) ≤ B * ‖(J (j+1)).value (G.embed f)‖^2
  dom_der : ∀ j ≤ top, ∀ i h, ‖(J j).derivative i h‖^2 ≤ B * ‖(J (j+1)).value h‖^2
  dom_val : ∀ j ≤ top, ∀ h, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2
  corr : ℕ → List ConormalGenerator → (ProductChartGraph 3 F H →L⋆[ℂ] ℂ)
  Yd : ℕ → List ConormalGenerator → ℕ → ℝ → ℝ → ℝ
  Yd_nonneg : ∀ j word k a δ, 0 ≤ Yd j word k a δ
  corr_bound : ∀ j ≤ top, ∀ (word : List ConormalGenerator) (k : ℕ) (a δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ t : ProductChartGraph 3 F H,
    t ∈ productChartCore G.kinetic (O j) (fun f => f ∈ Set.range ((J j).full.comp (J j).full)) →
    (⇑t.1 =ᵐ[volume] fun x => (angularWeight a δ ‖x‖ * χ j ‖x‖)^2 •
      (J j).full ((J j).full (angularTail k (C.column word) x))) →
    ‖corr j word t‖ ≤ Md * Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * χ j ‖x‖) •
      (J j).full (angularTail k (C.column word) x)‖^2) * Real.sqrt (Yd j word k a δ)
  row : ∀ j ≤ top, ∀ word : List ConormalGenerator, word.length < Ncol →
    ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ U j → ∀ f,
    tagFormRow G.kinetic Z ((F₀ j).addConstant (openU j)
      (angularTransverseForm G.kinetic G.dy (vel j).derivative ζ κ)).val (C.column word) φ
        ((J j).full ((J j).full f)) =
      ((conormalWordSources word).map (fun s => C.term (F₀ j) Z s φ ((J j).full ((J j).full f)))).sum +
        ((ySources word).map (fun s => Cr.term (Gy j) Z s φ ((J j).full ((J j).full f)))).sum +
        corr j word (realChartTensor G.kinetic hs hc ((J j).full ((J j).full f)))

namespace YPadData

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
  {G : AngularChartDomain F Q H n} {Ncol : ℕ} {Cr C : ConormalChartColumns G.kinetic Ncol}
  {K₂ top : ℕ} {Zmax ζmax κmax σmax C₁ C₂ C₀ Cy Cq Md Rb B c : ℝ}
  (P : YPadData G Cr C K₂ top Zmax ζmax κmax σmax C₁ C₂ C₀ Cy Cq Md Rb B c)

/-- The per-pad section set of an x-index of the quotient family. -/
def xSet (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : Set ℝ :=
  C.stageSet P.J P.χ ε δ w st j

/-- The per-pad energy of an x-index of the quotient family. -/
def xEnergy (ε δ : ℝ) (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ) : ℝ :=
  C.stageEnergy P.J P.χ ε δ w st j

end YPadData

set_option maxHeartbeats 1600000 in
/-- **The y-layer of the 2B engine at one step.** Uniform bounds on the per-pad energies of the
quotient family: the constant does not depend on the step (which enters only through `C`), on `δ`,
the chart or the pads. The y-layer is the engine whose extra row source is the y-sources of the
root family plus the drift correction; the cap `M` pays the quotient root column (the plain-shift
bridge) and bounds the y-sources' masked masses and the correction masses. -/
theorem yword_pad_assembly (n j₀ m₀ N K₂ : ℕ) {ε Zmax ζmax κmax σmax C₁ C₂ C₀ Cy Cq Md Rb B c : ℝ}
    (hε : 0 < ε) (he : ε < 1/4)
    (hZmax : 0≤Zmax) (hζmax : 0≤ζmax) (hκmax : 0≤κmax) (hσmax : 0≤σmax) (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    (hC₀ : 0 ≤ C₀) (hCy : 0 ≤ Cy) (hCq : 0 ≤ Cq) (hMd : 0 ≤ Md) (hK₂ : m₀ + 2 + j₀ ≤ K₂) (hB : 0≤B) (hc : 0 ≤ c) (hRb : 0≤Rb) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      (G : AngularChartDomain F Q H n) {Ncol : ℕ} (Cr C : ConormalChartColumns G.kinetic Ncol), j₀ < Ncol →
      ∀ (P : YPadData G Cr C K₂ (2*N+4) Zmax ζmax κmax σmax C₁ C₂ C₀ Cy Cq Md Rb B c) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ (M : ℝ), 0 ≤ M →
      (∀ j ≤ 2*N+2, Pays (fun r => P.χ (j+1) r * angularWeight 0 δ r) (P.J (j+1)).value
        (angularTail 0 (G.kinetic.compLp (C.column []))) M) →
      (∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage), w.length ≤ j₀ → st.slot ≤ m₀ + 2 →
        ∀ s ∈ ySources w,
        ConormalChartColumns.yMass (P.J₂ j) (P.χ j) (st.lemA ε) δ ε st.lemK (Cr.column s.column) ≤ M) →
      (∀ j ≤ 2*N+2, ∀ (w : List ConormalGenerator) (st : ConormalStage), w.length ≤ j₀ → st.slot ≤ m₀ + 2 →
        P.Yd j w st.lemK (st.lemA ε) δ ≤ M) →
      ∀ (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ), w.length ≤ j₀ → st.slot ≤ m₀ + 2 →
        j + 2 * (ConormalIndex.mk w [] st).rank m₀ ≤ 2 * (N + 1) →
        (P.xSet ε δ w st j).Nonempty ∧
          P.xEnergy ε δ w st j ≤ padBound K M ((ConormalIndex.mk w [] st).rank m₀) := by
  have hcX : 0 ≤ 2 + 6 * (c^2 * B) := by positivity
  -- the constant of the extra source: y-sources and correction
  have hMy0 : ∀ (w : List ConormalGenerator) (k : ℕ),
      0 ≤ ((ySources w).map (ConormalChartColumns.ySourceConst k Rb)).sum*(Cy+Cq) := fun w k =>
    mul_nonneg (List.sum_nonneg (by
      simp only [List.mem_map]
      rintro _ ⟨s,_,rfl⟩
      exact ConormalChartColumns.ySourceConst_nonneg k hRb s)) (add_nonneg hCy hCq)
  have hMx : ∀ (w : List ConormalGenerator) (k : ℕ),
      0 ≤ ((ySources w).map (ConormalChartColumns.ySourceConst k Rb)).sum*(Cy+Cq)+Md := fun w k =>
    add_nonneg (hMy0 w k) hMd
  obtain ⟨Ktot, hKtot, hK⟩ := uniform_slot_constant j₀ m₀ fun w st =>
    ConormalChartColumns.slot_step n w st.lemK (stage_hyps st hε he).1 (stage_hyps st hε he).2.1 hε.le he
      (stage_hyps st hε he).2.2 hZmax hζmax hκmax hσmax hc₁ hc₂ (c := c) hB hRb hC₀ (hMx w st.lemK) hcX
      (cE := (((ySources w).length : ℝ) + 1) * (2 + 6 * (c^2 * B))) (by positivity)
  refine ⟨Ktot, hKtot, ?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ G Ncol Cr C hN P δ hδ hδ1 M hM cap ycap dcap w st j hw hst hj
  refine word_pad_engine G C P.J P.χ j₀ m₀ N hN P.smooth P.compact P.meas P.nonneg P.supp P.cut_der P.dom_val
    hε he hδ hB hc hKtot hM cap ?_ w st j hw hst hj
  intro w st j hw hst hj Y hY hMY payT low src
  obtain ⟨K, hKle, step⟩ := hK w st hw hst
  have hjt : j ≤ 2*N+4 := by omega
  have g := P.geom j hjt
  have hKk : max st.lemK 1 + w.length ≤ K₂ := by have := lemK_le_slot st; omega
  have hkK : st.lemK ≤ K₂ := by omega
  have hYc : Y ≤ (2 + 6 * (c^2 * B)) * Y := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 6 * (c^2 * B)) hY]
  have hcX1 : M ≤ (2 + 6 * (c^2 * B)) * Y := hMY.trans hYc
  -- the extra source: the y-sources of the root family plus the correction
  obtain ⟨Ly, hLg, hLt⟩ := ConormalChartColumns.ySource_graph Cr (P.openU j) g.2.2.2.1 (P.Gy j) P.Z w (by omega)
  set a := st.lemA ε
  set k := st.lemK
  set Yy := ((ySources w).map (fun s => ConormalChartColumns.yMass (P.J₂ j) (P.χ j) a δ ε k (Cr.column s.column))).sum
  set My := ((ySources w).map (ConormalChartColumns.ySourceConst k Rb)).sum*(Cy+Cq)
  have hYy : 0 ≤ Yy := List.sum_nonneg (by
    simp only [List.mem_map]
    rintro _ ⟨s,_,rfl⟩
    exact ConormalChartColumns.yMass_nonneg _ _ _ _ _ _ _)
  have hYd := P.Yd_nonneg j w k a δ
  have zeroO : (0:Phys) ∈ P.O j := g.2.2.2.2.2.2 (mem_closedBall_self g.2.2.2.2.1)
  have ballO' : ∀ x ∈ P.O j, ‖x‖ ≤ Rb := fun x hx => g.2.2.2.1 x (g.2.2.1 hx)
  have hχmem : MemLp (fun x : Phys => P.χ j ‖x‖) ⊤ (volume : Measure Phys) :=
    (P.smooth j hjt).continuous.memLp_top_of_hasCompactSupport (P.compact j hjt) volume
  have bound : ∀ t : ProductChartGraph 3 F H,
      t ∈ productChartCore G.kinetic (P.O j) (fun f => f ∈ Set.range ((P.J j).full.comp (P.J j).full)) →
      (⇑t.1 =ᵐ[volume] fun x => (angularWeight a δ ‖x‖ * P.χ j ‖x‖)^2 •
        (P.J j).full ((P.J j).full (angularTail k (C.column w) x))) →
      ‖(Ly + P.corr j w) t‖ ≤ (My + Md) * Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * P.χ j ‖x‖) •
        (P.J j).full (angularTail k (C.column w) x)‖^2) * Real.sqrt (Yy + P.Yd j w k a δ) := by
    intro t tcore ttest
    have off : ∀ᵐ x ∂(volume : Measure Phys), x ∉ P.U j → t.1 x = 0 := by
      filter_upwards [ttest] with x hx out
      have hrx : P.radius j < ‖x‖ :=
        lt_of_not_ge fun h => out (g.2.2.1 (g.2.2.2.2.2.2 (mem_closedBall_zero_iff.mpr h)))
      rw [hx, P.vanish j hjt _ hrx]
      simp
    have b1 : ‖Ly t‖ ≤ My * Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * P.χ j ‖x‖) •
        (P.J j).full (angularTail k (C.column w) x)‖^2) * Real.sqrt Yy := by
      rw [hLg t off]
      exact ConormalChartColumns.ySource_bound w k hRb G.kinetic Cr g.1 g.2.1 g.2.2.1 zeroO ballO'
        g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2 (P.Gy j) P.Z hCy hCq
        (fun i h1 h2 x hx f h => P.gjets j hjt i h1 (h2.trans hKk) x hx f h) (P.frozen j) (P.hfr j hjt)
        (P.S j k hkK) (P.P j k hkK) (P.split j hjt k hkK) (P.J j).full (P.J₂ j) (P.hJ₂ j hjt)
        (P.hJ₂' j hjt k hkK) (stage_hyps st hε he).1 he hδ (stage_hyps st hε he).2.2 (P.χ j) hχmem
        (P.vanish j hjt) (C.column w) t ttest
    have b2 := P.corr_bound j hjt w k a δ hδ hδ1 t tcore ttest
    set m := Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * P.χ j ‖x‖) •
      (P.J j).full (angularTail k (C.column w) x)‖^2)
    have s1 : Real.sqrt Yy ≤ Real.sqrt (Yy + P.Yd j w k a δ) := Real.sqrt_le_sqrt (by linarith)
    have s2 : Real.sqrt (P.Yd j w k a δ) ≤ Real.sqrt (Yy + P.Yd j w k a δ) := Real.sqrt_le_sqrt (by linarith)
    have hMy : 0 ≤ My := hMy0 w k
    calc ‖(Ly + P.corr j w) t‖ ≤ ‖Ly t‖ + ‖P.corr j w t‖ := by
          rw [ContinuousLinearMap.add_apply]; exact norm_add_le _ _
      _ ≤ My*m*Real.sqrt Yy + Md*m*Real.sqrt (P.Yd j w k a δ) := add_le_add b1 b2
      _ ≤ My*m*Real.sqrt (Yy + P.Yd j w k a δ) + Md*m*Real.sqrt (Yy + P.Yd j w k a δ) := by gcongr
      _ = (My+Md)*m*Real.sqrt (Yy + P.Yd j w k a δ) := by ring
  have hYx : Yy + P.Yd j w k a δ ≤ (((ySources w).length : ℝ) + 1) * (2 + 6 * (c^2 * B)) * Y := by
    have h1 : Yy ≤ (ySources w).length * M := by
      have := List.sum_le_length_nsmul _ M (by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact ycap j hj w st hw hst s hs)
      simpa [Yy, nsmul_eq_mul] using this
    have h2 : P.Yd j w k a δ ≤ M := dcap j hj w st hw hst
    have h3 : (((ySources w).length : ℝ) + 1) * M ≤ (((ySources w).length : ℝ) + 1) * ((2 + 6 * (c^2 * B)) * Y) :=
      mul_le_mul_of_nonneg_left hcX1 (by positivity)
    nlinarith
  obtain ⟨ne, bnd⟩ := step P.hZ.1 P.hZ.2 P.hζ.1 P.hζ.2 P.hκ.1 P.hκ.2 (P.σ_le j hjt k hkK).1
    (P.σ_le j hjt k hkK).2 G (P.J j) (P.vel j) P.norming (P.openU j) g.1 g.2.1 g.2.2.1 g.2.2.2.1
    g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2 (P.A j k hkK) (P.F₀ j)
    (fun x hx => P.same j hjt k hkK x hx)
    (fun i h1 h2 x hx f h => P.jets j hjt i h1 (h2.trans hKk) x hx f h) (P.comm j hjt) (P.χ j)
    (P.smooth j hjt) (P.compact j hjt) (P.vanish j hjt) (P.diff j hjt) (P.meas j hjt) C (by omega)
    (Ly + P.corr j w)
    (fun φ hs hc hu f => (P.row j hjt w (by omega) φ hs hc hu f).trans (by
      simp only [ContinuousLinearMap.add_apply]; rw [hLt φ hs hc hu _]; ring))
    hδ hδ1 (add_nonneg hYy hYd) bound (P.J (j+1)).value (P.χ (j+1)) (P.nest j hjt) (P.supp j hjt)
    (P.dom_form j hjt k hkK) (P.dom_der j hjt) (P.dom_val j hjt) (P.cut_der j hjt) Y hY hYx payT low src
  exact ⟨ne, bnd.trans (mul_le_mul_of_nonneg_right hKle (by linarith))⟩

end ThermalCrystals.Ground.ColumnEngine

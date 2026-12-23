module

public import ThermalCrystals.Ground.ColumnRellich
public import ThermalCrystals.Ground.GroundVariational
public import ThermalCrystals.Ground.SpectatorForm
public import ThermalCrystals.CountCalibratedTrialEnergy

/-! # Selecting one spectator and inserting an orbital

Let a form on antisymmetric vectors be nonnegative for almost every position of one
selected particle. Insert a normalized orbital whose support is disjoint from the
supports of the other particles. The form then stays nonnegative on vectors that are
antisymmetric only in the particles that are not selected, and the kinetic energy of
the selected particle does not enter.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Spectator


variable {S : Lattice} {N n m : ℕ}

/-- The inner product of two vectors is the integral of the inner products of their slices. -/
theorem inner_tagSlice (hN : N = n + 1) (u v : SpaceSpinL2 S N) :
    Integrable (fun p => inner ℂ (tagSlice S hN u p) (tagSlice S hN v p)) (spaceSpinMeasure S) ∧
      ∫ p, inner ℂ (tagSlice S hN u p) (tagSlice S hN v p) ∂spaceSpinMeasure S = inner ℂ u v := by
  have hu : MemLp (fun w => u (tagJoin hN w)) 2
      ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) :=
    (Lp.memLp u).comp_measurePreserving (measurePreserving_tagJoin S hN)
  have hv : MemLp (fun w => v (tagJoin hN w)) 2
      ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) :=
    (Lp.memLp v).comp_measurePreserving (measurePreserving_tagJoin S hN)
  have hi : Integrable (fun w : (Cell × Fin 2) × (Fin n → Cell × Fin 2) =>
      conj (u (tagJoin hN w)) * v (tagJoin hN w))
      ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) := hu.star.integrable_mul hv
  have slice : ∀ᵐ p ∂spaceSpinMeasure S,
      ∫ q, conj (u (tagJoin hN (p, q))) * v (tagJoin hN (p, q)) ∂fermionConfigMeasure S n =
        inner ℂ (tagSlice S hN u p) (tagSlice S hN v p) := by
    filter_upwards [ae_memLp_sliceFun S hN u, ae_memLp_sliceFun S hN v] with p hu hv
    have eu : ⇑(tagSlice S hN u p) =ᵐ[fermionConfigMeasure S n]
      fun q => u (tagJoin hN (p, q)) := coeFn_curryL2 hu
    have ev : ⇑(tagSlice S hN v p) =ᵐ[fermionConfigMeasure S n]
      fun q => v (tagJoin hN (p, q)) := coeFn_curryL2 hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [eu, ev] with q h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  refine ⟨hi.integral_prod_left.congr slice, ?_⟩
  rw [← integral_congr_ae slice, ← integral_prod _ hi,
    (measurePreserving_tagJoin S hN).integral_comp' (fun c => conj (u c) * v c), L2.inner_def]
  simp only [RCLike.inner_apply, mul_comm]

/-- **Insertion.** A form that is nonnegative on antisymmetric vectors is nonnegative on
the labelled product of an orbital and an antisymmetric vector with disjoint supports. -/
theorem inserted_form_nonneg {V : SectorConfig (m + 1) → ℝ}
    (hV : ∀ σ : Equiv.Perm (Fin (m + 1)), ∀ᵐ x ∂fermionConfigMeasure S (m + 1), V (x ∘ σ) = V x)
    (lower : ∀ w ∈ FermionSpace S (m + 1), ∀ hw : sectorMemH2 S w,
      Integrable (fun q => V q * ‖w q‖ ^ 2) (fermionConfigMeasure S (m + 1)) →
      0 ≤ (inner ℂ w (sectorKinOp S w hw)).re +
        ∫ q, V q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S (m + 1))
    (f : OneMode S) (hf : sectorMemH2 S (oneElectron S f)) (hf1 : ‖f‖ = 1)
    {C : Set (Cell × Fin 2)} (hfC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → f p = 0)
    (hKC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → kineticOrbital S f hf p = 0)
    (u : SpaceSpinL2 S m) (hu : u ∈ FermionSpace S m) (hu2 : sectorMemH2 S u)
    (huC : ∀ᵐ q ∂fermionConfigMeasure S m, (∃ r, q r ∈ C) → u q = 0)
    (Y : SpaceSpinL2 S (m + 1))
    (hY : Y =ᵐ[fermionConfigMeasure S (m + 1)] fun q => (V q : ℂ) * insertMode S m f u q) :
    0 ≤ (inner ℂ f (kineticOrbital S f hf)).re * ‖u‖ ^ 2 + (inner ℂ u (sectorKinOp S u hu2)).re +
      (inner ℂ (insertMode S m f u) Y).re := by
  let Ψ := insertMode S m f u
  let P := (FermionSpace S (m + 1)).orthogonalProjectionOnto
  let Φ : SpaceSpinL2 S (m + 1) := (P Ψ : SpaceSpinL2 S (m + 1))
  obtain ⟨hΨ2, hKΨ⟩ := insertMode_graph S f hf u hu2
  obtain ⟨hΦ2, hKΦ⟩ := fermionProjection_graph S Ψ hΨ2
  have hhead : QuasiMeasurePreserving (fun q : SectorConfig (m + 1) => q 0)
      (fermionConfigMeasure S (m + 1)) (spaceSpinMeasure S) :=
    Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  have hKΨC : ∀ᵐ x ∂fermionConfigMeasure S (m + 1), x 0 ∉ C → sectorKinOp S Ψ hΨ2 x = 0 := by
    rw [hKΨ]
    filter_upwards [Lp.coeFn_add (insertMode S m (kineticOrbital S f hf) u)
        (insertMode S m f (sectorKinOp S u hu2)),
      insertMode_ae S (kineticOrbital S f hf) u, insertMode_ae S f (sectorKinOp S u hu2),
      hhead.ae hfC, hhead.ae hKC] with x h0 h1 h2 h3 h4 hx0
    rw [h0, Pi.add_apply, h1, h2, h3 hx0, h4 hx0, zero_mul, zero_mul, add_zero]
  have hYC : ∀ᵐ x ∂fermionConfigMeasure S (m + 1), x 0 ∉ C → Y x = 0 := by
    filter_upwards [hY, insertMode_ae S f u, hhead.ae hfC] with x h1 h2 h3 hx0
    rw [h1, h2, h3 hx0, zero_mul, mul_zero]
  let H : SpaceSpinL2 S (m + 1) :=
    (P (sectorKinOp S Ψ hΨ2) : SpaceSpinL2 S (m + 1)) + (P Y : SpaceSpinL2 S (m + 1))
  have hH : ∀ᵐ x ∂fermionConfigMeasure S (m + 1),
      H x = sectorKinOp S Φ hΦ2 x + (V x : ℂ) * Φ x := by
    filter_upwards [Lp.coeFn_add (P (sectorKinOp S Ψ hΨ2) : SpaceSpinL2 S (m + 1))
        (P Y : SpaceSpinL2 S (m + 1)), projection_mul_ae V hV Ψ Y hY] with x h1 h2
    rw [h1, Pi.add_apply, h2, hKΦ]
  obtain ⟨int, split⟩ := graph_form_split V Φ H hΦ2 hH
  have pos := lower Φ (P Ψ).2 hΦ2 int
  rw [← re_sectorKin_eq Φ hΦ2, split] at pos
  have a1 : inner ℂ Φ (P (sectorKinOp S Ψ hΨ2) : SpaceSpinL2 S (m + 1)) =
      inner ℂ Ψ (P (sectorKinOp S Ψ hΨ2) : SpaceSpinL2 S (m + 1)) :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ Ψ
  have a2 : inner ℂ Φ (P Y : SpaceSpinL2 S (m + 1)) =
      inner ℂ Ψ (P Y : SpaceSpinL2 S (m + 1)) :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ Ψ
  have value : inner ℂ Φ H = ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
      (inner ℂ Ψ (sectorKinOp S Ψ hΨ2) + inner ℂ Ψ Y) := by
    dsimp only [H]
    rw [inner_add_right, a1, a2, inner_insert_projection f ⟨u, hu⟩ C huC _ hKΨC,
      inner_insert_projection f ⟨u, hu⟩ C huC Y hYC, mul_add]
    push_cast
    rfl
  have kin : (inner ℂ Ψ (sectorKinOp S Ψ hΨ2)).re =
      (inner ℂ f (kineticOrbital S f hf)).re * ‖u‖ ^ 2 + (inner ℂ u (sectorKinOp S u hu2)).re := by
    rw [hKΨ, inner_add_right, inner_insertMode, inner_insertMode, inner_self_ofReal,
      inner_self_ofReal, hf1, one_pow, Complex.ofReal_one, one_mul,
      mul_comm _ (((‖u‖ ^ 2 : ℝ) : ℂ)), Complex.add_re, Complex.re_ofReal_mul]
    ring
  rw [value, Complex.re_ofReal_mul, Complex.add_re, kin] at pos
  exact nonneg_of_mul_nonneg_right pos (by positivity)

/-- At almost every tag the slice is the pointwise slice. -/
theorem ae_tagSlice_eq (hN : N = n + 1) (u : SpaceSpinL2 S N) : ∀ᵐ p ∂spaceSpinMeasure S,
    ⇑(tagSlice S hN u p) =ᵐ[fermionConfigMeasure S n] fun q => u (tagJoin hN (p, q)) := by
  filter_upwards [ae_memLp_sliceFun S hN u] with p hp
  exact coeFn_curryL2 hp

private theorem ae_tagSlice_kin (hN : N = n + 1) {u : SpaceSpinL2 S N} (hu : sectorMemH2 S u) :
    ∀ᵐ p ∂spaceSpinMeasure S, ∃ h : sectorMemH2 S (tagSlice S hN u p),
      sectorKinOp S (tagSlice S hN u p) h = tagSlice S hN (restKinOp S (tagIndex hN) u) p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tagSlice_restKinOp S hN hu)] with p hp
  exact hp p.2

private theorem re_integral_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ g₃ : α → ℂ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) (h₃ : Integrable g₃ μ)
    {k : ℝ} (h : ∀ᵐ p ∂μ, 0 ≤ k * (g₁ p).re + (g₂ p).re + (g₃ p).re) :
    0 ≤ k * (∫ p, g₁ p ∂μ).re + (∫ p, g₂ p ∂μ).re + (∫ p, g₃ p ∂μ).re := by
  have i₁ : Integrable (fun p => k * (g₁ p).re) μ := h₁.re.const_mul k
  have i₂ : Integrable (fun p => (g₂ p).re) μ := h₂.re
  have i₃ : Integrable (fun p => (g₃ p).re) μ := h₃.re
  have i₁₂ : Integrable (fun p => k * (g₁ p).re + (g₂ p).re) μ := i₁.add i₂
  have re {g : α → ℂ} (hg : Integrable g μ) : ∫ p, (g p).re ∂μ = (∫ p, g p ∂μ).re :=
    integral_re hg
  have total := integral_nonneg_of_ae h
  rwa [integral_add i₁₂ i₃, integral_add i₁ i₂, integral_const_mul, re h₁, re h₂, re h₃] at total

/-- **Selection.** Suppose that, for almost every position of the first particle, the form of
the others is nonnegative on antisymmetric vectors. Then it is nonnegative, without the kinetic
energy of the first particle, on a vector that is antisymmetric in the others, after an orbital
with disjoint support is inserted. -/
theorem selected_form_nonneg {W : SectorConfig (m + 2) → ℝ}
    (hW : ∀ τ : Equiv.Perm (Fin (m + 1)), ∀ᵐ p ∂spaceSpinMeasure S,
      ∀ᵐ q ∂fermionConfigMeasure S (m + 1),
        W (tagJoin rfl (p, q ∘ τ)) = W (tagJoin rfl (p, q)))
    (lower : ∀ᵐ p ∂spaceSpinMeasure S, ∀ w ∈ FermionSpace S (m + 1), ∀ hw : sectorMemH2 S w,
      Integrable (fun q => W (tagJoin rfl (p, q)) * ‖w q‖ ^ 2) (fermionConfigMeasure S (m + 1)) →
      0 ≤ (inner ℂ w (sectorKinOp S w hw)).re +
        ∫ q, W (tagJoin rfl (p, q)) * ‖w q‖ ^ 2 ∂fermionConfigMeasure S (m + 1))
    (f : OneMode S) (hf : sectorMemH2 S (oneElectron S f)) (hf1 : ‖f‖ = 1)
    {C : Set (Cell × Fin 2)} (hfC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → f p = 0)
    (hKC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → kineticOrbital S f hf p = 0)
    (v : SpaceSpinL2 S (m + 1)) (hv : sectorMemH2 S v)
    (anti : ∀ᵐ p ∂spaceSpinMeasure S, tagSlice S rfl v p ∈ FermionSpace S m)
    (hvC : ∀ᵐ q ∂fermionConfigMeasure S (m + 1), (∃ r, q r ∈ C) → v q = 0)
    (Y : SpaceSpinL2 S (m + 2))
    (hY : Y =ᵐ[fermionConfigMeasure S (m + 2)]
      fun x => (W (x ∘ Equiv.swap 0 1) : ℂ) * insertMode S (m + 1) f v x) :
    0 ≤ (inner ℂ f (kineticOrbital S f hf)).re * ‖v‖ ^ 2 +
      (inner ℂ v (restKinOp S (tagIndex rfl) v)).re +
      (inner ℂ (insertMode S (m + 1) f v) Y).re := by
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
  let Ψ := fermionPerm S τ (insertMode S (m + 1) f v)
  let Z := fermionPerm S τ Y
  have hτ := (perm_preserving S τ).quasiMeasurePreserving
  have join (p : Cell × Fin 2) (r : SectorConfig (m + 1)) :
      (tagJoin (rfl : m + 2 = m + 1 + 1) (p, r) ∘ τ) 0 = r 0 ∧
      (tagJoin (rfl : m + 2 = m + 1 + 1) (p, r) ∘ τ) ∘ Fin.succ =
        tagJoin (rfl : m + 1 = m + 1) (p, r ∘ Fin.succ) := by
    refine ⟨?_, ?_⟩
    · change tagJoin rfl (p, r) (τ 0) = r 0
      rw [Equiv.swap_apply_left, tagJoin_apply]
      rfl
    · funext j
      change tagJoin rfl (p, r) (τ j.succ) = tagJoin rfl (p, r ∘ Fin.succ) j
      cases j using Fin.cases with
      | zero =>
        change tagJoin rfl (p, r) (τ 1) = _
        rw [Equiv.swap_apply_right, tagJoin_apply, tagJoin_apply]
        rfl
      | succ j =>
        have fixed : τ j.succ.succ = j.succ.succ := Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))
        rw [fixed, tagJoin_apply, tagJoin_apply]
        rfl
  have hΨ : ∀ᵐ x ∂fermionConfigMeasure S (m + 2),
      Ψ x = f ((x ∘ τ) 0) * v ((x ∘ τ) ∘ Fin.succ) := by
    filter_upwards [fermionPerm_apply_ae τ (insertMode S (m + 1) f v),
      hτ.ae (insertMode_ae S f v)] with x h1 h2
    rw [h1, h2]
  have hZ : ∀ᵐ x ∂fermionConfigMeasure S (m + 2), Z x = (W x : ℂ) * Ψ x := by
    filter_upwards [fermionPerm_apply_ae τ Y, fermionPerm_apply_ae τ (insertMode S (m + 1) f v),
      hτ.ae hY] with x h1 h2 h3
    have e : (x ∘ τ) ∘ Equiv.swap 0 1 = x := by
      funext i
      exact congrArg x (Equiv.swap_apply_self 0 1 i)
    rw [h1, h2, h3, e]
  have tail : QuasiMeasurePreserving (fun q : SectorConfig (m + 1) => q ∘ Fin.succ)
      (fermionConfigMeasure S (m + 1)) (fermionConfigMeasure S m) :=
    Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => spaceSpinMeasure S) 0).quasiMeasurePreserving
  have joint {N n : ℕ} (hN : N = n + 1) {P : SectorConfig N → Prop}
      (h : ∀ᵐ x ∂fermionConfigMeasure S N, P x) : ∀ᵐ p ∂spaceSpinMeasure S,
        ∀ᵐ q ∂fermionConfigMeasure S n, P (tagJoin hN (p, q)) :=
    Measure.ae_ae_of_ae_prod ((measurePreserving_tagJoin S hN).quasiMeasurePreserving.ae h)
  have pos : ∀ᵐ p ∂spaceSpinMeasure S,
      0 ≤ (inner ℂ f (kineticOrbital S f hf)).re *
          (inner ℂ (tagSlice S rfl v p) (tagSlice S rfl v p)).re +
        (inner ℂ (tagSlice S rfl v p) (tagSlice S rfl (restKinOp S (tagIndex rfl) v) p)).re +
        (inner ℂ (tagSlice S rfl Ψ p) (tagSlice S rfl Z p)).re := by
    filter_upwards [lower, anti, ae_all_iff.2 hW, joint rfl hvC, joint rfl hΨ, joint rfl hZ,
      ae_tagSlice_kin rfl hv, ae_tagSlice_eq rfl v, ae_tagSlice_eq rfl Ψ, ae_tagSlice_eq rfl Z]
      with p low hu sym hC hΨ hZ ⟨h2, kin⟩ cv cΨ cZ
    have ins : tagSlice S rfl Ψ p = insertMode S m f (tagSlice S rfl v p) := by
      apply Lp.ext
      filter_upwards [cΨ, hΨ, insertMode_ae S f (tagSlice S rfl v p), tail.ae cv]
        with r e1 e2 e3 e4
      rw [e1, e2, e3, e4, (join p r).1, (join p r).2]
    have key := inserted_form_nonneg (V := fun q => W (tagJoin rfl (p, q))) sym low f hf hf1
      hfC hKC (tagSlice S rfl v p) hu h2 (by
        filter_upwards [cv, hC] with q e1 e2 ⟨r, hr⟩
        rw [e1]
        exact e2 ⟨Fin.succ r, by simpa [tagJoin_apply] using hr⟩)
      (tagSlice S rfl Z p) (by
        rw [← ins]
        filter_upwards [cZ, cΨ, hZ] with r e1 e2 e3
        rw [e1, e2, e3])
    rw [kin, ← ins] at key
    rwa [inner_self_ofReal, Complex.ofReal_re]
  obtain ⟨i1, e1⟩ := inner_tagSlice (rfl : m + 1 = m + 1) v v
  obtain ⟨i2, e2⟩ := inner_tagSlice (rfl : m + 1 = m + 1) v (restKinOp S (tagIndex rfl) v)
  obtain ⟨i3, e3⟩ := inner_tagSlice (rfl : m + 2 = m + 1 + 1) Ψ Z
  have total := re_integral_nonneg i1 i2 i3 pos
  rwa [e1, e2, e3, inner_self_ofReal, Complex.ofReal_re, fermionPerm_unitary] at total

/-- `selected_form_nonneg` for a particle number that is a successor by hypothesis. -/
theorem selected_form_nonneg_of_eq (hn : n = m + 1) {W : SectorConfig (n + 1) → ℝ}
    (hW : ∀ τ : Equiv.Perm (Fin n), ∀ᵐ p ∂spaceSpinMeasure S, ∀ᵐ q ∂fermionConfigMeasure S n,
      W (tagJoin rfl (p, q ∘ τ)) = W (tagJoin rfl (p, q)))
    (lower : ∀ᵐ p ∂spaceSpinMeasure S, ∀ w ∈ FermionSpace S n, ∀ hw : sectorMemH2 S w,
      Integrable (fun q => W (tagJoin rfl (p, q)) * ‖w q‖ ^ 2) (fermionConfigMeasure S n) →
      0 ≤ (inner ℂ w (sectorKinOp S w hw)).re +
        ∫ q, W (tagJoin rfl (p, q)) * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n)
    (f : OneMode S) (hf : sectorMemH2 S (oneElectron S f)) (hf1 : ‖f‖ = 1)
    {C : Set (Cell × Fin 2)} (hfC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → f p = 0)
    (hKC : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → kineticOrbital S f hf p = 0)
    (v : SpaceSpinL2 S n) (hv : sectorMemH2 S v)
    (anti : ∀ᵐ p ∂spaceSpinMeasure S, tagSlice S hn v p ∈ FermionSpace S m)
    (hvC : ∀ᵐ q ∂fermionConfigMeasure S n, (∃ r, q r ∈ C) → v q = 0)
    (Y : SpaceSpinL2 S (n + 1))
    (hY : Y =ᵐ[fermionConfigMeasure S (n + 1)]
      fun x => (W (x ∘ Equiv.swap 0 (tagIndex hn).succ) : ℂ) * insertMode S n f v x) :
    0 ≤ (inner ℂ f (kineticOrbital S f hf)).re * ‖v‖ ^ 2 +
      (inner ℂ v (restKinOp S (tagIndex hn) v)).re + (inner ℂ (insertMode S n f v) Y).re := by
  subst hn
  exact selected_form_nonneg hW lower f hf hf1 hfC hKC v hv anti hvC Y hY

/-- A symmetric potential is symmetric in the spectators at almost every tag. -/
theorem ae_tagJoin_perm (hN : N = n + 1) {V : SectorConfig N → ℝ}
    (hV : ∀ σ : Equiv.Perm (Fin N), ∀ᵐ x ∂fermionConfigMeasure S N, V (x ∘ σ) = V x)
    (τ : Equiv.Perm (Fin n)) : ∀ᵐ p ∂spaceSpinMeasure S, ∀ᵐ q ∂fermionConfigMeasure S n,
      V (tagJoin hN (p, q ∘ τ)) = V (tagJoin hN (p, q)) := by
  subst hN
  filter_upwards [Measure.ae_ae_of_ae_prod ((measurePreserving_tagJoin S
    (rfl : n + 1 = n + 1)).quasiMeasurePreserving.ae
      (hV (Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), τ))))] with p hp
  filter_upwards [hp] with q hq
  rw [tagJoin_comp_perm, hq]

theorem ae_cast_perm (hN : N = n + 1) {V : SectorConfig N → ℝ}
    (hV : ∀ σ : Equiv.Perm (Fin N), ∀ᵐ x ∂fermionConfigMeasure S N, V (x ∘ σ) = V x)
    (τ : Equiv.Perm (Fin (n + 1))) : ∀ᵐ x ∂fermionConfigMeasure S (n + 1),
      V ((x ∘ τ) ∘ Fin.cast hN) = V (x ∘ Fin.cast hN) := by
  subst hN
  exact hV τ

/-- An insertion does not change the integral of a potential of the other particles. -/
theorem re_inner_insertMode_self {f : OneMode S} (hf : ‖f‖ = 1) (v Z : SpaceSpinL2 S n) :
    (inner ℂ (insertMode S n f v) (insertMode S n f Z)).re = (inner ℂ v Z).re := by
  rw [inner_insertMode, inner_self_ofReal, hf, one_pow, Complex.ofReal_one, one_mul]

/-- The pairing of a vector with its product by a real potential. -/
theorem re_inner_potential {V : SectorConfig n → ℝ} (v Z : SpaceSpinL2 S n)
    (hZ : Z =ᵐ[fermionConfigMeasure S n] fun q => (V q : ℂ) * v q) :
    Integrable (fun q => V q * ‖v q‖ ^ 2) (fermionConfigMeasure S n) ∧
      (inner ℂ v Z).re = ∫ q, V q * ‖v q‖ ^ 2 ∂fermionConfigMeasure S n := by
  have point : ∀ᵐ q ∂fermionConfigMeasure S n, (inner ℂ (v q) (Z q)).re = V q * ‖v q‖ ^ 2 := by
    filter_upwards [hZ] with q hq
    rw [hq, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have int := L2.integrable_inner (𝕜 := ℂ) v Z
  refine ⟨int.re.congr point, ?_⟩
  rw [L2.inner_def, ← integral_congr_ae point]
  exact (integral_re int).symm

end ThermalCrystals.Ground

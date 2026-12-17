import ThermalCrystals.SharedTaggedHessianGateTerm
import ThermalCrystals.SharedTaggedHessianPhysicalKernel

/-! # The Coulomb column term reduced to the Coulomb relocation cost

`relocation_columns` realizes the replacement kernel of the actual Coulomb
potential on a shell-gated Gibbs column as strongly summable Fourier columns
whose squared norms sum to at most the particle number times the
anchor-window count times the `L²` mass of the relocation kernel

`K(x, t) = (V(x) - V(x with tag 0 moved to t)) · g(x₀) · θ(t) · u(x with tag 0 moved to t)`.

So `CoulombColumnTerm` follows from one analytic inequality on these
relocation kernels, `CoulombRelocationCost`: they are square integrable and
their anchor-averaged, shell- and spin-summed Gibbs cost is at most
`A + C·W`. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

/-- The relocation kernel of the first tag for any positive particle number. -/
def relocKernel (S : Lattice) {N : ℕ} (hN : 1 ≤ N) (V : SectorConfig N → ℝ) (g : Mode S) (θ : C(Cell,ℝ))
    (u : FermionSpace S N) (x : SectorConfig N × (Cell × Fin 2)) : ℂ :=
  let old := Function.update x.1 ⟨0, hN⟩ x.2
  ((V x.1 - V old : ℝ) : ℂ) * g (x.1 ⟨0, hN⟩) * θ x.2.1 * u.val old

theorem frozenTag_zero_update {n : ℕ} (x : SectorConfig (n+1)) (t : Cell × Fin 2) :
    frozenTag 0 (x ∘ Fin.succ) t = Function.update x 0 t := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · simp [frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succ_ne_zero]

theorem relocKernel_eq (S : Lattice) {n : ℕ} (V : SectorConfig (n+1) → ℝ) (g : Mode S) (θ : C(Cell,ℝ))
    (u : FermionSpace S (n+1)) :
    relocKernel S (Nat.succ_pos n) V g θ u = relocationKernel S V g θ u := by
  funext x
  simp only [relocKernel, relocationKernel, frozenTag_zero_update]
  rfl

theorem taggedCount_le {N : ℕ} (U : Set Cell) (q : SectorConfig N) :
    0 ≤ taggedCount U q ∧ taggedCount U q ≤ N := by
  classical
  have he : taggedCount U q = ∑ i, U.indicator (fun _ => (1:ℝ)) (q i).1 := by
    simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]
  rw [he]
  refine ⟨Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
  calc _ ≤ ∑ _i : Fin N, (1:ℝ) := Finset.sum_le_sum fun i _ =>
        Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = N := by simp

/-- **Coulomb columns of one shell column.** For any positive particle
number, the replacement kernel of a potential `V` is represented by Fourier
columns whose squared norms sum to at most `N` times the window-counted
`L²` mass of the relocation kernel. -/
theorem coulomb_columns {S : Lattice} {N : ℕ} (hN : 1 ≤ N) (V : SectorConfig N → ℝ) (g : Mode S)
    (θ : C(Cell,ℝ)) (s : Fin 2) (u : FermionSpace S N) (U : Set Cell) (hm : MeasurableSet U)
    (supp : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ U → g t = 0)
    (joint : MemLp (relocKernel S hN V g θ u) 2 ((fermionConfigMeasure S N).prod (spaceSpinMeasure S))) :
    ∃ R : (Fin 3 → ℤ) → FermionSpace S N,
      (∀ p z, inner ℂ z (R p) = replacementKernel S (cutoffPlaneWave S θ s p) g V z u) ∧
      Summable (fun p => ‖R p‖^2) ∧
      ∑' p, ‖R p‖^2 ≤ (N:ℝ) * ∫ q, taggedCount U q *
        (∫ t, ‖relocKernel S hN V g θ u (q, t)‖^2 ∂spaceSpinMeasure S) ∂fermionConfigMeasure S N := by
  obtain ⟨n, rfl⟩ : ∃ m, N = m+1 := ⟨N-1, by omega⟩
  have e : relocKernel S hN V g θ u = relocationKernel S V g θ u := relocKernel_eq S V g θ u
  rw [e] at joint ⊢
  have i2 : Integrable (fun x => ‖relocationKernel S V g θ u x‖^2)
      ((fermionConfigMeasure S (n+1)).prod (spaceSpinMeasure S)) :=
    joint.integrable_norm_pow (by norm_num)
  have i1 := i2.integral_prod_left
  have hc : Integrable (fun q => taggedCount U q *
      ∫ t, ‖relocationKernel S V g θ u (q, t)‖^2 ∂spaceSpinMeasure S) (fermionConfigMeasure S (n+1)) :=
    i1.bdd_mul (measurable_taggedCount hm).aestronglyMeasurable (c := (n+1 : ℕ))
      (.of_forall fun q => by
        rw [Real.norm_of_nonneg (taggedCount_le U q).1]; exact (taggedCount_le U q).2)
  obtain ⟨R, hR, sm, bd⟩ := relocation_columns S V g θ s u U hm supp joint _ hc (.of_forall fun q => le_rfl)
  exact ⟨R, hR, sm, by push_cast at bd ⊢; exact bd⟩

theorem fin_prod_tsum {ι : Type*} (f : Fin 2 × ι → ℝ) (hf : ∀ e, 0 ≤ f e)
    (sf : ∀ s, Summable fun p => f (s, p)) : Summable f ∧ ∑' e, f e = ∑ s, ∑' p, f (s, p) := by
  have hs : Summable f := (summable_prod_of_nonneg hf).mpr ⟨sf, Summable.of_finite⟩
  exact ⟨hs, by rw [hs.tsum_prod' sf, tsum_fintype]⟩

theorem particles_pos {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) : 1 ≤ M.q*l^3 :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (pow_ne_zero 3 (by omega)))

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The Coulomb relocation kernel of the anchor `g` on the shell-gated Gibbs
column `t` of the count shell `j`, with the cutoff of radius `a/4`. -/
def GibbsCell.coulombReloc (B : GibbsCell M β l hl) (y : Phys) {a : ℝ} (ha : 0 < a) (g : Mode (Λ.supercell l hl))
    (j t : ℕ) : SectorConfig (M.q*l^3) × (Cell × Fin 2) → ℂ :=
  relocKernel (Λ.supercell l hl) (particles_pos M hl) (coulomb M l hl B.green) g
    (physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val
    (physicalShell (Λ.supercell l hl) (M.q*l^3) (physicalCountProfile (Λ.supercell l hl) y ha).val j (B.fermionKet t))

/-- The window-counted `L²` cost of one Coulomb relocation kernel. -/
def GibbsCell.relocCost (B : GibbsCell M β l hl) (y : Phys) {a : ℝ} (ha : 0 < a) (U : Set Cell)
    (g : Mode (Λ.supercell l hl)) (j t : ℕ) : ℝ :=
  ((M.q*l^3 : ℕ) : ℝ) * ∫ q, taggedCount U q *
    (∫ x, ‖B.coulombReloc y ha g j t (q, x)‖^2 ∂spaceSpinMeasure (Λ.supercell l hl))
    ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)

/-- **Coulomb relocation cost (narrowest form of term `3`).**
For every admissible anchor family on the window of every small radius `a`,
the Coulomb relocation kernels of the anchors on the shell-gated Gibbs
columns are square integrable, and their window-counted `L²` costs,
averaged over the `8·2^j` anchors of each shell and spin and summed over
spins, count shells and Gibbs columns, are at most `A + C·W`, uniformly in
the supercell, the centre and the truncation. -/
def CoulombRelocationCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∀ P : ℝ, ∃ A C : ℝ, 0 ≤ C ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ) (Q : ShellAnchors B y ha),
      AnchorAdmissible Q.g Q.hg P →
        (∀ j s kk t, MemLp (B.coulombReloc y ha (Q.g j s kk) j t) 2
          ((fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)).prod (spaceSpinMeasure (Λ.supercell l hl)))) ∧
        ∑ j ∈ Finset.range (2*(M.q*l^3)+2), ((8*2^j : ℕ) : ℝ)⁻¹ * ∑ s : Fin 2, ∑ kk : Fin (8*2^j),
          ∑ t ∈ Finset.range J, canonicalGibbs B.levels t * B.relocCost y ha (Q.E j s kk) (Q.g j s kk) j t ≤
          A + C * W l hl B y a ha J k

open ShellAnchorData in
/-- **The Coulomb column term from the Coulomb relocation cost.** -/
theorem coulombColumnTerm_of_relocationCost {W : ShellCost Λ M β} {k : ℕ}
    (R : CoulombRelocationCost Λ M β W k) : CoulombColumnTerm Λ M β W k := by
  obtain ⟨a₀, ha₀, R⟩ := R
  refine ⟨a₀, ha₀, fun a ha hle P => ?_⟩
  obtain ⟨A, C, hC, ev⟩ := R a ha hle P
  refine ⟨A, C, hC, ?_⟩
  filter_upwards [ev] with l hev hl B y J Q hQ
  obtain ⟨joint, total⟩ := hev hl B y J Q hQ
  let θ := physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)
  let χ := physicalCountProfile (Λ.supercell l hl) y ha
  let p := canonicalGibbs B.levels
  have hp (t : ℕ) : 0 ≤ p t := (canonicalGibbs_pos _ _).le
  have col (j : ℕ) (s : Fin 2) (kk : Fin (8*2^j)) (t : ℕ) :=
    coulomb_columns (particles_pos M hl) (coulomb M l hl B.green) (Q.g j s kk) θ.val s
      (physicalShell (Λ.supercell l hl) (M.q*l^3) χ.val j (B.fermionKet t)) (Q.E j s kk)
      (Q.anchors j s kk).2.2.1 (Q.anchors j s kk).2.2.2.2 (joint j s kk t)
  choose Rc hR sR bR using col
  let Cc (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) (kk : Fin (8*2^j)) (t : ℕ) := Rc j e.1 kk t e.2
  have hCc : Q.Columns J Cc := fun j e kk t _ i => hR j e.1 kk t e.2 (B.fermionKet i)
  refine ⟨Cc, hCc, ?_⟩
  let D := Q.withColumns Cc hCc
  let c (j : ℕ) : ℝ := ((8*2^j : ℕ) : ℝ)⁻¹
  have hc (j : ℕ) : 0 ≤ c j := by positivity
  let Z (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) := c j * ∑ kk, ∑ t ∈ Finset.range J, p t * ‖Rc j e.1 kk t e.2‖^2
  have hZ (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : 0 ≤ Z j e :=
    mul_nonneg (hc j) (Finset.sum_nonneg fun kk _ => Finset.sum_nonneg fun t _ => mul_nonneg (hp t) (sq_nonneg _))
  have sZ (j : ℕ) (s : Fin 2) : Summable (fun q => Z j (s, q)) :=
    (summable_sum fun kk _ => summable_sum fun t _ => (sR j s kk t).mul_left (p t)).mul_left (c j)
  have fZ (j : ℕ) := fin_prod_tsum (Z j) (hZ j) (sZ j)
  have le (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : D.termMode 3 j e ≤ Z j e := by
    unfold termMode
    split_ifs
    · exact le_rfl
    · exact hZ j e
  have sT (j : ℕ) : Summable (D.termMode 3 j) :=
    Summable.of_nonneg_of_le (fun e => termMode_nonneg D 3 j e) (le j) (fZ j).1
  refine ⟨sT, ?_⟩
  have each (j : ℕ) : ∑' e, D.termMode 3 j e ≤ c j * ∑ s : Fin 2, ∑ kk : Fin (8*2^j),
      ∑ t ∈ Finset.range J, p t * B.relocCost y ha (Q.E j s kk) (Q.g j s kk) j t := by
    refine (Summable.tsum_le_tsum (le j) (sT j) (fZ j).1).trans ?_
    rw [(fZ j).2, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have inner : ∑' q, Z j (s, q) = c j * ∑ kk, ∑ t ∈ Finset.range J, p t * ∑' q, ‖Rc j s kk t q‖^2 := by
      simp only [Z]
      rw [tsum_mul_left, Summable.tsum_finsetSum fun kk _ => summable_sum fun t _ => (sR j s kk t).mul_left (p t)]
      congr 1
      refine Finset.sum_congr rfl fun kk _ => ?_
      rw [Summable.tsum_finsetSum fun t _ => (sR j s kk t).mul_left (p t)]
      exact Finset.sum_congr rfl fun t _ => tsum_mul_left
    rw [inner]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kk _ => Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left ?_ (hp t)) (hc j)
    exact bR j s kk t
  calc ∑ j ∈ Finset.range (2*(M.q*l^3)+2), ∑' e, D.termMode 3 j e
      ≤ ∑ j ∈ Finset.range (2*(M.q*l^3)+2), c j * ∑ s : Fin 2, ∑ kk : Fin (8*2^j),
          ∑ t ∈ Finset.range J, p t * B.relocCost y ha (Q.E j s kk) (Q.g j s kk) j t :=
        Finset.sum_le_sum fun j _ => each j
    _ ≤ _ := total

/-- **`TaggedShellTransfer` from the Coulomb relocation cost** (wide cost);
`TaggedShellTransfer` is unchanged. -/
theorem taggedShellTransfer_of_relocationCost {k : ℕ} (R : CoulombRelocationCost Λ M β wideCost k) :
    TaggedShellTransfer Λ M β :=
  taggedShellTransfer_of_coulombTerm (coulombColumnTerm_of_relocationCost R)

end ThermalCrystals.PhysicalBoundary

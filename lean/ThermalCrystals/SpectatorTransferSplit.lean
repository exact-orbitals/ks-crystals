module

public import ThermalCrystals.SpectatorCoulombCommutator
public import ThermalCrystals.CountReplacementCoulomb

/-!
# The four contributions to the cost of moving an electron

The difference `V(x[i↦x₀]) − V(x) − v_K(x₀)` of Coulomb energies is the sum of the contributions
of

* the electrons in the window `U`, the image of the closed ball of radius `7R/2`,
* the distant charges: electrons and nuclei outside `U`,
* the nuclei in `U` seen from the new position, minus the potential `v_K`,
* the nuclei in `U` seen from the old position.

By `(a+b+c+d)² ≤ 4(a²+b²+c²+d²)` the cost is at most four times the sum of the four costs. The
Green function is replaced by an even measurable representative, which changes nothing almost
everywhere. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace ThermalCrystals.Interacting
open Spectator AdjointCoulomb

/-! ## The Coulomb energy with a general one-body potential -/

/-- The energy of electrons with pair interaction `G` in the external potential `−W`. -/
def relocPairEnergy {N : ℕ} (G W : Cell → ℝ) (x : SectorConfig N) : ℝ :=
  (∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1)) - ∑ i, W (x i).1

/-- The potential of all nuclei of the supercell. -/
def relocAllNuclear {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    (θ : Cell) : ℝ := by
  letI := M.fintypeSite
  exact ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G (θ - nucleusCell M l hl j a)

/-- The potential of the nuclei in `U`. -/
def relocWindowNuclear {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ)
    (U : Set Cell) (θ : Cell) : ℝ := by
  letI := M.fintypeSite
  exact ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
    U.indicator (fun z => M.charge a * G (θ - z)) (nucleusCell M l hl j a)

theorem relocWindowNuclear_split {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (U : Set Cell) (θ : Cell) :
    relocAllNuclear M l hl G θ = relocWindowNuclear M l hl G U θ + relocWindowNuclear M l hl G Uᶜ θ := by
  let _ := M.fintypeSite
  simp only [relocAllNuclear, relocWindowNuclear, ← Finset.sum_add_distrib,
    Set.indicator_self_add_compl_apply]

theorem coulomb_eq_relocPairEnergy {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) : coulomb M l hl G = relocPairEnergy G (relocAllNuclear M l hl G) := by
  funext x
  rfl

private theorem sum_Iio_eq {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.Iio i, f j = ∑ j, if j < i then f j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- The energy after an electron is added. -/
theorem relocPairEnergy_cons {n : ℕ} (G W : Cell → ℝ) (s : SpaceSpin) (y : SectorConfig n) :
    relocPairEnergy G W (Fin.cons s y : SectorConfig (n+1)) =
      (∑ k, G ((y k).1 - s.1)) - W s.1 + relocPairEnergy G W y := by
  unfold relocPairEnergy
  simp only [sum_Iio_eq]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.not_lt_zero, ite_false,
    Finset.sum_const_zero, Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff, zero_add]
  rw [Finset.sum_add_distrib]
  ring

/-! ## The four contributions -/

/-- The change of the interaction with the electrons in `U` when an electron moves from `t` to
`x₀`. -/
def relocWindowPair (G : Cell → ℝ) (U : Set Cell) (x₀ t : SpaceSpin) {n : ℕ} (y : SectorConfig n) : ℝ :=
  ∑ k, U.indicator (fun θ => G (θ - x₀.1) - G (θ - t.1)) (y k).1

/-- The contribution of the electrons in `U`. -/
def relocNearPiece (G : Cell → ℝ) (U : Set Cell) (n : ℕ) (x₀ t : SpaceSpin) (y : SectorConfig n) : ℝ :=
  relocWindowPair G U x₀ t y

/-- The contribution of the electrons and nuclei outside `U`. -/
def relocFarPiece (G Wf : Cell → ℝ) (U : Set Cell) (n : ℕ) (x₀ t : SpaceSpin) (y : SectorConfig n) : ℝ :=
  relocWindowPair G Uᶜ x₀ t y - (Wf x₀.1 - Wf t.1)

/-- The contribution of the nuclei in `U` at the new position, minus `v`. -/
def relocInsertPiece (Wn : Cell → ℝ) (v : SpaceSpin → ℝ) (n : ℕ) (x₀ _t : SpaceSpin) (_y : SectorConfig n) : ℝ :=
  -Wn x₀.1 - v x₀

/-- The contribution of the nuclei in `U` at the old position. -/
def relocRemovePiece (Wn : Cell → ℝ) (n : ℕ) (_x₀ t : SpaceSpin) (_y : SectorConfig n) : ℝ :=
  Wn t.1

/-- The energy difference is the sum of the four contributions. -/
theorem relocDifference_split {n : ℕ} (G Wn Wf : Cell → ℝ) (U : Set Cell) (v : SpaceSpin → ℝ)
    (x₀ : SpaceSpin) (p : SectorConfig (n+1)) :
    relocPairEnergy G (fun θ => Wn θ + Wf θ) (placeTag 0 (p ∘ Fin.succ) x₀) -
        relocPairEnergy G (fun θ => Wn θ + Wf θ) p - v x₀ =
      relocNearPiece G U n x₀ (p 0) (p ∘ Fin.succ) + relocFarPiece G Wf U n x₀ (p 0) (p ∘ Fin.succ) +
        relocInsertPiece Wn v n x₀ (p 0) (p ∘ Fin.succ) + relocRemovePiece Wn n x₀ (p 0) (p ∘ Fin.succ) := by
  obtain ⟨t, y, rfl⟩ : ∃ t y, p = (Fin.cons t y : SectorConfig (n+1)) :=
    ⟨p 0, Fin.tail p, (Fin.cons_self_tail p).symm⟩
  have h0 : (Fin.cons t y : SectorConfig (n+1)) 0 = t := Fin.cons_zero _ _
  have h1 : (Fin.cons t y : SectorConfig (n+1)) ∘ Fin.succ = y := funext fun k => Fin.cons_succ _ _ _
  rw [h0, h1, placeTag_zero_eq, relocPairEnergy_cons, relocPairEnergy_cons]
  simp only [relocNearPiece, relocFarPiece, relocInsertPiece, relocRemovePiece, relocWindowPair]
  have hs : (∑ k : Fin n, G ((y k).1 - x₀.1)) - ∑ k : Fin n, G ((y k).1 - t.1) =
      (∑ k : Fin n, U.indicator (fun θ => G (θ - x₀.1) - G (θ - t.1)) (y k).1) +
      ∑ k : Fin n, Uᶜ.indicator (fun θ => G (θ - x₀.1) - G (θ - t.1)) (y k).1 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by rw [Set.indicator_self_add_compl_apply])
  linear_combination hs

/-! ## The cost of each contribution -/

/-- The cost of the contribution `P` when electron `0` is moved. -/
def relocPieceTerm {n : ℕ} (P : SpaceSpin → SpaceSpin → SectorConfig n → ℝ) (E K : Set Cell)
    (w : SectorConfig n → ℝ) (x₀ : SpaceSpin) (p : SectorConfig (n+1)) : ℝ≥0∞ :=
  E.indicator (fun _ => (1:ℝ≥0∞)) (p 0).1 *
    ENNReal.ofReal ((1 + (electronCountNat K (p ∘ Fin.succ) : ℝ)) * w (p ∘ Fin.succ)^2 *
      (P x₀ (p 0) (p ∘ Fin.succ))^2)

/-- The cost of the contribution `P`, summed over the electrons. -/
def relocPieceCost {n : ℕ} (P : SpaceSpin → SpaceSpin → SectorConfig n → ℝ) (E K : Set Cell)
    (w : SectorConfig n → ℝ) (x₀ : SpaceSpin) (q : SectorConfig (n+1)) : ℝ≥0∞ :=
  ∑ i : Fin (n+1), relocPieceTerm P E K w x₀ (q ∘ Equiv.swap 0 i)

/-- The cost of the contribution `P`, for every number of electrons. It is zero without electrons.
-/
def relocPieceCostAll : {N : ℕ} → ((n : ℕ) → SpaceSpin → SpaceSpin → SectorConfig n → ℝ) → Set Cell → Set Cell →
    ℝ → (Cell → ℝ) → SpaceSpin → SectorConfig N → ℝ≥0∞
  | 0, _, _, _, _, _, _ => fun _ => 0
  | n+1, P, E, K, ε, c, x₀ => relocPieceCost (P n) E K (cellWeight ε c) x₀

private theorem sq_four_le (a b c d : ℝ) : (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d), sq_nonneg (b-c),
    sq_nonneg (b-d), sq_nonneg (c-d)]

theorem electronRelocTerm_le_pieces {n : ℕ} (V : SectorConfig (n+1) → ℝ) (v : SpaceSpin → ℝ) (E K : Set Cell)
    (w : SectorConfig n → ℝ) (x₀ : SpaceSpin) (P₁ P₂ P₃ P₄ : SpaceSpin → SpaceSpin → SectorConfig n → ℝ)
    (p : SectorConfig (n+1))
    (hD : V (placeTag 0 (p ∘ Fin.succ) x₀) - V p - v x₀ =
      P₁ x₀ (p 0) (p ∘ Fin.succ) + P₂ x₀ (p 0) (p ∘ Fin.succ) + P₃ x₀ (p 0) (p ∘ Fin.succ) +
        P₄ x₀ (p 0) (p ∘ Fin.succ)) :
    electronRelocTerm V v E K w x₀ p ≤ 4 * (relocPieceTerm P₁ E K w x₀ p + relocPieceTerm P₂ E K w x₀ p +
      relocPieceTerm P₃ E K w x₀ p + relocPieceTerm P₄ E K w x₀ p) := by
  unfold electronRelocTerm relocPieceTerm
  set I := E.indicator (fun _ => (1:ℝ≥0∞)) (p 0).1
  set W := (1 + (electronCountNat K (p ∘ Fin.succ) : ℝ)) * w (p ∘ Fin.succ)^2
  have hW : 0 ≤ W := mul_nonneg (by positivity) (sq_nonneg _)
  set a := P₁ x₀ (p 0) (p ∘ Fin.succ)
  set b := P₂ x₀ (p 0) (p ∘ Fin.succ)
  set c := P₃ x₀ (p 0) (p ∘ Fin.succ)
  set d := P₄ x₀ (p 0) (p ∘ Fin.succ)
  rw [hD]
  have key : ENNReal.ofReal (W * (a+b+c+d)^2) ≤
      4 * (ENNReal.ofReal (W*a^2) + ENNReal.ofReal (W*b^2) + ENNReal.ofReal (W*c^2) +
        ENNReal.ofReal (W*d^2)) := by
    calc ENNReal.ofReal (W * (a+b+c+d)^2)
        ≤ ENNReal.ofReal (4 * (W*a^2 + W*b^2 + W*c^2 + W*d^2)) := by
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left (sq_four_le a b c d) hW
          linarith
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
  calc I * ENNReal.ofReal (W * (a+b+c+d)^2)
      ≤ I * (4 * (ENNReal.ofReal (W*a^2) + ENNReal.ofReal (W*b^2) + ENNReal.ofReal (W*c^2) +
        ENNReal.ofReal (W*d^2))) := by gcongr
    _ = _ := by ring

theorem electronRelocCostAll_le_pieces {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {N : ℕ} (G : Cell → ℝ) (U : Set Cell) (v : SpaceSpin → ℝ) (E K : Set Cell) (ε : ℝ) (c : Cell → ℝ)
    (x₀ : SpaceSpin) (q : SectorConfig N) :
    electronRelocCostAll (relocPairEnergy G (relocAllNuclear M l hl G)) v E K ε c x₀ q ≤
      4 * (relocPieceCostAll (relocNearPiece G U) E K ε c x₀ q +
        relocPieceCostAll (relocFarPiece G (relocWindowNuclear M l hl G Uᶜ) U) E K ε c x₀ q +
        relocPieceCostAll (relocRemovePiece (relocWindowNuclear M l hl G U)) E K ε c x₀ q +
        relocPieceCostAll (relocInsertPiece (relocWindowNuclear M l hl G U) v) E K ε c x₀ q) := by
  cases N with
  | zero => simp [electronRelocCostAll, relocPieceCostAll]
  | succ n =>
    simp only [electronRelocCostAll, relocPieceCostAll, electronRelocCost, relocPieceCost]
    have hW : relocAllNuclear M l hl G =
        fun θ => relocWindowNuclear M l hl G U θ + relocWindowNuclear M l hl G Uᶜ θ :=
      funext (relocWindowNuclear_split M l hl G U)
    rw [hW]
    calc _ ≤ ∑ i : Fin (n+1), 4 * (
          relocPieceTerm (relocNearPiece G U n) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) +
          relocPieceTerm (relocFarPiece G (relocWindowNuclear M l hl G Uᶜ) U n) E K (cellWeight ε c) x₀
            (q ∘ Equiv.swap 0 i) +
          relocPieceTerm (relocRemovePiece (relocWindowNuclear M l hl G U) n) E K (cellWeight ε c) x₀
            (q ∘ Equiv.swap 0 i) +
          relocPieceTerm (relocInsertPiece (relocWindowNuclear M l hl G U) v n) E K (cellWeight ε c) x₀
            (q ∘ Equiv.swap 0 i)) := by
          refine Finset.sum_le_sum (fun i _ => electronRelocTerm_le_pieces _ _ _ _ _ _ _ _ _ _ _ ?_)
          rw [relocDifference_split G _ _ U v x₀]
          ring
      _ = _ := by
          rw [← Finset.mul_sum]
          simp only [Finset.sum_add_distrib]

/-! ## Measurability -/

theorem relocPieceTerm_measurable {n : ℕ} {P : SpaceSpin → SpaceSpin → SectorConfig n → ℝ} {x₀ : SpaceSpin}
    (hP : Measurable (fun p : SectorConfig (n+1) => P x₀ (p 0) (p ∘ Fin.succ)))
    {E K : Set Cell} (hE : MeasurableSet E) (hK : MeasurableSet K)
    {w : SectorConfig n → ℝ} (hw : Measurable w) :
    Measurable (relocPieceTerm P E K w x₀) := by
  have tail : Measurable (fun q : SectorConfig (n+1) => q ∘ Fin.succ) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply _
  exact ((measurable_const.indicator hE).comp (measurable_fst.comp (measurable_pi_apply 0))).mul
    ((((measurable_const.add ((electronCountNat_measurable K hK n).comp tail)).mul
      ((hw.comp tail).pow_const 2)).mul (hP.pow_const 2))).ennreal_ofReal

theorem relocPieceCostAll_measurable {N : ℕ} {P : (n : ℕ) → SpaceSpin → SpaceSpin → SectorConfig n → ℝ} {x₀ : SpaceSpin}
    (hP : ∀ n, Measurable (fun p : SectorConfig (n+1) => P n x₀ (p 0) (p ∘ Fin.succ)))
    {E K : Set Cell} (hE : MeasurableSet E) (hK : MeasurableSet K) (ε : ℝ) {c : Cell → ℝ}
    (hc : Measurable c) :
    Measurable (relocPieceCostAll (N := N) P E K ε c x₀) := by
  cases N with
  | zero => exact measurable_const
  | succ n =>
    have hw : Measurable (fun y : SectorConfig n => cellWeight ε c y) :=
      Measurable.exp (Measurable.const_mul (Finset.measurable_fun_sum _
        (fun i _ => (hc.comp (measurable_fst.comp (measurable_pi_apply i))).pow_const 4)) _)
    change Measurable (fun q : SectorConfig (n+1) =>
      ∑ i : Fin (n+1), relocPieceTerm (P n) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i))
    exact Finset.measurable_sum _ (fun i _ =>
      (relocPieceTerm_measurable (hP n) hE hK hw).comp
        (show Measurable (fun q : SectorConfig (n+1) => q ∘ Equiv.swap 0 i) from
          measurable_pi_iff.mpr fun k => measurable_pi_apply _))

private theorem measurable_shift {G : Cell → ℝ} (hG : Measurable G) {f g : SectorConfig (n+1) → Cell}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun p => G (f p - g p)) :=
  hG.comp (hf.sub hg)

theorem relocWindowPair_measurable {G : Cell → ℝ} (hG : Measurable G) {U : Set Cell}
    (hU : MeasurableSet U) (n : ℕ) (x₀ : SpaceSpin) :
    Measurable (fun p : SectorConfig (n+1) => relocWindowPair G U x₀ (p 0) (p ∘ Fin.succ)) := by
  unfold relocWindowPair
  refine Finset.measurable_sum _ (fun k _ => ?_)
  simp only [Function.comp_apply]
  have hk : Measurable (fun p : SectorConfig (n+1) => (p k.succ).1) :=
    measurable_fst.comp (measurable_pi_apply _)
  have h0 : Measurable (fun p : SectorConfig (n+1) => (p 0).1) :=
    measurable_fst.comp (measurable_pi_apply _)
  exact Measurable.ite (hU.preimage hk) ((measurable_shift hG hk measurable_const).sub
    (measurable_shift hG hk h0)) measurable_const

theorem relocWindowNuclear_measurable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : Measurable G) (U : Set Cell) :
    Measurable (relocWindowNuclear M l hl G U) := by
  let _ := M.fintypeSite
  unfold relocWindowNuclear
  refine Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun a _ => ?_))
  by_cases h : nucleusCell M l hl j a ∈ U
  · simp only [Set.indicator_of_mem h]
    exact measurable_const.mul (hG.comp (measurable_id.sub measurable_const))
  · simp only [Set.indicator_of_notMem h]
    exact measurable_const

/-! ## The four bounds in the Gibbs state -/

/-- The window: the image of the closed ball of radius `7R/2`. -/
def collarNearWindow (S : Lattice) (R : ℝ) : Set Cell :=
  greenProjection S '' closedBall 0 (7/2*R)

/-- The cost of the contribution `P` with the sets and the damping of `collarRelocCost`. -/
def collarPieceCost {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (_B : GibbsCell M β l hl) {R : ℝ} (hR : 0 < R) (ε : ℝ)
    (P : (n : ℕ) → SpaceSpin → SpaceSpin → SectorConfig n → ℝ) (x₀ : SpaceSpin) :
    SectorConfig (M.q*l^3) → ℝ≥0∞ :=
  relocPieceCostAll P
    (greenProjection (Λ.supercell l hl) '' closedBall 0 R)
    (greenProjection (Λ.supercell l hl) '' closedBall 0 (3*R)) ε
    (collarField (Λ.supercell l hl) (mul_pos two_pos hR)) x₀

/-- The contribution of the electrons in the window is bounded in the Gibbs state, uniformly in
the supercell. -/
def CollarNearPairCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      ∀ᵐ x₀ ∂spaceSpinMeasure (Λ.supercell l hl),
        x₀.1 ∈ greenProjection (Λ.supercell l hl) '' ball 0 (3*R) →
        (∫⁻ q, collarPieceCost M B hR ε
          (relocNearPiece (evenGreen B.green_eq) (collarNearWindow (Λ.supercell l hl) R)) x₀ q
            ∂B.configurationLaw) ≤ ENNReal.ofReal (C^2)

/-- The contribution of the electrons and nuclei outside the window is bounded in the Gibbs state,
uniformly in the supercell. -/
def CollarFarFieldCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      ∀ᵐ x₀ ∂spaceSpinMeasure (Λ.supercell l hl),
        x₀.1 ∈ greenProjection (Λ.supercell l hl) '' ball 0 (3*R) →
        (∫⁻ q, collarPieceCost M B hR ε
          (relocFarPiece (evenGreen B.green_eq)
            (relocWindowNuclear M l hl (evenGreen B.green_eq) (collarNearWindow (Λ.supercell l hl) R)ᶜ)
            (collarNearWindow (Λ.supercell l hl) R)) x₀ q
            ∂B.configurationLaw) ≤ ENNReal.ofReal (C^2)

/-- The contribution of the nuclei in the window at the old position is bounded in the Gibbs
state, uniformly in the supercell. -/
def CollarNuclearRemovalCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      ∀ᵐ x₀ ∂spaceSpinMeasure (Λ.supercell l hl),
        x₀.1 ∈ greenProjection (Λ.supercell l hl) '' ball 0 (3*R) →
        (∫⁻ q, collarPieceCost M B hR ε
          (relocRemovePiece
            (relocWindowNuclear M l hl (evenGreen B.green_eq) (collarNearWindow (Λ.supercell l hl) R))) x₀ q
            ∂B.configurationLaw) ≤ ENNReal.ofReal (C^2)

/-- There are finitely many Coulomb poles, with sum `v_K`, that depend on `R` and `ε` but not on
the supercell, such that the contribution of the nuclei in the window at the new position, minus
`v_K`, is bounded in the Gibbs state. -/
def CollarNuclearInsertCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (a : Fin m → ℝ) (Rn : Fin m → Phys) (C : ℝ), 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      ∀ᵐ x₀ ∂spaceSpinMeasure (Λ.supercell l hl),
        x₀.1 ∈ greenProjection (Λ.supercell l hl) '' ball 0 (3*R) →
        (∫⁻ q, collarPieceCost M B hR ε
          (relocInsertPiece
            (relocWindowNuclear M l hl (evenGreen B.green_eq) (collarNearWindow (Λ.supercell l hl) R))
            (fun x => finiteCoulomb a Rn (chartSection (Λ.supercell l hl) (4*R) x.1))) x₀ q
            ∂B.configurationLaw) ≤ ENNReal.ofReal (C^2)

theorem collarNearWindow_measurable {Λ : Lattice} {l : ℕ} (hl : 1 ≤ l) {R : ℝ} (hR : 0 < R)
    (fit : 4*R < greenInjectivityRadius (Λ.supercell l hl)) :
    MeasurableSet (collarNearWindow (Λ.supercell l hl) R) := by
  unfold collarNearWindow
  rw [projection_closedBall_eq (Λ.supercell l hl) (by positivity : (0:ℝ) ≤ 4*R) fit (by linarith)]
  exact (chartSection_spec (Λ.supercell l hl) (by positivity) fit).1 measurableSet_closedBall

/-- **The cost of moving an electron is bounded if the four contributions are.** -/
theorem collarRelocationCost_of_pieces {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (h₁ : CollarNearPairCost Λ M β) (h₂ : CollarFarFieldCost Λ M β)
    (h₃ : CollarNuclearRemovalCost Λ M β) (h₄ : CollarNuclearInsertCost Λ M β) :
    CollarRelocationCost Λ M β := by
  intro R hR ε hε
  obtain ⟨C₁, hC₁, e₁⟩ := h₁ R hR ε hε
  obtain ⟨C₂, hC₂, e₂⟩ := h₂ R hR ε hε
  obtain ⟨C₃, hC₃, e₃⟩ := h₃ R hR ε hε
  obtain ⟨m, a, Rn, C₄, hC₄, e₄⟩ := h₄ R hR ε hε
  refine ⟨m, a, Rn, 2*(C₁+C₂+C₃+C₄), by positivity, ?_⟩
  filter_upwards [e₁, e₂, e₃, e₄, eventually_chart_fits Λ (R := R)] with l f₁ f₂ f₃ f₄ fitl
  intro hl B
  have fit := fitl hl
  let S := Λ.supercell l hl
  let G := evenGreen B.green_eq
  have hGm : Measurable G := evenGreen_measurable B.green_eq
  let U := collarNearWindow S R
  have hU : MeasurableSet U := collarNearWindow_measurable hl hR fit
  let E := greenProjection S '' closedBall 0 R
  let K := greenProjection S '' closedBall 0 (3*R)
  have hE : MeasurableSet E := by
    change MeasurableSet (greenProjection S '' closedBall 0 R)
    rw [projection_closedBall_eq S (by positivity : (0:ℝ) ≤ 4*R) fit (by linarith)]
    exact (chartSection_spec S (by positivity) fit).1 measurableSet_closedBall
  have hK : MeasurableSet K := by
    change MeasurableSet (greenProjection S '' closedBall 0 (3*R))
    rw [projection_closedBall_eq S (by positivity : (0:ℝ) ≤ 4*R) fit (by linarith)]
    exact (chartSection_spec S (by positivity) fit).1 measurableSet_closedBall
  let c := collarField S (mul_pos two_pos hR)
  have hc : Measurable c := (continuous_of_isSmoothCell (collarField_smooth S _)).measurable
  let v : SpaceSpin → ℝ := fun x => finiteCoulomb a Rn (chartSection S (4*R) x.1)
  -- the cost agrees with the cost of the even representative
  have hVV : coulomb M l hl B.green =ᵐ[fermionConfigMeasure S (M.q*l^3)] coulomb M l hl G :=
    coulomb_congr_ae M l hl (evenGreen_ae B.green_eq).symm
  have hcong := electronRelocCostAll_congr S hVV v E K ε c
  filter_upwards [f₁ hl B, f₂ hl B, f₃ hl B, f₄ hl B, hcong] with x₀ g₁ g₂ g₃ g₄ gc hx₀
  have eqint : (∫⁻ q, collarRelocCost M B hR ε a Rn x₀ q ∂B.configurationLaw) =
      ∫⁻ q, electronRelocCostAll (coulomb M l hl G) v E K ε c x₀ q ∂B.configurationLaw :=
    lintegral_congr_ae (B.configurationLaw_ac.ae_le gc)
  rw [eqint, coulomb_eq_relocPairEnergy]
  set A₁ := collarPieceCost M B hR ε (relocNearPiece G U) x₀
  set A₂ := collarPieceCost M B hR ε (relocFarPiece G (relocWindowNuclear M l hl G Uᶜ) U) x₀
  set A₃ := collarPieceCost M B hR ε (relocRemovePiece (relocWindowNuclear M l hl G U)) x₀
  set A₄ := collarPieceCost M B hR ε (relocInsertPiece (relocWindowNuclear M l hl G U) v) x₀
  have m₁ : Measurable A₁ := relocPieceCostAll_measurable
    (fun n => relocWindowPair_measurable hGm hU n x₀) hE hK ε hc
  have m₂ : Measurable A₂ := by
    refine relocPieceCostAll_measurable (fun n => ?_) hE hK ε hc
    have hW := relocWindowNuclear_measurable M l hl hGm Uᶜ
    exact (relocWindowPair_measurable hGm hU.compl n x₀).sub
      (measurable_const.sub (hW.comp (measurable_fst.comp (measurable_pi_apply 0))))
  have m₃ : Measurable A₃ := by
    refine relocPieceCostAll_measurable (fun n => ?_) hE hK ε hc
    exact (relocWindowNuclear_measurable M l hl hGm U).comp (measurable_fst.comp (measurable_pi_apply 0))
  calc (∫⁻ q, electronRelocCostAll (relocPairEnergy G (relocAllNuclear M l hl G)) v E K ε c x₀ q
          ∂B.configurationLaw)
      ≤ ∫⁻ q, 4 * (A₁ q + A₂ q + A₃ q + A₄ q) ∂B.configurationLaw :=
        lintegral_mono (fun q => electronRelocCostAll_le_pieces M l hl G U v E K ε c x₀ q)
    _ = 4 * ((∫⁻ q, A₁ q ∂B.configurationLaw) + (∫⁻ q, A₂ q ∂B.configurationLaw) +
          (∫⁻ q, A₃ q ∂B.configurationLaw) + ∫⁻ q, A₄ q ∂B.configurationLaw) := by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        congr 1
        rw [lintegral_add_left' (f := fun q => A₁ q + A₂ q + A₃ q) ((m₁.add m₂).add m₃).aemeasurable,
          lintegral_add_left' (f := fun q => A₁ q + A₂ q) (m₁.add m₂).aemeasurable,
          lintegral_add_left' m₁.aemeasurable]
    _ ≤ 4 * (ENNReal.ofReal (C₁^2) + ENNReal.ofReal (C₂^2) + ENNReal.ofReal (C₃^2) +
          ENNReal.ofReal (C₄^2)) := by
        gcongr
        · exact g₁ hx₀
        · exact g₂ hx₀
        · exact g₃ hx₀
        · exact g₄ hx₀
    _ ≤ ENNReal.ofReal ((2*(C₁+C₂+C₃+C₄))^2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg hC₁ hC₂, mul_nonneg hC₁ hC₃, mul_nonneg hC₁ hC₄, mul_nonneg hC₂ hC₃,
          mul_nonneg hC₂ hC₄, mul_nonneg hC₃ hC₄]

end ThermalCrystals.Interacting
